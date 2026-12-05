module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit, Efe C.
   Balta, John Lygeros, "SPPID: Saddle-Point PID for Constrained Optimization", arXiv:2609.31086
   (v1), https://arxiv.org/abs/2609.31086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31086.Framework

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Real.Basic

/-!
# Analytical Formulations of Constrained Optimization Benchmarks (§6.1–6.3)

Sections 6.1–6.3 of Veronica Centorrino, Rawan Hoteit, Efe C. Balta, and John Lygeros,
*SPPID: Saddle-Point PID for Constrained Optimization* (`arXiv:2609.31086v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Sequential Quadratic Programming & Rosenbrock–Suzuki (§6.1)**: `sqpQuadObj`, `sqpLinEq`,
  `sqpLinIneq`, `hasGradientAt_sqpQuadObj`, `isKKT_sqpSubproblem_zero_iff`,
  `sppidField_sqpSubproblem_zero_eq_zero_iff_isKKT`, `rosenbrockSuzukiObj`, `rosenbrockSuzukiIneq`,
  `rosenbrockSuzukiOptX`, `rosenbrockSuzukiOptMu`, `rosenbrockSuzukiObj_opt`,
  `convexOn_rosenbrockSuzukiObj`, `convexOn_rosenbrockSuzukiIneq`, `rosenbrockSuzuki_isKKT`,
  `rosenbrockSuzuki_hasStrictComplementarity`, `rosenbrockSuzuki_hasLICQ`,
  `rosenbrockSuzuki_hasSOSC`, `rosenbrockSuzuki_isGlobalMin`, `rosenbrockSuzuki_sppid_eq_zero`.
- **Multi-Period Stackelberg Bilevel Game (§6.2)**: `IsBilevelSolution`, `stackelbergLeaderObj`,
  `stackelbergFollowerObj`, `stackelbergA1`, `stackelbergA2`, `stackelbergB`, `stackelbergPack`,
  `stackelbergFst`, `stackelbergSnd`, `stackelbergSingleObj`, `stackelbergEqConstraint`,
  `stackelbergIneqConstraint`, `gradient_stackelbergFollowerObj`,
  `isStronglyConvex_stackelbergFollowerObj`, `stackelbergFollower_isMinOn_iff`,
  `stackelberg_bilevel_iff_singleLevel`, `stackelberg_hasLICQ`.
- **Inverted Pendulum Closed-Loop NMPC (§6.3)**: `pendulumField`, `pendulumEulerStep`,
  `pendulumField_zero`, `pendulumEulerStep_zero`, `contDiff_pendulumField`,
  `contDiff_pendulumEulerStep`, `nmpcStateX`, `nmpcInputU`, `nmpcPack`, `nmpcObj`,
  `nmpcEqConstraint`, `nmpcIneqConstraint`, `nmpcEqConstraint_eq_zero_iff`,
  `nmpcIneqConstraint_nonpos_iff`, `nmpc_zero_isGlobalMin_and_unique`,
  `examples_benchmark_witness`.

## Source correspondence

- `sections/SQP.tex` (§6.1 SQP diagram and Rosenbrock–Suzuki problem): SQP quadratic
  subproblem KKT equivalence at zero search step and Rosenbrock–Suzuki benchmark optimality,
  LICQ, strict complementarity, SOSC, and SPPID equilibrium.
- `sections/BiOpT_Stackelberg.tex` (§6.2 Stackelberg bilevel game): multi-period Stackelberg
  leader–follower game, follower strong convexity and linear gradient `A₁ x + A₂ y + b`,
  single-level NLP equivalence, and global LICQ.
- `sections/NMPC.tex` (lines 1–14): continuous-time and forward-Euler inverted pendulum dynamics,
  finite-horizon constrained NMPC nonlinear program, and upright equilibrium global optimality.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_31086

open Filter Matrix Metric Set Topology
open scoped ContDiff InnerProductSpace MatrixOrder

noncomputable section

private lemma convexOn_finset_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ by
    simpa only [smul_eq_mul] using (hf i hi).2 trivial trivial ha hb hab

/-! ### 1. Sequential Quadratic Programming and Rosenbrock–Suzuki Benchmark (§6.1) -/

section SQPAndRosenbrockSuzuki

/-- Quadratic SQP subproblem objective `(1 / 2) * ⟪d, H d⟫ + ⟪gradF, d⟫` (§6.1). -/
def sqpQuadObj {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (gradF d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪d, H.toEuclideanLin d⟫_ℝ + ⟪gradF, d⟫_ℝ

theorem sqpQuadObj_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (gradF d : EuclideanSpace ℝ (Fin n)) :
    sqpQuadObj H gradF d = (1 / 2 : ℝ) * ⟪d, H.toEuclideanLin d⟫_ℝ + ⟪gradF, d⟫_ℝ := by rfl

@[simp, grind =] theorem sqpQuadObj_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (gradF : EuclideanSpace ℝ (Fin n)) : sqpQuadObj H gradF 0 = 0 := by
  rw [sqpQuadObj_def, map_zero, inner_zero_right, inner_zero_right, mul_zero, add_zero]

/-- Linearized SQP equality constraint `h(xk) + J_h(xk) d` at iterate `xk`. -/
def sqpLinEq {n p : ℕ} (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xk d : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  h xk + (jacobianMatrix h xk).toEuclideanLin d

theorem sqpLinEq_def {n p : ℕ} (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xk d : EuclideanSpace ℝ (Fin n)) :
    sqpLinEq h xk d = h xk + (jacobianMatrix h xk).toEuclideanLin d := by rfl
@[simp, grind =] theorem sqpLinEq_apply {n p : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xk d : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    sqpLinEq h xk d i = h xk i + ((jacobianMatrix h xk).toEuclideanLin d) i := by rfl
@[simp, grind =] theorem sqpLinEq_zero {n p : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (xk : EuclideanSpace ℝ (Fin n)) :
    sqpLinEq h xk 0 = h xk := by rw [sqpLinEq_def, map_zero, add_zero]

/-- Linearized SQP inequality constraint `g(xk) + J_g(xk) d` at iterate `xk`. -/
def sqpLinIneq {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xk d : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  g xk + (jacobianMatrix g xk).toEuclideanLin d

theorem sqpLinIneq_def {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xk d : EuclideanSpace ℝ (Fin n)) :
    sqpLinIneq g xk d = g xk + (jacobianMatrix g xk).toEuclideanLin d := by rfl
@[simp, grind =] theorem sqpLinIneq_apply {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xk d : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    sqpLinIneq g xk d j = g xk j + ((jacobianMatrix g xk).toEuclideanLin d) j := by rfl
@[simp, grind =] theorem sqpLinIneq_zero {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) :
    sqpLinIneq g xk 0 = g xk := by rw [sqpLinIneq_def, map_zero, add_zero]

/-- Exact gradient `H d + gradF` of `sqpQuadObj H gradF` for symmetric `H`. -/
theorem hasGradientAt_sqpQuadObj {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (gradF d : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (sqpQuadObj H gradF) (H.toEuclideanLin d + gradF) d := by
  rw [hasGradientAt_iff_hasFDerivAt, show sqpQuadObj H gradF =
    fun u ↦ (1 / 2 : ℝ) * ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) H u⟫_ℝ + ⟪gradF, u⟫_ℝ from
    funext fun _ ↦ sqpQuadObj_def ..]
  have hquad := (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt (x := d)).inner
    ℝ ((Matrix.toEuclideanCLM (𝕜 := ℝ) H).hasFDerivAt (x := d))).const_mul (1 / 2 : ℝ)
  refine (hquad.add ((innerSL ℝ gradF).hasFDerivAt (x := d))).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, Matrix.toEuclideanCLM_apply,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_add_left]
  rw [Matrix.inner_toEuclideanLin_comm (Matrix.isHermitian_iff_isSymm.mpr hH) d v,
    real_inner_comm v (H.toEuclideanLin d)]
  ring

private lemma gradient_sqpQuadObj_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (gradF : EuclideanSpace ℝ (Fin n)) : gradient (sqpQuadObj H gradF) 0 = gradF := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, show sqpQuadObj H gradF =
    fun u ↦ (1 / 2 : ℝ) * ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) H u⟫_ℝ + ⟪gradF, u⟫_ℝ from
    funext fun _ ↦ sqpQuadObj_def ..]
  have hquad := (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt (x := 0)).inner
    ℝ ((Matrix.toEuclideanCLM (𝕜 := ℝ) H).hasFDerivAt (x := 0))).const_mul (1 / 2 : ℝ)
  refine (hquad.add ((innerSL ℝ gradF).hasFDerivAt (x := 0))).congr_fderiv ?_
  ext v; simp

@[simp, grind =] theorem jacobianMatrix_sqpLinEq {n p : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (xk d : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix (sqpLinEq h xk) d = jacobianMatrix h xk := by
  rw [show sqpLinEq h xk = fun u ↦ (jacobianMatrix h xk).toEuclideanLin u - (-h xk) by
    ext u i; simp [sqpLinEq_def]; ring]
  exact jacobianMatrix_linear (jacobianMatrix h xk) (-h xk) d

@[simp, grind =] theorem jacobianMatrix_sqpLinIneq {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (xk d : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix (sqpLinIneq g xk) d = jacobianMatrix g xk := by
  rw [show sqpLinIneq g xk = fun u ↦ (jacobianMatrix g xk).toEuclideanLin u - (-g xk) by
    ext u j; simp [sqpLinIneq_def]; ring]
  exact jacobianMatrix_linear (jacobianMatrix g xk) (-g xk) d

/-- **SQP zero-step KKT equivalence** (§6.1): `d = 0` is a KKT point of the
SQP quadratic subproblem at `xk` with multipliers `(lam, mu)` iff `(xk, lam, mu)` is a KKT point of
`(f, h, g)`. -/
theorem isKKT_sqpSubproblem_zero_iff {n p m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin n) (Fin n) ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin m)) :
    IsKKT (sqpQuadObj H (gradient f xk)) (sqpLinEq h xk) (sqpLinIneq g xk) 0 lam mu ↔
      IsKKT f h g xk lam mu := by
  simp only [isKKT_iff, gradient_sqpQuadObj_zero, jacobianMatrix_sqpLinEq,
    jacobianMatrix_sqpLinIneq, sqpLinEq_zero, sqpLinIneq_zero]

/-- **SPPID equilibrium equivalence on the SQP subproblem**: `(0, lam, mu)` is an equilibrium of
`sppidField` on the SQP subproblem at `xk` iff `(xk, lam, mu)` is a KKT point of `(f, h, g)`. -/
theorem sppidField_sqpSubproblem_zero_eq_zero_iff_isKKT {n p m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin n) (Fin n) ℝ) {kPeq kIeq kDeq kPin kIin : ℝ}
    (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    (xk : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (mu : EuclideanSpace ℝ (Fin m)) :
    sppidField (sqpQuadObj H (gradient f xk)) (sqpLinEq h xk) (sqpLinIneq g xk)
        kPeq kIeq kDeq kPin kIin (sppidPack 0 lam mu) = 0 ↔
      IsKKT f h g xk lam mu :=
  (sppidPack_eq_zero_iff_isKKT _ _ _ hkIeq hkDeq hkPin hkIin 0 lam mu).trans
    (isKKT_sqpSubproblem_zero_iff f h g H xk lam mu)

private def diagQuad4 (c b : Fin 4 → ℝ) (c₀ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (∑ i : Fin 4, c i * (x i) ^ 2) + (∑ i : Fin 4, b i * x i) + c₀

private lemma contDiff_diagQuad4 (c b : Fin 4 → ℝ) (c₀ : ℝ) :
    ContDiff ℝ ∞ (diagQuad4 c b c₀) := by
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hsq : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ ∑ i : Fin 4, c i * (x i) ^ 2) := by
    simp only [Fin.sum_univ_four]
    exact (((contDiff_const.mul ((hp 0).pow 2)).add (contDiff_const.mul ((hp 1).pow 2))).add
      (contDiff_const.mul ((hp 2).pow 2))).add (contDiff_const.mul ((hp 3).pow 2))
  have hlin : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ ∑ i : Fin 4, b i * x i) := by
    simp only [Fin.sum_univ_four]
    exact (((contDiff_const.mul (hp 0)).add (contDiff_const.mul (hp 1))).add
      (contDiff_const.mul (hp 2))).add (contDiff_const.mul (hp 3))
  exact (hsq.add hlin).add contDiff_const

private lemma hasGradientAt_diagQuad4 (c b : Fin 4 → ℝ) (c₀ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    HasGradientAt (diagQuad4 c b c₀)
      ((Matrix.diagonal (fun i ↦ 2 * c i)).toEuclideanLin x + WithLp.toLp 2 b) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦
    (∑ i : Fin 4, c i * (y i) ^ 2) + (∑ i : Fin 4, b i * y i) + c₀) _ x
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ ∑ i : Fin 4, c i * (y i) ^ 2)
      (∑ i : Fin 4, (2 * c i * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).pow 2).const_mul (c i)).congr_fderiv
      (by
        ext v
        simp only [PiLp.proj_apply, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat,
          sum_apply, smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring)
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ ∑ i : Fin 4, b i * y i)
      (∑ i : Fin 4, b i • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).const_mul (b i)).congr_fderiv
        (by ext v; simp)
  refine ((hsq.add hlin).add_const c₀).congr_fderiv ?_
  ext v
  simp only [add_apply, sum_apply, smul_apply, EuclideanSpace.proj,
    PiLp.proj_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec_diagonal, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hessianMatrix_diagQuad4 (c b : Fin 4 → ℝ) (c₀ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    Optimization.hessianMatrix (diagQuad4 c b c₀) x = Matrix.diagonal (fun i ↦ 2 * c i) := by
  have hf₂ : ContDiffAt ℝ 2 (diagQuad4 c b c₀) x :=
    ((contDiff_diagQuad4 c b c₀).of_le (by simp)).contDiffAt
  have hgrad : gradient (diagQuad4 c b c₀) =
      fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (fun i ↦ 2 * c i)) y +
        WithLp.toLp 2 b := funext fun y ↦ (hasGradientAt_diagQuad4 c b c₀ y).gradient
  have hfd : fderiv ℝ (gradient (diagQuad4 c b c₀)) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (fun i ↦ 2 * c i)) := by
    rw [hgrad]
    exact ((Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal (fun i ↦ 2 * c i))).hasFDerivAt.add_const (WithLp.toLp 2 b)).fderiv
  exact Matrix.toEuclideanLin.injective <| LinearMap.ext fun v ↦ by
    rw [hessianMatrix_toEuclideanLin_apply hf₂ v, hfd, Matrix.toEuclideanCLM_apply]

private lemma convexOn_diagQuad4 {c : Fin 4 → ℝ} (hc : ∀ i, 0 ≤ c i) (b : Fin 4 → ℝ) (c₀ : ℝ) :
    ConvexOn ℝ Set.univ (diagQuad4 c b c₀) := by
  have hsq : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 4) ↦
      ∑ i : Fin 4, c i * (x i) ^ 2) :=
    convexOn_finset_sum Finset.univ fun i _ ↦
      ((Even.convexOn_pow (by decide : Even 2)).smul (hc i)).comp_linearMap
        (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap
  have hlin : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 4) ↦ ∑ i : Fin 4, b i * x i) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 4) ↦ ∑ i : Fin 4, b i * x i) =
      ⇑(∑ i : Fin 4, b i • (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap) by
      ext x; simp [LinearMap.sum_apply]]
    exact LinearMap.convexOn _ convex_univ
  exact (hsq.add hlin).add_const c₀

/-- Rosenbrock–Suzuki benchmark objective (§6.1). -/
def rosenbrockSuzukiObj (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 + x 3 ^ 2 - 5 * x 0 - 5 * x 1 - 21 * x 2 + 7 * x 3

theorem rosenbrockSuzukiObj_def (x : EuclideanSpace ℝ (Fin 4)) :
    rosenbrockSuzukiObj x =
      x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 + x 3 ^ 2 - 5 * x 0 - 5 * x 1 - 21 * x 2 + 7 * x 3 := by rfl

/-- Rosenbrock–Suzuki inequality constraints `g(x) = [g₁(x) - 8, g₂(x) - 10, g₃(x) - 5]ᵀ ≤ 0`
(§6.1). -/
def rosenbrockSuzukiIneq (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 0 - x 1 + x 2 - x 3 - 8,
    x 0 ^ 2 + 2 * x 1 ^ 2 + x 2 ^ 2 + 2 * x 3 ^ 2 - x 0 - x 3 - 10,
    2 * x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 2 * x 0 - x 1 - x 3 - 5]

theorem rosenbrockSuzukiIneq_def (x : EuclideanSpace ℝ (Fin 4)) :
    rosenbrockSuzukiIneq x = WithLp.toLp 2 ![
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 0 - x 1 + x 2 - x 3 - 8,
      x 0 ^ 2 + 2 * x 1 ^ 2 + x 2 ^ 2 + 2 * x 3 ^ 2 - x 0 - x 3 - 10,
      2 * x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 2 * x 0 - x 1 - x 3 - 5] := by rfl

/-- Optimal primal solution `x⋆ = (0, 1, 2, -1)` of Rosenbrock–Suzuki (`SQP.tex`, line 10). -/
def rosenbrockSuzukiOptX : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, 2, -1]

/-- Optimal KKT multiplier `μ⋆ = (1, 0, 2)` of Rosenbrock–Suzuki. -/
def rosenbrockSuzukiOptMu : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 2]

theorem rosenbrockSuzukiOptX_def : rosenbrockSuzukiOptX = WithLp.toLp 2 ![0, 1, 2, -1] := by rfl
theorem rosenbrockSuzukiOptMu_def : rosenbrockSuzukiOptMu = WithLp.toLp 2 ![1, 0, 2] := by rfl

@[simp, grind =] theorem rosenbrockSuzukiObj_opt :
    rosenbrockSuzukiObj rosenbrockSuzukiOptX = -44 := by
  simp [rosenbrockSuzukiObj_def, rosenbrockSuzukiOptX_def]; norm_num

private lemma rosenbrockSuzukiObj_eq_diagQuad4 :
    rosenbrockSuzukiObj = diagQuad4 ![1, 1, 2, 1] ![-5, -5, -21, 7] 0 := by
  ext x; simp [rosenbrockSuzukiObj_def, diagQuad4, Fin.sum_univ_four]; ring

private lemma rosenbrockSuzukiIneq_zero_eq_diagQuad4 :
    (fun x ↦ rosenbrockSuzukiIneq x 0) = diagQuad4 ![1, 1, 1, 1] ![1, -1, 1, -1] (-8) := by
  ext x; simp [rosenbrockSuzukiIneq_def, diagQuad4, Fin.sum_univ_four]; ring

private lemma rosenbrockSuzukiIneq_one_eq_diagQuad4 :
    (fun x ↦ rosenbrockSuzukiIneq x 1) = diagQuad4 ![1, 2, 1, 2] ![-1, 0, 0, -1] (-10) := by
  ext x; simp [rosenbrockSuzukiIneq_def, diagQuad4, Fin.sum_univ_four]; ring

private lemma rosenbrockSuzukiIneq_two_eq_diagQuad4 :
    (fun x ↦ rosenbrockSuzukiIneq x 2) = diagQuad4 ![2, 1, 1, 0] ![2, -1, 0, -1] (-5) := by
  ext x; simp [rosenbrockSuzukiIneq_def, diagQuad4, Fin.sum_univ_four]; ring

/-- Convexity of the Rosenbrock–Suzuki objective `rosenbrockSuzukiObj` on `ℝ⁴`. -/
theorem convexOn_rosenbrockSuzukiObj : ConvexOn ℝ Set.univ rosenbrockSuzukiObj := by
  rw [rosenbrockSuzukiObj_eq_diagQuad4]
  exact convexOn_diagQuad4 (fun i ↦ by fin_cases i <;> norm_num) _ _

/-- Convexity of each Rosenbrock–Suzuki constraint component `x ↦ rosenbrockSuzukiIneq x j`. -/
theorem convexOn_rosenbrockSuzukiIneq (j : Fin 3) :
    ConvexOn ℝ Set.univ (fun x ↦ rosenbrockSuzukiIneq x j) := by
  fin_cases j
  · change ConvexOn ℝ Set.univ (fun x ↦ rosenbrockSuzukiIneq x 0)
    rw [rosenbrockSuzukiIneq_zero_eq_diagQuad4]
    exact convexOn_diagQuad4 (fun i ↦ by fin_cases i <;> norm_num) _ _
  · change ConvexOn ℝ Set.univ (fun x ↦ rosenbrockSuzukiIneq x 1)
    rw [rosenbrockSuzukiIneq_one_eq_diagQuad4]
    exact convexOn_diagQuad4 (fun i ↦ by fin_cases i <;> norm_num) _ _
  · change ConvexOn ℝ Set.univ (fun x ↦ rosenbrockSuzukiIneq x 2)
    rw [rosenbrockSuzukiIneq_two_eq_diagQuad4]
    exact convexOn_diagQuad4 (fun i ↦ by fin_cases i <;> norm_num) _ _

private lemma gradient_rosenbrockSuzuki_opt :
    gradient rosenbrockSuzukiObj rosenbrockSuzukiOptX = WithLp.toLp 2 ![-5, -3, -13, 5] ∧
    gradient (fun y ↦ rosenbrockSuzukiIneq y 0) rosenbrockSuzukiOptX =
      WithLp.toLp 2 ![1, 1, 5, -3] ∧
    gradient (fun y ↦ rosenbrockSuzukiIneq y 2) rosenbrockSuzukiOptX =
      WithLp.toLp 2 ![2, 1, 4, -1] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rosenbrockSuzukiObj_eq_diagQuad4, (hasGradientAt_diagQuad4 _ _ _ _).gradient]
    ext i; fin_cases i <;>
      simp [rosenbrockSuzukiOptX_def, Matrix.toEuclideanLin, Matrix.mulVec_diagonal] <;> norm_num
  · rw [rosenbrockSuzukiIneq_zero_eq_diagQuad4, (hasGradientAt_diagQuad4 _ _ _ _).gradient]
    ext i; fin_cases i <;>
      simp [rosenbrockSuzukiOptX_def, Matrix.toEuclideanLin, Matrix.mulVec_diagonal] <;> norm_num
  · rw [rosenbrockSuzukiIneq_two_eq_diagQuad4, (hasGradientAt_diagQuad4 _ _ _ _).gradient]
    ext i; fin_cases i <;>
      simp [rosenbrockSuzukiOptX_def, Matrix.toEuclideanLin, Matrix.mulVec_diagonal] <;> norm_num

/-- **KKT optimality of `(x⋆, 0, μ⋆)`** for Rosenbrock–Suzuki (§6.1). -/
theorem rosenbrockSuzuki_isKKT :
    IsKKT rosenbrockSuzukiObj (0 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 0))
      rosenbrockSuzukiIneq rosenbrockSuzukiOptX 0 rosenbrockSuzukiOptMu := by
  obtain ⟨hgf, hg0, hg2⟩ := gradient_rosenbrockSuzuki_opt
  rw [isKKT_iff]
  refine ⟨?_, rfl, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [map_zero, add_zero, jacobianMatrix_transpose_toEuclideanLin_eq_sum, Fin.sum_univ_three,
      hgf, hg0, hg2]
    ext i; fin_cases i <;> simp [rosenbrockSuzukiOptMu_def] <;> norm_num
  · fin_cases j <;> simp [rosenbrockSuzukiIneq_def, rosenbrockSuzukiOptX_def] <;> norm_num
  · fin_cases j <;> simp [rosenbrockSuzukiOptMu_def]
  · fin_cases j <;>
      simp [rosenbrockSuzukiOptMu_def, rosenbrockSuzukiIneq_def, rosenbrockSuzukiOptX_def] <;>
      norm_num

/-- **Strict complementarity** at `(x⋆, μ⋆)` (`g(x⋆) = [0, -1, 0]`, `μ⋆ = [1, 0, 2]`). -/
theorem rosenbrockSuzuki_hasStrictComplementarity :
    HasStrictComplementarity rosenbrockSuzukiIneq rosenbrockSuzukiOptX rosenbrockSuzukiOptMu := by
  rw [hasStrictComplementarity_iff]; intro j hj; rw [mem_activeSet_iff] at hj
  fin_cases j
  · simp [rosenbrockSuzukiOptMu_def]
  · exfalso; simp [rosenbrockSuzukiIneq_def, rosenbrockSuzukiOptX_def] at hj; norm_num at hj
  · simp [rosenbrockSuzukiOptMu_def]

/-- **Linear independence constraint qualification (LICQ)** at `x⋆ = (0, 1, 2, -1)`. -/
theorem rosenbrockSuzuki_hasLICQ :
    HasLICQ (0 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 0))
      rosenbrockSuzukiIneq rosenbrockSuzukiOptX := by
  obtain ⟨_, hg0, hg2⟩ := gradient_rosenbrockSuzuki_opt
  rw [hasLICQ_iff_forall_sum_eq_zero]
  intro lam mu hsupp hsum
  have hlam : lam = 0 := funext fun i ↦ Fin.elim0 i
  have hmu1 : mu 1 = 0 := hsupp 1 <| by
    rw [mem_activeSet_iff]; simp [rosenbrockSuzukiIneq_def, rosenbrockSuzukiOptX_def]; norm_num
  rw [Fin.sum_univ_zero, zero_add, Fin.sum_univ_three, hg0, hmu1, zero_smul, add_zero, hg2] at hsum
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hsum
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) hsum
  simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.zero_apply, smul_eq_mul] at hc0 hc1
  have hmu0 : mu 0 = 0 := by linarith
  have hmu2 : mu 2 = 0 := by linarith
  refine ⟨hlam, funext fun j ↦ ?_⟩
  fin_cases j
  · exact hmu0
  · exact hmu1
  · exact hmu2

/-- **Second-order sufficiency condition (SOSC)** at `(x⋆, 0, μ⋆)` (`∇²_{xx} L = diag(12, 8, 10, 4)`
is positive definite on all of `ℝ⁴`). -/
theorem rosenbrockSuzuki_hasSOSC :
    HasSOSC rosenbrockSuzukiObj (0 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 0))
      rosenbrockSuzukiIneq rosenbrockSuzukiOptX 0 rosenbrockSuzukiOptMu := by
  rw [hasSOSC_iff]; intro d _ hd_ne
  have hH : lagrangianHessian rosenbrockSuzukiObj
      (0 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 0))
      rosenbrockSuzukiIneq rosenbrockSuzukiOptX 0 rosenbrockSuzukiOptMu =
      Matrix.diagonal ![12, 8, 10, 4] := by
    rw [lagrangianHessian_def, Fin.sum_univ_zero, add_zero, Fin.sum_univ_three,
      rosenbrockSuzukiObj_eq_diagQuad4, hessianMatrix_diagQuad4]
    change Matrix.diagonal _ +
      (rosenbrockSuzukiOptMu 0 • Optimization.hessianMatrix (fun y ↦ rosenbrockSuzukiIneq y 0)
          rosenbrockSuzukiOptX +
        rosenbrockSuzukiOptMu 1 • Optimization.hessianMatrix (fun y ↦ rosenbrockSuzukiIneq y 1)
          rosenbrockSuzukiOptX +
        rosenbrockSuzukiOptMu 2 • Optimization.hessianMatrix (fun y ↦ rosenbrockSuzukiIneq y 2)
          rosenbrockSuzukiOptX) = _
    rw [rosenbrockSuzukiIneq_zero_eq_diagQuad4, rosenbrockSuzukiIneq_one_eq_diagQuad4,
      rosenbrockSuzukiIneq_two_eq_diagQuad4, hessianMatrix_diagQuad4, hessianMatrix_diagQuad4,
      hessianMatrix_diagQuad4]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rosenbrockSuzukiOptMu_def, Matrix.diagonal] <;> norm_num
  rw [hH]
  have hquad : ⟪d, (Matrix.diagonal ![12, 8, 10, 4]).toEuclideanLin d⟫_ℝ =
      12 * d 0 ^ 2 + 8 * d 1 ^ 2 + 10 * d 2 ^ 2 + 4 * d 3 ^ 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_four, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
    ring
  have hnorm_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  have hnorm_eq : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2), sq_nonneg (d 3)]

/-- **Global optimality** of `x⋆ = (0, 1, 2, -1)` on the Rosenbrock–Suzuki feasible set. -/
theorem rosenbrockSuzuki_isGlobalMin :
    rosenbrockSuzukiOptX ∈ feasibleSet (0 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 0))
        rosenbrockSuzukiIneq ∧
      IsMinOn rosenbrockSuzukiObj
        (feasibleSet (0 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 0))
          rosenbrockSuzukiIneq) rosenbrockSuzukiOptX := by
  have hf_diff : DifferentiableAt ℝ rosenbrockSuzukiObj rosenbrockSuzukiOptX := by
    rw [rosenbrockSuzukiObj_eq_diagQuad4]
    exact (hasGradientAt_diagQuad4 _ _ _ _).differentiableAt
  have hg_diff : ∀ j, DifferentiableAt ℝ (fun y ↦ rosenbrockSuzukiIneq y j)
      rosenbrockSuzukiOptX := fun j ↦ by
    fin_cases j
    · change DifferentiableAt ℝ (fun y ↦ rosenbrockSuzukiIneq y 0) rosenbrockSuzukiOptX
      rw [rosenbrockSuzukiIneq_zero_eq_diagQuad4]
      exact (hasGradientAt_diagQuad4 _ _ _ _).differentiableAt
    · change DifferentiableAt ℝ (fun y ↦ rosenbrockSuzukiIneq y 1) rosenbrockSuzukiOptX
      rw [rosenbrockSuzukiIneq_one_eq_diagQuad4]
      exact (hasGradientAt_diagQuad4 _ _ _ _).differentiableAt
    · change DifferentiableAt ℝ (fun y ↦ rosenbrockSuzukiIneq y 2) rosenbrockSuzukiOptX
      rw [rosenbrockSuzukiIneq_two_eq_diagQuad4]
      exact (hasGradientAt_diagQuad4 _ _ _ _).differentiableAt
  exact kkt_sufficient_of_convex 0 0 (fun _ ↦ by ext i; exact Fin.elim0 i)
    convexOn_rosenbrockSuzukiObj convexOn_rosenbrockSuzukiIneq hf_diff hg_diff
    rosenbrockSuzuki_isKKT

/-- **SPPID equilibrium** at `(x⋆, 0, μ⋆)` for any admissible controller gains. -/
theorem rosenbrockSuzuki_sppid_eq_zero {kPeq kIeq kDeq kPin kIin : ℝ}
    (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin) :
    sppidField rosenbrockSuzukiObj (0 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 0))
      rosenbrockSuzukiIneq kPeq kIeq kDeq kPin kIin
      (sppidPack rosenbrockSuzukiOptX 0 rosenbrockSuzukiOptMu) = 0 :=
  (sppidPack_eq_zero_iff_isKKT _ _ _ hkIeq hkDeq hkPin hkIin _ _ _).mpr rosenbrockSuzuki_isKKT

end SQPAndRosenbrockSuzuki

/-! ### 2. Multi-Period Stackelberg Bilevel Game (§6.2) -/

section StackelbergBilevel

/-- Optimistic bilevel optimality predicate (§6.2). -/
def IsBilevelSolution {X Y : Type*} (fUpper fLower : X → Y → ℝ)
    (xFeas : Set X) (xStar : X) (yStar : Y) : Prop :=
  xStar ∈ xFeas ∧ IsMinOn (fLower xStar) Set.univ yStar ∧
    ∀ x ∈ xFeas, ∀ y : Y, IsMinOn (fLower x) Set.univ y → fUpper xStar yStar ≤ fUpper x y

theorem isBilevelSolution_def {X Y : Type*} (fUpper fLower : X → Y → ℝ)
    (xFeas : Set X) (xStar : X) (yStar : Y) :
    IsBilevelSolution fUpper fLower xFeas xStar yStar =
      (xStar ∈ xFeas ∧ IsMinOn (fLower xStar) Set.univ yStar ∧
        ∀ x ∈ xFeas, ∀ y : Y, IsMinOn (fLower x) Set.univ y →
          fUpper xStar yStar ≤ fUpper x y) := by rfl

@[simp, grind =] theorem isBilevelSolution_iff {X Y : Type*} (fUpper fLower : X → Y → ℝ)
    (xFeas : Set X) (xStar : X) (yStar : Y) :
    IsBilevelSolution fUpper fLower xFeas xStar yStar ↔
      xStar ∈ xFeas ∧ IsMinOn (fLower xStar) Set.univ yStar ∧
        ∀ x ∈ xFeas, ∀ y : Y, IsMinOn (fLower x) Set.univ y →
          fUpper xStar yStar ≤ fUpper x y := by rfl

/-- Multi-period Stackelberg leader objective `f_L(x, y)` (§6.2). -/
def stackelbergLeaderObj (T : ℕ) (γL c₁ c₂ : ℝ) (x y : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ∑ k : Fin T, (-(γL ^ ((k : ℕ) + 1)) * x k * y k + c₁ * (y k) ^ 2 + c₂ * y k)

theorem stackelbergLeaderObj_def (T : ℕ) (γL c₁ c₂ : ℝ) (x y : EuclideanSpace ℝ (Fin T)) :
    stackelbergLeaderObj T γL c₁ c₂ x y =
      ∑ k : Fin T, (-(γL ^ ((k : ℕ) + 1)) * x k * y k + c₁ * (y k) ^ 2 + c₂ * y k) := by rfl

/-- Multi-period Stackelberg follower objective `f_F(x, y)` (§6.2). -/
def stackelbergFollowerObj (T : ℕ) (γF : ℝ) (a D : Fin T → ℝ)
    (x y : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ∑ k : Fin T, (γF ^ ((k : ℕ) + 1) * x k * y k + a k * (D k - y k) ^ 2)

theorem stackelbergFollowerObj_def (T : ℕ) (γF : ℝ) (a D : Fin T → ℝ)
    (x y : EuclideanSpace ℝ (Fin T)) :
    stackelbergFollowerObj T γF a D x y =
      ∑ k : Fin T, (γF ^ ((k : ℕ) + 1) * x k * y k + a k * (D k - y k) ^ 2) := by rfl

/-- Diagonal discount matrix `A₁ = diag(γ_F, γ_F², …, γ_F^T)` (`BiOpT_Stackelberg.tex`, line 29). -/
def stackelbergA1 (T : ℕ) (γF : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.diagonal (fun k : Fin T ↦ γF ^ ((k : ℕ) + 1))

/-- Diagonal follower curvature matrix `A₂ = diag(2 a₁, …, 2 a_T)` (`BiOpT_Stackelberg.tex`). -/
def stackelbergA2 (T : ℕ) (a : Fin T → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.diagonal (fun k : Fin T ↦ 2 * a k)

/-- Demand offset vector `b = -A₂ D` (`BiOpT_Stackelberg.tex`, line 43). -/
def stackelbergB (T : ℕ) (a D : Fin T → ℝ) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 (fun k : Fin T ↦ -(2 * a k * D k))

theorem stackelbergA1_def (T : ℕ) (γF : ℝ) :
    stackelbergA1 T γF = Matrix.diagonal (fun k : Fin T ↦ γF ^ ((k : ℕ) + 1)) := by rfl
theorem stackelbergA2_def (T : ℕ) (a : Fin T → ℝ) :
    stackelbergA2 T a = Matrix.diagonal (fun k : Fin T ↦ 2 * a k) := by rfl
theorem stackelbergB_def (T : ℕ) (a D : Fin T → ℝ) :
    stackelbergB T a D = WithLp.toLp 2 (fun k : Fin T ↦ -(2 * a k * D k)) := by rfl
@[simp, grind =] theorem stackelbergB_apply (T : ℕ) (a D : Fin T → ℝ) (k : Fin T) :
    stackelbergB T a D k = -(2 * a k * D k) := by rfl

/-- Pack `(x, y) ∈ ℝ^T × ℝ^T` into `EuclideanSpace ℝ (Fin (T + T))`. -/
def stackelbergPack {T : ℕ} (x y : EuclideanSpace ℝ (Fin T)) :
    EuclideanSpace ℝ (Fin (T + T)) :=
  WithLp.toLp 2 fun (idx : Fin (T + T)) ↦
    if h : (idx : ℕ) < T then x ⟨(idx : ℕ), h⟩ else y ⟨(idx : ℕ) - T, by omega⟩

/-- Leader component `x ∈ ℝ^T` of `w ∈ ℝ^{T + T}`. -/
def stackelbergFst {T : ℕ} (w : EuclideanSpace ℝ (Fin (T + T))) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 (fun k ↦ w (Fin.castAdd T k))

/-- Follower component `y ∈ ℝ^T` of `w ∈ ℝ^{T + T}`. -/
def stackelbergSnd {T : ℕ} (w : EuclideanSpace ℝ (Fin (T + T))) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 (fun k ↦ w (Fin.natAdd T k))

theorem stackelbergPack_def {T : ℕ} (x y : EuclideanSpace ℝ (Fin T)) :
    stackelbergPack x y = WithLp.toLp 2 fun (idx : Fin (T + T)) ↦
      if h : (idx : ℕ) < T then x ⟨(idx : ℕ), h⟩ else y ⟨(idx : ℕ) - T, by omega⟩ := by rfl
theorem stackelbergFst_def {T : ℕ} (w : EuclideanSpace ℝ (Fin (T + T))) :
    stackelbergFst w = WithLp.toLp 2 (fun k ↦ w (Fin.castAdd T k)) := by rfl
theorem stackelbergSnd_def {T : ℕ} (w : EuclideanSpace ℝ (Fin (T + T))) :
    stackelbergSnd w = WithLp.toLp 2 (fun k ↦ w (Fin.natAdd T k)) := by rfl

@[simp, grind =] theorem stackelbergFst_apply {T : ℕ} (w : EuclideanSpace ℝ (Fin (T + T)))
    (k : Fin T) : stackelbergFst w k = w (Fin.castAdd T k) := by rfl
@[simp, grind =] theorem stackelbergSnd_apply {T : ℕ} (w : EuclideanSpace ℝ (Fin (T + T)))
    (k : Fin T) : stackelbergSnd w k = w (Fin.natAdd T k) := by rfl

@[simp, grind =] theorem stackelbergFst_pack {T : ℕ} (x y : EuclideanSpace ℝ (Fin T)) :
    stackelbergFst (stackelbergPack x y) = x := by
  ext k; simp [stackelbergFst_def, stackelbergPack_def]

@[simp, grind =] theorem stackelbergSnd_pack {T : ℕ} (x y : EuclideanSpace ℝ (Fin T)) :
    stackelbergSnd (stackelbergPack x y) = y := by
  ext k; simp [stackelbergSnd_def, stackelbergPack_def]

@[simp, grind =] theorem stackelbergPack_eta {T : ℕ} (w : EuclideanSpace ℝ (Fin (T + T))) :
    stackelbergPack (stackelbergFst w) (stackelbergSnd w) = w := by
  ext idx
  rw [stackelbergPack_def, stackelbergFst_def, stackelbergSnd_def]
  dsimp only
  split_ifs with h
  · exact congrArg w.ofLp (by ext; rfl)
  · exact congrArg w.ofLp (by ext; dsimp only [Fin.val_natAdd]; omega)

/-- Single-level NLP objective `f_L(x, y)` on `ℝ^{T + T}` (§6.2). -/
def stackelbergSingleObj (T : ℕ) (γL c₁ c₂ : ℝ) (w : EuclideanSpace ℝ (Fin (T + T))) : ℝ :=
  stackelbergLeaderObj T γL c₁ c₂ (stackelbergFst w) (stackelbergSnd w)

/-- Single-level equality constraint `h(x, y) = A₁ x + A₂ y + b` (§6.2). -/
def stackelbergEqConstraint (T : ℕ) (γF : ℝ) (a D : Fin T → ℝ)
    (w : EuclideanSpace ℝ (Fin (T + T))) : EuclideanSpace ℝ (Fin T) :=
  (stackelbergA1 T γF).toEuclideanLin (stackelbergFst w) +
    (stackelbergA2 T a).toEuclideanLin (stackelbergSnd w) + stackelbergB T a D

/-- Single-level inequality constraint `g(x, y) = -x ≤ 0` (§6.2). -/
def stackelbergIneqConstraint (T : ℕ) (w : EuclideanSpace ℝ (Fin (T + T))) :
    EuclideanSpace ℝ (Fin T) := -stackelbergFst w

theorem stackelbergSingleObj_def (T : ℕ) (γL c₁ c₂ : ℝ) (w : EuclideanSpace ℝ (Fin (T + T))) :
    stackelbergSingleObj T γL c₁ c₂ w =
      stackelbergLeaderObj T γL c₁ c₂ (stackelbergFst w) (stackelbergSnd w) := by rfl
theorem stackelbergEqConstraint_def (T : ℕ) (γF : ℝ) (a D : Fin T → ℝ)
    (w : EuclideanSpace ℝ (Fin (T + T))) :
    stackelbergEqConstraint T γF a D w =
      (stackelbergA1 T γF).toEuclideanLin (stackelbergFst w) +
        (stackelbergA2 T a).toEuclideanLin (stackelbergSnd w) + stackelbergB T a D := by rfl
theorem stackelbergIneqConstraint_def (T : ℕ) (w : EuclideanSpace ℝ (Fin (T + T))) :
    stackelbergIneqConstraint T w = -stackelbergFst w := by rfl
@[simp, grind =] theorem stackelbergIneqConstraint_apply (T : ℕ)
    (w : EuclideanSpace ℝ (Fin (T + T))) (k : Fin T) :
    stackelbergIneqConstraint T w k = -w (Fin.castAdd T k) := by rfl

/-- Exact gradient `∇_y f_F(x, y) = A₁ x + A₂ y + b` (`BiOpT_Stackelberg.tex`, line 26). -/
theorem gradient_stackelbergFollowerObj (T : ℕ) (γF : ℝ) (a D : Fin T → ℝ)
    (x y : EuclideanSpace ℝ (Fin T)) :
    gradient (stackelbergFollowerObj T γF a D x) y =
      (stackelbergA1 T γF).toEuclideanLin x + (stackelbergA2 T a).toEuclideanLin y +
        stackelbergB T a D := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, show stackelbergFollowerObj T γF a D x =
    fun u ↦ ∑ k : Fin T, (γF ^ ((k : ℕ) + 1) * x k * u k + a k * (D k - u k) ^ 2) from
    funext fun _ ↦ stackelbergFollowerObj_def ..]
  have hterm : ∀ k : Fin T, HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin T) ↦ γF ^ ((k : ℕ) + 1) * x k * u k + a k * (D k - u k) ^ 2)
      ((γF ^ ((k : ℕ) + 1) * x k + 2 * a k * y k - 2 * a k * D k) •
        EuclideanSpace.proj (𝕜 := ℝ) k) y := fun k ↦ by
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := y)
    have h1 := hp.const_mul (γF ^ ((k : ℕ) + 1) * x k)
    have h2 := (((hasFDerivAt_const (D k) y).sub hp).pow 2).const_mul (a k)
    refine (h1.add h2).congr_fderiv ?_
    ext v; simp [EuclideanSpace.proj]; ring
  refine (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k).congr_fderiv ?_
  ext v
  simp only [sum_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    PiLp.add_apply, stackelbergA1_def, stackelbergA2_def, stackelbergB_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- `2 * min_k a_k`-strong convexity of `y ↦ f_F(x, y)` (`BiOpT_Stackelberg.tex`, line 23). -/
theorem isStronglyConvex_stackelbergFollowerObj {T : ℕ} [NeZero T] (γF : ℝ)
    {a : Fin T → ℝ} (ha : ∀ k, 0 < a k) (D : Fin T → ℝ) (x : EuclideanSpace ℝ (Fin T)) :
    let aMin := Finset.univ.inf' Finset.univ_nonempty a
    IsStronglyConvex (2 * aMin) (stackelbergFollowerObj T γF a D x) := by
  intro aMin
  have haMin_pos : 0 < aMin := (Finset.lt_inf'_iff _).mpr fun k _ ↦ ha k
  rw [isStronglyConvex_iff_convex_sub]
  refine ⟨by positivity, ?_⟩
  have hfn : (fun y : EuclideanSpace ℝ (Fin T) ↦
      stackelbergFollowerObj T γF a D x y - (2 * aMin) / 2 * ‖y‖ ^ 2) =
      fun y ↦ (∑ k : Fin T, (a k - aMin) * (y k) ^ 2) +
        (∑ k : Fin T, (γF ^ ((k : ℕ) + 1) * x k - 2 * a k * D k) * y k) +
        ∑ k : Fin T, a k * (D k) ^ 2 := by
    ext y
    have hnorm : ‖y‖ ^ 2 = ∑ k : Fin T, (y k) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [stackelbergFollowerObj_def, hnorm, mul_div_cancel_left₀ _ two_ne_zero, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfn]
  have hsq : ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin T) ↦
      ∑ k : Fin T, (a k - aMin) * (y k) ^ 2) :=
    convexOn_finset_sum Finset.univ fun k _ ↦
      ((Even.convexOn_pow (by decide : Even 2)).smul
        (sub_nonneg.mpr (Finset.inf'_le a (Finset.mem_univ k)))).comp_linearMap
        (EuclideanSpace.proj (𝕜 := ℝ) k).toLinearMap
  have hlin : ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin T) ↦
      ∑ k : Fin T, (γF ^ ((k : ℕ) + 1) * x k - 2 * a k * D k) * y k) := by
    rw [show (fun y : EuclideanSpace ℝ (Fin T) ↦
      ∑ k : Fin T, (γF ^ ((k : ℕ) + 1) * x k - 2 * a k * D k) * y k) =
      ⇑(∑ k : Fin T, (γF ^ ((k : ℕ) + 1) * x k - 2 * a k * D k) •
        (EuclideanSpace.proj (𝕜 := ℝ) k).toLinearMap) by ext y; simp [LinearMap.sum_apply]]
    exact LinearMap.convexOn _ convex_univ
  exact (hsq.add hlin).add_const _

/-- Exact characterization of the unique follower best response `y⋆(x)` (`BiOpT_Stackelberg.tex`,
lines 26–63). -/
theorem stackelbergFollower_isMinOn_iff {T : ℕ} (γF : ℝ) {a : Fin T → ℝ} (ha : ∀ k, 0 < a k)
    (D : Fin T → ℝ) (x yStar : EuclideanSpace ℝ (Fin T)) :
    (IsMinOn (stackelbergFollowerObj T γF a D x) Set.univ yStar ↔
      gradient (stackelbergFollowerObj T γF a D x) yStar = 0) ∧
    (gradient (stackelbergFollowerObj T γF a D x) yStar = 0 ↔
      (stackelbergA1 T γF).toEuclideanLin x + (stackelbergA2 T a).toEuclideanLin yStar +
        stackelbergB T a D = 0) ∧
    ((stackelbergA1 T γF).toEuclideanLin x + (stackelbergA2 T a).toEuclideanLin yStar +
        stackelbergB T a D = 0 ↔
      ∀ k : Fin T, yStar k = D k - (γF ^ ((k : ℕ) + 1) / (2 * a k)) * x k) := by
  let yOpt : EuclideanSpace ℝ (Fin T) :=
    WithLp.toLp 2 (fun k : Fin T ↦ D k - (γF ^ ((k : ℕ) + 1) / (2 * a k)) * x k)
  have hsq_id : ∀ y : EuclideanSpace ℝ (Fin T),
      stackelbergFollowerObj T γF a D x y - stackelbergFollowerObj T γF a D x yOpt =
        ∑ k : Fin T, a k * (y k - yOpt k) ^ 2 := fun y ↦ by
    rw [stackelbergFollowerObj_def, stackelbergFollowerObj_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [yOpt]; field_simp [(ha k).ne']; ring
  have hlin_iff : (stackelbergA1 T γF).toEuclideanLin x + (stackelbergA2 T a).toEuclideanLin yStar +
      stackelbergB T a D = 0 ↔ ∀ k : Fin T, yStar k = yOpt k := by
    rw [PiLp.ext_iff]; refine forall_congr' fun k ↦ ?_
    simp only [PiLp.add_apply, PiLp.zero_apply, stackelbergA1_def, stackelbergA2_def,
      stackelbergB_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, yOpt]
    constructor <;> intro hk
    · have ha2 : 2 * a k ≠ 0 := by linarith [ha k]
      apply mul_left_cancel₀ ha2; field_simp [(ha k).ne']; linarith
    · rw [hk]; field_simp [(ha k).ne']; ring
  have hmin_iff : IsMinOn (stackelbergFollowerObj T γF a D x) Set.univ yStar ↔
      ∀ k : Fin T, yStar k = yOpt k := by
    constructor
    · intro hmin k
      have hle : stackelbergFollowerObj T γF a D x yStar ≤
          stackelbergFollowerObj T γF a D x yOpt := hmin (mem_univ yOpt)
      have hsum_le : ∑ j : Fin T, a j * (yStar j - yOpt j) ^ 2 ≤ 0 := by
        linarith [hsq_id yStar]
      have hterm0 : a k * (yStar k - yOpt k) ^ 2 = 0 := le_antisymm
        ((Finset.single_le_sum (f := fun j ↦ a j * (yStar j - yOpt j) ^ 2)
          (fun j _ ↦ mul_nonneg (ha j).le (sq_nonneg _)) (Finset.mem_univ k)).trans hsum_le)
        (mul_nonneg (ha k).le (sq_nonneg _))
      have hsq0 : (yStar k - yOpt k) ^ 2 = 0 := (mul_eq_zero.mp hterm0).resolve_left (ha k).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · intro heq y _
      have hyStar : yStar = yOpt := by ext k; exact heq k
      rw [hyStar]; change stackelbergFollowerObj T γF a D x yOpt ≤
        stackelbergFollowerObj T γF a D x y
      linarith [hsq_id y, show 0 ≤ ∑ k : Fin T, a k * (y k - yOpt k) ^ 2 from
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k).le (sq_nonneg _)]
  have hgrad_eq := gradient_stackelbergFollowerObj T γF a D x yStar
  exact ⟨hmin_iff.trans (hlin_iff.symm.trans (by rw [hgrad_eq])), by rw [hgrad_eq], hlin_iff⟩

/-- **Exact equivalence between Stackelberg bilevel game and single-level constrained NLP**
(§6.2). -/
theorem stackelberg_bilevel_iff_singleLevel {T : ℕ} (γL c₁ c₂ γF : ℝ)
    {a : Fin T → ℝ} (ha : ∀ k, 0 < a k) (D : Fin T → ℝ)
    (xStar yStar : EuclideanSpace ℝ (Fin T)) :
    IsBilevelSolution (stackelbergLeaderObj T γL c₁ c₂) (stackelbergFollowerObj T γF a D)
        (nonnegOrthant T) xStar yStar ↔
      stackelbergPack xStar yStar ∈ feasibleSet (stackelbergEqConstraint T γF a D)
          (stackelbergIneqConstraint T) ∧
        IsMinOn (stackelbergSingleObj T γL c₁ c₂)
          (feasibleSet (stackelbergEqConstraint T γF a D) (stackelbergIneqConstraint T))
          (stackelbergPack xStar yStar) := by
  have hfeas_iff : ∀ x y : EuclideanSpace ℝ (Fin T),
      stackelbergPack x y ∈ feasibleSet (stackelbergEqConstraint T γF a D)
        (stackelbergIneqConstraint T) ↔
      x ∈ nonnegOrthant T ∧ IsMinOn (stackelbergFollowerObj T γF a D x) Set.univ y := fun x y ↦ by
    obtain ⟨hm1, hm2, _⟩ := stackelbergFollower_isMinOn_iff γF ha D x y
    rw [mem_feasibleSet_iff, stackelbergEqConstraint_def, stackelbergIneqConstraint_def,
      stackelbergFst_pack, stackelbergSnd_pack, hm1.trans hm2, mem_nonnegOrthant_iff]
    exact ⟨fun ⟨heq, hineq⟩ ↦ ⟨fun k ↦ neg_nonpos.mp (hineq k), heq⟩,
      fun ⟨hx, heq⟩ ↦ ⟨heq, fun k ↦ neg_nonpos.mpr (hx k)⟩⟩
  rw [isBilevelSolution_iff, hfeas_iff]
  refine ⟨fun ⟨hxS, hyS, hopt⟩ ↦ ⟨⟨hxS, hyS⟩, fun w hw ↦ ?_⟩,
    fun ⟨⟨hxS, hyS⟩, hmin⟩ ↦ ⟨hxS, hyS, fun x hx y hy ↦ ?_⟩⟩
  · change stackelbergSingleObj T γL c₁ c₂ (stackelbergPack xStar yStar) ≤
      stackelbergSingleObj T γL c₁ c₂ w
    rw [← stackelbergPack_eta w] at hw ⊢
    obtain ⟨hx, hy⟩ := (hfeas_iff (stackelbergFst w) (stackelbergSnd w)).mp hw
    simpa only [stackelbergSingleObj_def, stackelbergFst_pack, stackelbergSnd_pack] using
      hopt _ hx _ hy
  · have hle : stackelbergSingleObj T γL c₁ c₂ (stackelbergPack xStar yStar) ≤
        stackelbergSingleObj T γL c₁ c₂ (stackelbergPack x y) :=
      hmin ((hfeas_iff x y).mpr ⟨hx, hy⟩)
    simpa only [stackelbergSingleObj_def, stackelbergFst_pack, stackelbergSnd_pack] using hle

/-- **Global LICQ** for the Stackelberg single-level NLP at every state `w ∈ ℝ^{T + T}`
(`BiOpT_Stackelberg.tex`, lines 58–66). -/
theorem stackelberg_hasLICQ {T : ℕ} (γF : ℝ) {a : Fin T → ℝ} (ha : ∀ k, 0 < a k)
    (D : Fin T → ℝ) (w : EuclideanSpace ℝ (Fin (T + T))) :
    HasLICQ (stackelbergEqConstraint T γF a D) (stackelbergIneqConstraint T) w := by
  have hgrad_eq : ∀ i : Fin T, gradient (fun u ↦ stackelbergEqConstraint T γF a D u i) w =
      γF ^ ((i : ℕ) + 1) • EuclideanSpace.single (Fin.castAdd T i) 1 +
        (2 * a i) • EuclideanSpace.single (Fin.natAdd T i) 1 := fun i ↦ by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt, show (fun u ↦ stackelbergEqConstraint T γF a D u i) =
      fun u : EuclideanSpace ℝ (Fin (T + T)) ↦ γF ^ ((i : ℕ) + 1) * u (Fin.castAdd T i) +
        2 * a i * u (Fin.natAdd T i) + -(2 * a i * D i) by
      ext u; simp [stackelbergEqConstraint_def, stackelbergA1_def, stackelbergA2_def,
        Matrix.toEuclideanLin, Matrix.mulVec_diagonal]]
    have hp1 := ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd T i)).hasFDerivAt (x := w)).const_mul
      (γF ^ ((i : ℕ) + 1))
    have hp2 := ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd T i)).hasFDerivAt (x := w)).const_mul
      (2 * a i)
    refine ((hp1.add hp2).add_const _).congr_fderiv ?_
    ext v; simp [EuclideanSpace.proj, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_left]
  have hgrad_ineq : ∀ j : Fin T, gradient (fun u ↦ stackelbergIneqConstraint T u j) w =
      -EuclideanSpace.single (Fin.castAdd T j) 1 := fun j ↦ by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt, show (fun u ↦ stackelbergIneqConstraint T u j) =
      fun u : EuclideanSpace ℝ (Fin (T + T)) ↦ -u (Fin.castAdd T j) from funext fun _ ↦ rfl]
    refine ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd T j)).hasFDerivAt (x := w)).neg.congr_fderiv
      ?_
    ext v; simp [EuclideanSpace.proj, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_left]
  have hs_cn : ∀ i k : Fin T,
      (EuclideanSpace.single (Fin.castAdd T i) (1 : ℝ) :
        EuclideanSpace ℝ (Fin (T + T))) (Fin.natAdd T k) = 0 := fun i k ↦ by
    simp only [PiLp.single_apply, Fin.natAdd_eq_addNat, ite_eq_right_iff, one_ne_zero, imp_false]
    intro h
    have hval := congrArg Fin.val h
    dsimp only [Fin.val_addNat, Fin.val_castAdd] at hval
    omega
  have hs_nn : ∀ i k : Fin T,
      (EuclideanSpace.single (Fin.natAdd T i) (1 : ℝ) :
        EuclideanSpace ℝ (Fin (T + T))) (Fin.natAdd T k) = if i = k then 1 else 0 := fun i k ↦ by
    simp [EuclideanSpace.single, eq_comm]
  have hs_cc : ∀ i k : Fin T,
      (EuclideanSpace.single (Fin.castAdd T i) (1 : ℝ) :
        EuclideanSpace ℝ (Fin (T + T))) (Fin.castAdd T k) = if i = k then 1 else 0 := fun i k ↦ by
    simp [EuclideanSpace.single, eq_comm]
  rw [hasLICQ_iff_forall_sum_eq_zero]
  intro lam mu _ hsum
  have hlam : lam = 0 := funext fun k ↦ by
    have hk := congrArg (fun u : EuclideanSpace ℝ (Fin (T + T)) ↦ u (Fin.natAdd T k)) hsum
    simp only [PiLp.add_apply, PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply, hgrad_eq,
      hgrad_ineq, PiLp.smul_apply, PiLp.neg_apply, hs_cn, hs_nn, smul_eq_mul, mul_zero, zero_add,
      neg_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at hk
    dsimp only [Pi.zero_apply]; nlinarith [ha k]
  subst hlam
  refine ⟨rfl, funext fun k ↦ ?_⟩
  have hk := congrArg (fun u : EuclideanSpace ℝ (Fin (T + T)) ↦ u (Fin.castAdd T k)) hsum
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, WithLp.ofLp_sum,
    Finset.sum_apply, hgrad_ineq, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, hs_cc,
    smul_eq_mul, mul_neg, mul_ite, mul_one, mul_zero, neg_ite, neg_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hk
  dsimp only [Pi.zero_apply]; linarith

end StackelbergBilevel

/-! ### 3. Inverted Pendulum Closed-Loop NMPC Formulation (§6.3) -/

section InvertedPendulumNMPC

/-- Continuous-time inverted pendulum dynamics `f_p(x, u)` (`NMPC.tex`, line 1). -/
def pendulumField (mPend lPend bVisc grav : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1,
    (grav / lPend) * Real.sin (x 0) - (bVisc / (mPend * lPend ^ 2)) * x 1 +
      (1 / (mPend * lPend ^ 2)) * u]

theorem pendulumField_def (mPend lPend bVisc grav : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    pendulumField mPend lPend bVisc grav x u =
      WithLp.toLp 2 ![x 1, (grav / lPend) * Real.sin (x 0) -
        (bVisc / (mPend * lPend ^ 2)) * x 1 + (1 / (mPend * lPend ^ 2)) * u] := by rfl

@[simp, grind =] theorem pendulumField_apply_zero (mPend lPend bVisc grav : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    pendulumField mPend lPend bVisc grav x u 0 = x 1 := by rfl

@[simp, grind =] theorem pendulumField_apply_one (mPend lPend bVisc grav : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    pendulumField mPend lPend bVisc grav x u 1 =
      (grav / lPend) * Real.sin (x 0) - (bVisc / (mPend * lPend ^ 2)) * x 1 +
        (1 / (mPend * lPend ^ 2)) * u := by rfl

/-- Forward-Euler discrete-time pendulum dynamics `f_p^d(x, u) = x + dt • f_p(x, u)` (`NMPC.tex`,
line 14). -/
def pendulumEulerStep (dt mPend lPend bVisc grav : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x + dt • pendulumField mPend lPend bVisc grav x u

theorem pendulumEulerStep_def (dt mPend lPend bVisc grav : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    pendulumEulerStep dt mPend lPend bVisc grav x u =
      x + dt • pendulumField mPend lPend bVisc grav x u := by rfl

@[simp, grind =] theorem pendulumEulerStep_apply (dt mPend lPend bVisc grav : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) (i : Fin 2) :
    pendulumEulerStep dt mPend lPend bVisc grav x u i =
      x i + dt * pendulumField mPend lPend bVisc grav x u i := by rfl

/-- Upright equilibrium `f_p(0, 0) = 0` (`NMPC.tex`, line 3). -/
@[simp, grind =] theorem pendulumField_zero (mPend lPend bVisc grav : ℝ) :
    pendulumField mPend lPend bVisc grav 0 0 = 0 := by
  ext i; fin_cases i <;> simp [pendulumField_def]

/-- Discrete-time upright fixed point `f_p^d(0, 0) = 0`. -/
@[simp, grind =] theorem pendulumEulerStep_zero (dt mPend lPend bVisc grav : ℝ) :
    pendulumEulerStep dt mPend lPend bVisc grav 0 0 = 0 := by
  rw [pendulumEulerStep_def, pendulumField_zero, smul_zero, add_zero]

/-- `C^∞` smoothness of `pendulumField` on `ℝ² × ℝ`. -/
theorem contDiff_pendulumField (mPend lPend bVisc grav : ℝ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      pendulumField mPend lPend bVisc grav p.1 p.2) := by
  have h0 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
  have h1 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
  refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact h1
  · change ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (grav / lPend) * Real.sin (p.1 0) - (bVisc / (mPend * lPend ^ 2)) * p.1 1 +
        (1 / (mPend * lPend ^ 2)) * p.2)
    exact ((contDiff_const.mul (Real.contDiff_sin.comp h0)).sub
      (contDiff_const.mul h1)).add (contDiff_const.mul contDiff_snd)

/-- `C^∞` smoothness of `pendulumEulerStep` on `ℝ² × ℝ`. -/
theorem contDiff_pendulumEulerStep (dt mPend lPend bVisc grav : ℝ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      pendulumEulerStep dt mPend lPend bVisc grav p.1 p.2) :=
  contDiff_fst.add ((contDiff_pendulumField mPend lPend bVisc grav).const_smul dt)

/-- Extract stage state `x_k ∈ ℝ²` (`k = 0, …, Np`) from joint NMPC vector
`z ∈ ℝ^{2(Np + 1) + Np}`. -/
def nmpcStateX {Np : ℕ} (z : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np)))
    (k : Fin (Np + 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z ⟨2 * (k : ℕ), by omega⟩, z ⟨2 * (k : ℕ) + 1, by omega⟩]

/-- Extract stage input `u_k ∈ ℝ` (`k = 0, …, Np - 1`) from joint NMPC vector `z`. -/
def nmpcInputU {Np : ℕ} (z : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np))) (k : Fin Np) : ℝ :=
  z ⟨2 * (Np + 1) + (k : ℕ), by omega⟩

/-- Pack state trajectory `xs` and control sequence `us` into `ℝ^{2(Np + 1) + Np}`. -/
def nmpcPack {Np : ℕ} (xs : Fin (Np + 1) → EuclideanSpace ℝ (Fin 2)) (us : Fin Np → ℝ) :
    EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np)) :=
  WithLp.toLp 2 fun (idx : Fin (2 * (Np + 1) + Np)) ↦
    if h : (idx : ℕ) < 2 * (Np + 1) then
      xs ⟨(idx : ℕ) / 2, by omega⟩ ⟨(idx : ℕ) % 2, by omega⟩
    else us ⟨(idx : ℕ) - 2 * (Np + 1), by omega⟩

theorem nmpcStateX_def {Np : ℕ} (z : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np)))
    (k : Fin (Np + 1)) :
    nmpcStateX z k = WithLp.toLp 2 ![z ⟨2 * (k : ℕ), by omega⟩, z ⟨2 * (k : ℕ) + 1, by omega⟩] := by
  rfl
theorem nmpcInputU_def {Np : ℕ} (z : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np))) (k : Fin Np) :
    nmpcInputU z k = z ⟨2 * (Np + 1) + (k : ℕ), by omega⟩ := by rfl
theorem nmpcPack_def {Np : ℕ} (xs : Fin (Np + 1) → EuclideanSpace ℝ (Fin 2)) (us : Fin Np → ℝ) :
    nmpcPack xs us = WithLp.toLp 2 fun (idx : Fin (2 * (Np + 1) + Np)) ↦
      if h : (idx : ℕ) < 2 * (Np + 1) then
        xs ⟨(idx : ℕ) / 2, by omega⟩ ⟨(idx : ℕ) % 2, by omega⟩
      else us ⟨(idx : ℕ) - 2 * (Np + 1), by omega⟩ := by rfl

@[simp, grind =] theorem nmpcStateX_zero {Np : ℕ} (k : Fin (Np + 1)) :
    nmpcStateX (0 : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np))) k = 0 := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] theorem nmpcInputU_zero {Np : ℕ} (k : Fin Np) :
    nmpcInputU (0 : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np))) k = 0 := by rfl

@[simp, grind =] theorem nmpcStateX_pack {Np : ℕ}
    (xs : Fin (Np + 1) → EuclideanSpace ℝ (Fin 2)) (us : Fin Np → ℝ) (k : Fin (Np + 1)) :
    nmpcStateX (nmpcPack xs us) k = xs k := by
  ext i; fin_cases i
  · have hlt : 2 * (k : ℕ) < 2 * (Np + 1) := by omega
    simp [nmpcStateX_def, nmpcPack_def, hlt]
  · have hlt : 2 * (k : ℕ) + 1 < 2 * (Np + 1) := by omega
    simp [nmpcStateX_def, nmpcPack_def, hlt,
      show (⟨(2 * (k : ℕ) + 1) / 2, by omega⟩ : Fin (Np + 1)) = k by ext; dsimp only; omega]

@[simp, grind =] theorem nmpcInputU_pack {Np : ℕ}
    (xs : Fin (Np + 1) → EuclideanSpace ℝ (Fin 2)) (us : Fin Np → ℝ) (k : Fin Np) :
    nmpcInputU (nmpcPack xs us) k = us k := by
  have hge : ¬ (2 * (Np + 1) + (k : ℕ) < 2 * (Np + 1)) := by omega
  simp [nmpcInputU_def, nmpcPack_def, hge]

/-- Finite-horizon quadratic NMPC cost (`NMPC.tex`, line 6). -/
def nmpcObj {Np : ℕ} (PF Q : Matrix (Fin 2) (Fin 2) ℝ) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np))) : ℝ :=
  ⟪nmpcStateX z (Fin.last Np), PF.toEuclideanLin (nmpcStateX z (Fin.last Np))⟫_ℝ +
    ∑ k : Fin Np,
      (⟪nmpcStateX z k.castSucc, Q.toEuclideanLin (nmpcStateX z k.castSucc)⟫_ℝ +
        R * (nmpcInputU z k) ^ 2)

theorem nmpcObj_def {Np : ℕ} (PF Q : Matrix (Fin 2) (Fin 2) ℝ) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np))) :
    nmpcObj PF Q R z =
      ⟪nmpcStateX z (Fin.last Np), PF.toEuclideanLin (nmpcStateX z (Fin.last Np))⟫_ℝ +
        ∑ k : Fin Np,
          (⟪nmpcStateX z k.castSucc, Q.toEuclideanLin (nmpcStateX z k.castSucc)⟫_ℝ +
            R * (nmpcInputU z k) ^ 2) := by rfl

/-- NMPC initial-state and Euler-dynamics equality constraints (`NMPC.tex`, line 7). -/
def nmpcEqConstraint {Np : ℕ} (dt mPend lPend bVisc grav : ℝ)
    (xInit : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np))) : EuclideanSpace ℝ (Fin (2 * (Np + 1))) :=
  WithLp.toLp 2 fun (idx : Fin (2 * (Np + 1))) ↦
    if h0 : (idx : ℕ) / 2 = 0 then (nmpcStateX z 0 - xInit) ⟨(idx : ℕ) % 2, by omega⟩
    else
      let k : Fin Np := ⟨(idx : ℕ) / 2 - 1, by omega⟩
      (nmpcStateX z k.succ -
        pendulumEulerStep dt mPend lPend bVisc grav (nmpcStateX z k.castSucc)
          (nmpcInputU z k)) ⟨(idx : ℕ) % 2, by omega⟩

theorem nmpcEqConstraint_def {Np : ℕ} (dt mPend lPend bVisc grav : ℝ)
    (xInit : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np))) :
    nmpcEqConstraint dt mPend lPend bVisc grav xInit z =
      WithLp.toLp 2 fun (idx : Fin (2 * (Np + 1))) ↦
        if h0 : (idx : ℕ) / 2 = 0 then (nmpcStateX z 0 - xInit) ⟨(idx : ℕ) % 2, by omega⟩
        else
          let k : Fin Np := ⟨(idx : ℕ) / 2 - 1, by omega⟩
          (nmpcStateX z k.succ -
            pendulumEulerStep dt mPend lPend bVisc grav (nmpcStateX z k.castSucc)
              (nmpcInputU z k)) ⟨(idx : ℕ) % 2, by omega⟩ := by rfl

/-- NMPC total-effort, magnitude, and slew-rate inequality constraints (`NMPC.tex`, lines 9–10). -/
def nmpcIneqConstraint {Np : ℕ} (uTot uMax duMax : ℝ)
    (z : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np))) :
    EuclideanSpace ℝ (Fin (1 + 4 * (Np - 1))) :=
  WithLp.toLp 2 fun (j : Fin (1 + 4 * (Np - 1))) ↦
    if hj : (j : ℕ) = 0 then (∑ k : Fin Np, nmpcInputU z k) - uTot
    else
      let s := ((j : ℕ) - 1) / 4
      let r := ((j : ℕ) - 1) % 4
      let uk := nmpcInputU z ⟨s + 1, by omega⟩
      let ukPrev := nmpcInputU z ⟨s, by omega⟩
      if r = 0 then uk - uMax
      else if r = 1 then -uk - uMax
      else if r = 2 then (uk - ukPrev) - duMax
      else -(uk - ukPrev) - duMax

theorem nmpcIneqConstraint_def {Np : ℕ} (uTot uMax duMax : ℝ)
    (z : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np))) :
    nmpcIneqConstraint uTot uMax duMax z =
      WithLp.toLp 2 fun (j : Fin (1 + 4 * (Np - 1))) ↦
        if hj : (j : ℕ) = 0 then (∑ k : Fin Np, nmpcInputU z k) - uTot
        else
          let s := ((j : ℕ) - 1) / 4; let r := ((j : ℕ) - 1) % 4
          let uk := nmpcInputU z ⟨s + 1, by omega⟩; let ukPrev := nmpcInputU z ⟨s, by omega⟩
          if r = 0 then uk - uMax else if r = 1 then -uk - uMax
          else if r = 2 then (uk - ukPrev) - duMax else -(uk - ukPrev) - duMax := by rfl

/-- Equivalence between `nmpcEqConstraint = 0` and initial + Euler dynamics equations (`NMPC.tex`,
line 7). -/
theorem nmpcEqConstraint_eq_zero_iff {Np : ℕ} (dt mPend lPend bVisc grav : ℝ)
    (xInit : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np))) :
    nmpcEqConstraint dt mPend lPend bVisc grav xInit z = 0 ↔
      nmpcStateX z 0 = xInit ∧ ∀ k : Fin Np, nmpcStateX z k.succ =
        pendulumEulerStep dt mPend lPend bVisc grav (nmpcStateX z k.castSucc) (nmpcInputU z k) := by
  rw [nmpcEqConstraint_def, PiLp.ext_iff]
  constructor
  · intro hz; refine ⟨?_, fun k ↦ ?_⟩
    · ext c
      have hc := hz ⟨(c : ℕ), by omega⟩
      have hd0 : (c : ℕ) / 2 = 0 := by omega
      have hc_eq : (⟨(c : ℕ) % 2, by omega⟩ : Fin 2) = c := by ext; dsimp only; omega
      simp only [hd0, dite_true, hc_eq, PiLp.zero_apply, PiLp.sub_apply] at hc
      linarith
    · ext c
      have hc := hz ⟨2 * ((k : ℕ) + 1) + (c : ℕ), by omega⟩
      have hdn : (2 * ((k : ℕ) + 1) + (c : ℕ)) / 2 ≠ 0 := by omega
      have hk_eq : (⟨(2 * ((k : ℕ) + 1) + (c : ℕ)) / 2 - 1, by omega⟩ : Fin Np) = k := by
        ext; dsimp only; omega
      have hc_eq : (⟨(2 * ((k : ℕ) + 1) + (c : ℕ)) % 2, by omega⟩ : Fin 2) = c := by
        ext; dsimp only; omega
      simp only [hdn, dite_false, hk_eq, hc_eq, PiLp.zero_apply, PiLp.sub_apply] at hc
      linarith
  · rintro ⟨hx0, hstep⟩ idx
    simp only [PiLp.zero_apply]
    split_ifs with h0
    · rw [hx0, sub_self, PiLp.zero_apply]
    · rw [hstep ⟨(idx : ℕ) / 2 - 1, by omega⟩, sub_self, PiLp.zero_apply]

/-- Equivalence between `nmpcIneqConstraint ≤ 0` and total-effort, magnitude, and slew-rate bounds
(`NMPC.tex`, lines 9–10). -/
theorem nmpcIneqConstraint_nonpos_iff {Np : ℕ} (uTot uMax duMax : ℝ)
    (z : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np))) :
    (∀ j, nmpcIneqConstraint uTot uMax duMax z j ≤ 0) ↔
      (∑ k : Fin Np, nmpcInputU z k ≤ uTot) ∧
        ∀ k : Fin Np, (hk : 0 < (k : ℕ)) → |nmpcInputU z k| ≤ uMax ∧
          |nmpcInputU z k - nmpcInputU z ⟨(k : ℕ) - 1, by omega⟩| ≤ duMax := by
  rw [nmpcIneqConstraint_def]
  constructor
  · intro hj; refine ⟨?_, fun k hk ↦ ?_⟩
    · have h0 := hj ⟨0, by omega⟩
      simp only [dite_true] at h0; linarith
    · let s := (k : ℕ) - 1
      have hs : s < Np - 1 := by omega
      have hk_eq : (⟨s + 1, by omega⟩ : Fin Np) = k := by ext; dsimp only; omega
      have h1 := hj ⟨4 * s + 1, by omega⟩; have h2 := hj ⟨4 * s + 2, by omega⟩
      have h3 := hj ⟨4 * s + 3, by omega⟩; have h4 := hj ⟨4 * s + 4, by omega⟩
      have hd1 : (4 * s + 1 - 1) / 4 = s ∧ (4 * s + 1 - 1) % 4 = 0 := by omega
      have hd2 : (4 * s + 2 - 1) / 4 = s ∧ (4 * s + 2 - 1) % 4 = 1 := by omega
      have hd3 : (4 * s + 3 - 1) / 4 = s ∧ (4 * s + 3 - 1) % 4 = 2 := by omega
      have hd4 : (4 * s + 4 - 1) / 4 = s ∧ (4 * s + 4 - 1) % 4 = 3 := by omega
      simp only [show 4 * s + 1 ≠ 0 by omega, show 4 * s + 2 ≠ 0 by omega,
        show 4 * s + 3 ≠ 0 by omega, show 4 * s + 4 ≠ 0 by omega, dite_false, hd1.1, hd1.2,
        hd2.1, hd2.2, hd3.1, hd3.2, hd4.1, hd4.2, hk_eq] at h1 h2 h3 h4
      norm_num at h1 h2 h3 h4
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨htot, hbounds⟩ j
    dsimp only
    split_ifs with hj0 hr0 hr1 hr2
    · linarith
    · obtain ⟨hu, _⟩ := hbounds ⟨((j : ℕ) - 1) / 4 + 1, by omega⟩ (Nat.succ_pos _)
      linarith [(abs_le.mp hu).2]
    · obtain ⟨hu, _⟩ := hbounds ⟨((j : ℕ) - 1) / 4 + 1, by omega⟩ (Nat.succ_pos _)
      linarith [(abs_le.mp hu).1]
    · obtain ⟨_, hdu⟩ := hbounds ⟨((j : ℕ) - 1) / 4 + 1, by omega⟩ (Nat.succ_pos _)
      have hprev : (⟨((j : ℕ) - 1) / 4 + 1 - 1, by omega⟩ : Fin Np) =
          ⟨((j : ℕ) - 1) / 4, by omega⟩ := by ext; dsimp only; omega
      rw [hprev] at hdu; linarith [(abs_le.mp hdu).2]
    · obtain ⟨_, hdu⟩ := hbounds ⟨((j : ℕ) - 1) / 4 + 1, by omega⟩ (Nat.succ_pos _)
      have hprev : (⟨((j : ℕ) - 1) / 4 + 1 - 1, by omega⟩ : Fin Np) =
          ⟨((j : ℕ) - 1) / 4, by omega⟩ := by ext; dsimp only; omega
      rw [hprev] at hdu; linarith [(abs_le.mp hdu).1]

/-- **Feasibility, zero cost, global optimality, and uniqueness of the upright trajectory `z = 0`**
when `xInit = 0`, `PF, Q ≻ 0`, `R > 0`, and `uTot, uMax, duMax ≥ 0` (`NMPC.tex`, lines 3–14). -/
theorem nmpc_zero_isGlobalMin_and_unique {Np : ℕ} (dt mPend lPend bVisc grav : ℝ)
    {PF Q : Matrix (Fin 2) (Fin 2) ℝ} (hPF : PF.PosDef) (hQ : Q.PosDef) {R uTot uMax duMax : ℝ}
    (hR : 0 < R) (huTot : 0 ≤ uTot) (huMax : 0 ≤ uMax) (hduMax : 0 ≤ duMax) :
    let h := nmpcEqConstraint (Np := Np) dt mPend lPend bVisc grav 0
    let g := nmpcIneqConstraint (Np := Np) uTot uMax duMax
    (0 : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np))) ∈ feasibleSet h g ∧
      nmpcObj PF Q R (0 : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np))) = 0 ∧
      IsMinOn (nmpcObj PF Q R) (feasibleSet h g) 0 ∧
      ∀ z : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np)), nmpcObj PF Q R z ≤ 0 → z = 0 := by
  intro h g
  have hfeas0 : (0 : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np))) ∈ feasibleSet h g := by
    rw [mem_feasibleSet_iff, nmpcEqConstraint_eq_zero_iff, nmpcIneqConstraint_nonpos_iff]
    exact ⟨⟨by simp, fun _ ↦ by simp⟩, by simp [huTot], fun _ _ ↦ by simp [huMax, hduMax]⟩
  have hobj0 : nmpcObj PF Q R (0 : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np))) = 0 := by
    simp [nmpcObj_def]
  have hterm_nn : ∀ z : EuclideanSpace ℝ (Fin (2 * (Np + 1) + Np)),
      0 ≤ ⟪nmpcStateX z (Fin.last Np), PF.toEuclideanLin (nmpcStateX z (Fin.last Np))⟫_ℝ ∧
      ∀ k : Fin Np,
        0 ≤ ⟪nmpcStateX z k.castSucc, Q.toEuclideanLin (nmpcStateX z k.castSucc)⟫_ℝ +
          R * (nmpcInputU z k) ^ 2 := fun z ↦ by
    refine ⟨?_, fun k ↦ ?_⟩
    · rw [← Matrix.weightedNorm_sq_of_posSemidef hPF.posSemidef]; exact sq_nonneg _
    · rw [← Matrix.weightedNorm_sq_of_posSemidef hQ.posSemidef]; positivity
  refine ⟨hfeas0, hobj0, fun z _ ↦ ?_, fun z hz ↦ ?_⟩
  · change nmpcObj PF Q R 0 ≤ nmpcObj PF Q R z
    rw [hobj0, nmpcObj_def]
    exact add_nonneg (hterm_nn z).1 (Finset.sum_nonneg fun k _ ↦ (hterm_nn z).2 k)
  · rw [nmpcObj_def] at hz
    obtain ⟨hpf_nn, hsum_term_nn⟩ := hterm_nn z
    have hsum_nn : 0 ≤ ∑ k : Fin Np,
        (⟪nmpcStateX z k.castSucc, Q.toEuclideanLin (nmpcStateX z k.castSucc)⟫_ℝ +
          R * (nmpcInputU z k) ^ 2) := Finset.sum_nonneg fun k _ ↦ hsum_term_nn k
    have hpf0 : ⟪nmpcStateX z (Fin.last Np), PF.toEuclideanLin (nmpcStateX z (Fin.last Np))⟫_ℝ =
        0 := le_antisymm (by linarith) hpf_nn
    have hsum0 : ∑ k : Fin Np,
        (⟪nmpcStateX z k.castSucc, Q.toEuclideanLin (nmpcStateX z k.castSucc)⟫_ℝ +
          R * (nmpcInputU z k) ^ 2) = 0 := le_antisymm (by linarith) hsum_nn
    have hx_last : nmpcStateX z (Fin.last Np) = 0 := by
      rw [← Matrix.weightedNorm_sq_of_posSemidef hPF.posSemidef, sq_eq_zero_iff,
        Matrix.weightedNorm_eq_zero_iff_of_posDef hPF] at hpf0
      exact hpf0
    have hstage : ∀ k : Fin Np, nmpcStateX z k.castSucc = 0 ∧ nmpcInputU z k = 0 := fun k ↦ by
      have hk0 : ⟪nmpcStateX z k.castSucc, Q.toEuclideanLin (nmpcStateX z k.castSucc)⟫_ℝ +
          R * (nmpcInputU z k) ^ 2 = 0 := le_antisymm
        ((Finset.single_le_sum (fun j _ ↦ hsum_term_nn j) (Finset.mem_univ k)).trans_eq hsum0)
        (hsum_term_nn k)
      rw [← Matrix.weightedNorm_sq_of_posSemidef hQ.posSemidef] at hk0
      have hq_nn : 0 ≤ Q.weightedNorm (nmpcStateX z k.castSucc) ^ 2 := sq_nonneg _
      have hu_nn : 0 ≤ R * (nmpcInputU z k) ^ 2 := by positivity
      have hxk : Q.weightedNorm (nmpcStateX z k.castSucc) ^ 2 = 0 := le_antisymm (by linarith) hq_nn
      have huk : R * (nmpcInputU z k) ^ 2 = 0 := le_antisymm (by linarith) hu_nn
      exact ⟨(Matrix.weightedNorm_eq_zero_iff_of_posDef hQ).mp (sq_eq_zero_iff.mp hxk),
        sq_eq_zero_iff.mp ((mul_eq_zero.mp huk).resolve_left hR.ne')⟩
    have hx_all : ∀ k : Fin (Np + 1), nmpcStateX z k = 0 :=
      Fin.lastCases hx_last fun k ↦ (hstage k).1
    ext idx
    by_cases hlt : (idx : ℕ) < 2 * (Np + 1)
    · have hk := hx_all ⟨(idx : ℕ) / 2, by omega⟩
      by_cases hmod : (idx : ℕ) % 2 = 0
      · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hk
        simpa [nmpcStateX_def, show (⟨2 * ((idx : ℕ) / 2), by omega⟩ :
          Fin (2 * (Np + 1) + Np)) = idx by ext; dsimp only; omega] using h0
      · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hk
        simpa [nmpcStateX_def, show (⟨2 * ((idx : ℕ) / 2) + 1, by omega⟩ :
          Fin (2 * (Np + 1) + Np)) = idx by ext; dsimp only; omega] using h1
    · have hu := (hstage ⟨(idx : ℕ) - 2 * (Np + 1), by omega⟩).2
      simpa [nmpcInputU_def, show (⟨2 * (Np + 1) + ((idx : ℕ) - 2 * (Np + 1)), by omega⟩ :
        Fin (2 * (Np + 1) + Np)) = idx by ext; dsimp only; omega] using hu

/-- Concrete joint non-vacuity witness instantiating the §6.1 Rosenbrock–Suzuki benchmark,
§6.2 multi-period (`T = 2`) Stackelberg bilevel game with paper parameters
(`γL = 99/100`, `γF = 95/100`, `c₁ = c₂ = 10`), and §6.3 horizon-`Np = 20` inverted-pendulum NMPC
with paper weights (`Q = diag(10, 1/10)`, `R = 1/10`, `PF = 50 • Q`). -/
theorem examples_benchmark_witness :
    let Q_nmpc : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, (1 / 10 : ℝ)]
    let PF_nmpc : Matrix (Fin 2) (Fin 2) ℝ := (50 : ℝ) • Q_nmpc
    (rosenbrockSuzukiObj rosenbrockSuzukiOptX = -44 ∧
      IsKKT rosenbrockSuzukiObj (0 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 0))
        rosenbrockSuzukiIneq rosenbrockSuzukiOptX 0 rosenbrockSuzukiOptMu ∧
      HasLICQ (0 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 0))
        rosenbrockSuzukiIneq rosenbrockSuzukiOptX ∧
      HasSOSC rosenbrockSuzukiObj (0 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 0))
        rosenbrockSuzukiIneq rosenbrockSuzukiOptX 0 rosenbrockSuzukiOptMu ∧
      sppidField rosenbrockSuzukiObj (0 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 0))
        rosenbrockSuzukiIneq 1 1 1 1 1 (sppidPack rosenbrockSuzukiOptX 0 rosenbrockSuzukiOptMu) =
        0) ∧
    (∀ w : EuclideanSpace ℝ (Fin (2 + 2)),
      IsStronglyConvex 2 (stackelbergFollowerObj 2 (95 / 100) ![1, 2] ![3, 4]
        (stackelbergFst w)) ∧
      HasLICQ (stackelbergEqConstraint 2 (95 / 100) ![1, 2] ![3, 4])
        (stackelbergIneqConstraint 2) w) ∧
    IsMinOn (nmpcObj (Np := 20) PF_nmpc Q_nmpc (1 / 10))
      (feasibleSet (nmpcEqConstraint (Np := 20) (1 / 10) 1 1 (1 / 10) (981 / 100) 0)
        (nmpcIneqConstraint (Np := 20) 10 5 1)) 0 := by
  intro Q_nmpc PF_nmpc
  have hQ_pd : Q_nmpc.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hPF_pd : PF_nmpc.PosDef := hQ_pd.smul (by norm_num)
  refine ⟨⟨rosenbrockSuzukiObj_opt, rosenbrockSuzuki_isKKT, rosenbrockSuzuki_hasLICQ,
    rosenbrockSuzuki_hasSOSC, rosenbrockSuzuki_sppid_eq_zero one_pos zero_le_one one_pos one_pos⟩,
    fun w ↦ ⟨?_, stackelberg_hasLICQ (95 / 100) (fun k ↦ by fin_cases k <;> norm_num) ![3, 4] w⟩,
    (nmpc_zero_isGlobalMin_and_unique (Np := 20) (1 / 10) 1 1 (1 / 10) (981 / 100) hPF_pd hQ_pd
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.1⟩
  have hinf : (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty (![1, 2] : Fin 2 → ℝ) = 1 :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
      ((Finset.le_inf'_iff _ _).mpr fun k _ ↦ by fin_cases k <;> norm_num)
  have hsc := isStronglyConvex_stackelbergFollowerObj (T := 2) (95 / 100)
    (a := ![1, 2]) (fun k ↦ by fin_cases k <;> norm_num) ![3, 4] (stackelbergFst w)
  simpa only [hinf, mul_one] using hsc

end InvertedPendulumNMPC

end

end Papers.arxiv_2609_31086
