module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Don Li, "On the Condition Number Upper
   Bound of the L-BFGS Inverse Hessian Approximation Matrix with a Two-Sided Geometric Envelope
   Safeguarding Mechanism", arXiv:2607.05836, https://arxiv.org/abs/2607.05836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.Optimization.FirstOrder.LBFGS
public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Quasi-Newton Foundations, Two-Sided Geometric Envelope, and Algorithm 3

Formalization under standard Lean axioms of Sections 1 and 2 of Don Li, *On the Condition
Number Upper Bound of the L-BFGS Inverse Hessian Approximation Matrix with a Two-Sided Geometric
Envelope Safeguarding Mechanism* (`arXiv:2607.05836`), covering:

1. **Secant conditions and exact integral mean-value identity**: step vectors `stepVec` and
   gradient differences `gradDiff`, the `C^2` fundamental-theorem integral secant relation along
   line segments, primal BFGS secant equation and inverse duality, and inverse BFGS secant equation.
2. **Quasi-Newton quadratic model and line-search conditions**: strict convexity/stationarity
   characterization of the Newton/quasi-Newton direction `p = -B⁻¹ ∇f(x)`, strict descent for
   positive definite `B`, and directional-ray Armijo, weak Wolfe, and strong Wolfe equivalences.
3. **Oren–Spedicato scaling and condition numbers**: Oren–Spedicato factor `orenSpedicatoFactor`,
   normed-space operator condition number `opCondNumber` (`≥ 1` on nontrivial spaces), and the
   exact `L^2` spectral bridge `A.l2CondNumber = hA.spectralCond` (`κ₂(A) = λ_max(A) / λ_min(A)`).
4. **Two-sided `[ε, M]` geometric envelope and Algorithm 3**: `InTwoSidedEnvelope`, positivity and
   `[1/M, 1/ε]` Oren–Spedicato bounds, automatic curvature positivity under Wolfe line search
   (`c₂ < 1`), the state machine `TwoSidedLBFGSState` / `twoSidedLBFGSUpdateBuffer` /
   `twoSidedLBFGSInvMatrix` / `twoSidedLBFGSDir`, trajectory invariants `IsTwoSidedLBFGSTrajectory`,
   and concrete `Fin 2` non-vacuity and separation witnesses.

## Main declarations

* `stepVec`, `gradDiff`, `integral_fderiv_gradient_eq_sub`, `bfgsUpdate_secant_condition`,
  `bfgsInvUpdate_secant_condition`, `secant_inv_iff_secant`.
* `quasiNewtonQuadModel`, `fderiv_quasiNewtonQuadModel_eq_zero_iff`,
  `isStrictMin_quasiNewtonQuadModel_iff`, `inner_gradient_neg_inv_mulVec_lt_zero`.
* `orenSpedicatoFactor`, `opCondNumber`, `one_le_opCondNumber`, `l2CondNumber_eq_spectralCond`.
* `InTwoSidedEnvelope`, `InTwoSidedEnvelope.curv_pos`, `InTwoSidedEnvelope.eps_le_M`,
  `InTwoSidedEnvelope.norm_s_le`, `InTwoSidedEnvelope.orenSpedicato_mem_Icc`,
  `gradDiff_dot_stepVec_pos_of_weakWolfe`.
* `TwoSidedLBFGSState`, `twoSidedLBFGSInit`, `twoSidedLBFGSUpdateBuffer`,
  `twoSidedLBFGSInvMatrix`, `twoSidedLBFGSDir`, `IsValidTwoSidedState`, `IsExactTwoSidedState`,
  `IsTwoSidedLBFGSTrajectory`, `exists_finTwo_twoSidedLBFGSUpdateBuffer_accept_and_skip`,
  `exists_finTwo_isTwoSidedLBFGSTrajectory_witness`.

## Source correspondence

Anchored to `Li_26.tex`, Sections 1–2 (lines 46–405):

* **Eqs. (1)–(2) & Theorem 1** (lines 50–92): `stepVec`, `gradDiff`,
  `integral_fderiv_gradient_eq_sub`, `bfgsUpdate_secant_condition`.
* **Corollary 2** (lines 97–118): `bfgsInvUpdate_secant_condition`, `secant_inv_iff_secant`.
* **Eqs. (3)–(7), Theorem 3, & Algorithm 1** (lines 121–228): `quasiNewtonQuadModel`,
  `fderiv_quasiNewtonQuadModel_eq_zero_iff`, `isStrictMin_quasiNewtonQuadModel_iff`,
  `inner_gradient_neg_inv_mulVec_lt_zero`, `quasiNewtonDir_eq_inv`.
* **Eqs. (8)–(10)** (lines 231–252): `satisfiesArmijo_line_iff`,
  `satisfiesWeakWolfe_line_iff_euclidean`, `satisfiesStrongWolfe_line_iff_euclidean`.
* **Section 1.1–1.2, Algorithm 2, Eqs. (11)–(13)** (lines 254–307): `orenSpedicatoFactor`,
  `lbfgsTwoLoop_eq_forwardSweep_and_invMatrix`.
* **Definition 4 & Eq. (14)** (lines 310–329): `opCondNumber`, `one_le_opCondNumber`,
  `opCondNumber_toEuclideanCLE`, `l2CondNumber_eq_spectralCond`.
* **Section 1.3, Eqs. (15)–(17)** (lines 331–370): `InTwoSidedEnvelope`,
  `InTwoSidedEnvelope.curv_pos`, `InTwoSidedEnvelope.y_ne_zero`, `InTwoSidedEnvelope.eps_le_M`,
  `InTwoSidedEnvelope.norm_s_le`, `InTwoSidedEnvelope.orenSpedicato_mem_Icc`,
  `div_le_iff_inv_le_orenSpedicato`, `gradDiff_dot_stepVec_pos_of_weakWolfe`.
* **Section 2, Algorithm 3 & Remark** (lines 371–405): `TwoSidedLBFGSState`, `twoSidedLBFGSInit`,
  `twoSidedLBFGSUpdateBuffer`, `twoSidedLBFGSInvMatrix`, `twoSidedLBFGSDir`,
  `IsValidTwoSidedState`, `IsExactTwoSidedState`, `IsTwoSidedLBFGSTrajectory`.

## Formalization Notes

* In Eq. (10) (`Li_26.tex`, line 248), the left-hand side of the
  strong Wolfe curvature condition is printed as `|\nabla f(x_k + \alpha_k p_k)^T|`, omitting the
  factor `p_k`. The intended condition
  `|\nabla f(x_k + \alpha_k p_k)^T p_k| \le c_2 |\nabla f(x_k)^T p_k|` is stated explicitly in
  Theorem 9 (line 652) and formalized via `Optimization.SatisfiesStrongWolfe`.
-/

@[expose] public section

open Filter Matrix Set
open scoped Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2607_05836

section EuclideanBridges

private lemma inner_eq_dotProduct {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma norm_sq_eq_dotProduct {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct]

end EuclideanBridges

/-! ### 1. Secant Conditions and Exact Mean-Value Integral Identity -/

section SecantConditions

/-- Step displacement vector `s = xNext - x` on `EuclideanSpace ℝ (Fin n)`. -/
def stepVec {n : ℕ} (x xNext : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  xNext - x

/-- Definitional unfolding of `stepVec`. -/
theorem stepVec_def {n : ℕ} (x xNext : EuclideanSpace ℝ (Fin n)) :
    stepVec x xNext = xNext - x := rfl

@[simp, grind =]
theorem stepVec_apply {n : ℕ} (x xNext : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    stepVec x xNext i = xNext i - x i := rfl

@[simp, grind =]
theorem ofLp_stepVec {n : ℕ} (x xNext : EuclideanSpace ℝ (Fin n)) :
    (stepVec x xNext).ofLp = xNext.ofLp - x.ofLp := rfl

/-- Gradient difference vector `y = gradient f xNext - gradient f x` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def gradDiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient f xNext - gradient f x

/-- Definitional unfolding of `gradDiff`. -/
theorem gradDiff_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) :
    gradDiff f x xNext = gradient f xNext - gradient f x := rfl

@[simp, grind =]
theorem gradDiff_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradDiff f x xNext i = gradient f xNext i - gradient f x i := rfl

@[simp, grind =]
theorem ofLp_gradDiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) :
    (gradDiff f x xNext).ofLp = (gradient f xNext).ofLp - (gradient f x).ofLp := rfl

/-- Exact integral mean-value secant identity for a `C^2` scalar objective `f` on a real
Hilbert space: integrating the Fréchet derivative of `gradient f` along the segment from `x` to
`xNext` applied to `xNext - x` equals `gradient f xNext - gradient f x`. -/
theorem integral_fderiv_gradient_eq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (x xNext : E) :
    ∫ t in (0 : ℝ)..1, fderiv ℝ (gradient f) (x + t • (xNext - x)) (xNext - x) =
      gradient f xNext - gradient f x := by
  have hf_fderiv : ContDiff ℝ 1 (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv.mp
      (show ContDiff ℝ ((1 : ℕ∞) + 1 : WithTop ℕ∞) f from hf)).2.2
  let toDualSymm : StrongDual ℝ E →L[ℝ] E :=
    { toFun := (InnerProductSpace.toDual ℝ E).symm
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun c _ ↦ by simp
      cont := (InnerProductSpace.toDual ℝ E).symm.continuous }
  have hgrad_cd : ContDiff ℝ 1 (gradient f) :=
    hf_fderiv.continuousLinearMap_comp toDualSymm
  let γ : ℝ → E := fun t ↦ x + t • (xNext - x)
  have hγ_cd : ContDiff ℝ 1 γ :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg_cd : ContDiffOn ℝ 1 ((gradient f) ∘ γ) (Set.Icc (0 : ℝ) 1) :=
    (hgrad_cd.comp hγ_cd).contDiffOn
  have hftc := intervalIntegral.integral_deriv_of_contDiffOn_Icc hg_cd zero_le_one
  have hgrad_diff : Differentiable ℝ (gradient f) := hgrad_cd.differentiable one_ne_zero
  have hderiv : ∀ t : ℝ,
      deriv ((gradient f) ∘ γ) t =
        fderiv ℝ (gradient f) (x + t • (xNext - x)) (xNext - x) := by
    intro t
    have hγ_deriv : HasDerivAt γ (xNext - x) t := by
      dsimp only [γ]
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (xNext - x)).const_add x
    exact ((hgrad_diff (γ t)).hasFDerivAt.comp_hasDerivAt t hγ_deriv).deriv
  simp_rw [hderiv] at hftc
  simpa [γ] using hftc

/-- Integral mean-value secant identity on `EuclideanSpace ℝ (Fin n)` expressed in terms of
`stepVec` and `gradDiff`. -/
theorem integral_fderiv_gradient_stepVec_eq_gradDiff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (x xNext : EuclideanSpace ℝ (Fin n)) :
    ∫ t in (0 : ℝ)..1, fderiv ℝ (gradient f) (x + t • stepVec x xNext) (stepVec x xNext) =
      gradDiff f x xNext :=
  integral_fderiv_gradient_eq_sub hf x xNext

/-- General primal BFGS secant equation without positivity hypotheses. -/
theorem bfgsUpdate_secant_condition_of_ne_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {s y : Fin n → ℝ} (hs : s ⬝ᵥ (B *ᵥ s) ≠ 0) (hys : y ⬝ᵥ s ≠ 0) :
    Optimization.bfgsUpdate B s y *ᵥ s = y :=
  Optimization.bfgsUpdate_mulVec hs hys

/-- Primal BFGS secant condition, Sherman–Morrison inverse duality, and hereditary positive
definiteness for step `stepVec x xNext` and gradient difference `gradDiff f x xNext`. -/
theorem bfgsUpdate_secant_condition {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) (x xNext : EuclideanSpace ℝ (Fin n))
    (hs : (stepVec x xNext).ofLp ≠ 0)
    (hcurv : 0 < (gradDiff f x xNext).ofLp ⬝ᵥ (stepVec x xNext).ofLp) :
    Optimization.bfgsUpdate B (stepVec x xNext).ofLp (gradDiff f x xNext).ofLp *ᵥ
        (stepVec x xNext).ofLp = (gradDiff f x xNext).ofLp ∧
      (Optimization.bfgsUpdate B (stepVec x xNext).ofLp (gradDiff f x xNext).ofLp)⁻¹ =
        Optimization.bfgsInvUpdate B⁻¹ (stepVec x xNext).ofLp (gradDiff f x xNext).ofLp ∧
      (Optimization.bfgsUpdate B (stepVec x xNext).ofLp (gradDiff f x xNext).ofLp).PosDef := by
  have hsBs : (stepVec x xNext).ofLp ⬝ᵥ (B *ᵥ (stepVec x xNext).ofLp) ≠ 0 := by
    have hpos : 0 < (stepVec x xNext).ofLp ⬝ᵥ (B *ᵥ (stepVec x xNext).ofLp) := by
      simpa only [star_trivial] using hB.dotProduct_mulVec_pos hs
    exact hpos.ne'
  refine ⟨Optimization.bfgsUpdate_mulVec hsBs hcurv.ne',
    Optimization.inv_bfgsUpdate hB hs hcurv, Optimization.posDef_bfgsUpdate hB hs hcurv⟩

/-- Inverse BFGS secant equation: for any matrix `H` and vectors `s, y` with `y ⬝ᵥ s ≠ 0`,
`Optimization.bfgsInvUpdate H s y *ᵥ y = s`. -/
theorem bfgsInvUpdate_secant_condition {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    {s y : Fin n → ℝ} (hys : y ⬝ᵥ s ≠ 0) :
    Optimization.bfgsInvUpdate H s y *ᵥ y = s :=
  Optimization.bfgsInvUpdate_mulVec H hys

/-- Inverse BFGS secant equation specialized to `stepVec x xNext` and `gradDiff f x xNext`. -/
theorem bfgsInvUpdate_secant_condition_gradDiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (H : Matrix (Fin n) (Fin n) ℝ) (x xNext : EuclideanSpace ℝ (Fin n))
    (hys : (gradDiff f x xNext).ofLp ⬝ᵥ (stepVec x xNext).ofLp ≠ 0) :
    Optimization.bfgsInvUpdate H (stepVec x xNext).ofLp (gradDiff f x xNext).ofLp *ᵥ
        (gradDiff f x xNext).ofLp = (stepVec x xNext).ofLp :=
  Optimization.bfgsInvUpdate_mulVec H hys

/-- For any invertible matrix `B`, the primal secant relation `B *ᵥ s = y` is equivalent to the
inverse secant relation `B⁻¹ *ᵥ y = s`. -/
theorem secant_inv_iff_secant {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B)
    (s y : Fin n → ℝ) : B *ᵥ s = y ↔ B⁻¹ *ᵥ y = s := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  constructor
  · intro h
    rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hdet, Matrix.one_mulVec]
  · intro h
    rw [← h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hdet, Matrix.one_mulVec]

end SecantConditions

/-! ### 2. Quasi-Newton Quadratic Model, Search Direction, and Line-Search Conditions -/

section QuadraticModelAndWolfe

/-- Quasi-Newton local quadratic model at `x` with Hessian approximation `B`:
`q(p) = f(x) + ⟪gradient f x, p⟫ + (1 / 2) * (p ⬝ᵥ B *ᵥ p)`. -/
noncomputable def quasiNewtonQuadModel {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + ⟪gradient f x, p⟫_ℝ + (1 / 2 : ℝ) * (p.ofLp ⬝ᵥ (B *ᵥ p.ofLp))

/-- Definitional unfolding of `quasiNewtonQuadModel`. -/
theorem quasiNewtonQuadModel_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    quasiNewtonQuadModel f x B p =
      f x + ⟪gradient f x, p⟫_ℝ + (1 / 2 : ℝ) * (p.ofLp ⬝ᵥ (B *ᵥ p.ofLp)) := rfl

@[simp, grind =]
theorem quasiNewtonQuadModel_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ) :
    quasiNewtonQuadModel f x B 0 = f x := by
  simp [quasiNewtonQuadModel_def]

/-- Fréchet derivative of `quasiNewtonQuadModel f x B` for symmetric `B`. -/
theorem hasFDerivAt_quasiNewtonQuadModel {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (p : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (quasiNewtonQuadModel f x B)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (gradient f x + WithLp.toLp 2 (B *ᵥ p.ofLp))) p := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B
  have hquad_eq : (fun u : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (B *ᵥ u.ofLp))) =
      fun u ↦ (1 / 2 : ℝ) • ⟪u, T u⟫_ℝ := by
    ext1 u
    dsimp [T]
    rw [inner_eq_dotProduct, Matrix.ofLp_toEuclideanCLM]
  have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ f x)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) p := hasFDerivAt_const (f x) p
  have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ ⟪gradient f x, u⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x)) p :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x)).hasFDerivAt
  have h3_inner : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ ⟪u, T u⟫_ℝ)
      ((fderivInnerCLM ℝ (p, T p)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod T)) p :=
    (hasFDerivAt_id p).inner ℝ T.hasFDerivAt
  have h3 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (B *ᵥ u.ofLp)))
      ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (p, T p)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod T))) p := by
    rw [hquad_eq]
    exact h3_inner.const_smul (1 / 2 : ℝ)
  have hsum : HasFDerivAt (quasiNewtonQuadModel f x B)
      (0 + InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x) +
        (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (p, T p)).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod T))) p :=
    (h1.add h2).add h3
  refine hsum.congr_fderiv ?_
  ext h
  change 0 + ⟪gradient f x, h⟫_ℝ + (1 / 2 : ℝ) * (⟪p, T h⟫_ℝ + ⟪h, T p⟫_ℝ) =
    ⟪gradient f x + WithLp.toLp 2 (B *ᵥ p.ofLp), h⟫_ℝ
  dsimp [T]
  rw [inner_add_left, inner_eq_dotProduct, inner_eq_dotProduct, inner_eq_dotProduct,
    inner_eq_dotProduct, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
  have hsym : p.ofLp ⬝ᵥ (B *ᵥ h.ofLp) = h.ofLp ⬝ᵥ (B *ᵥ p.ofLp) := by
    rw [dotProduct_comm p.ofLp, ← hB.dotProduct_mulVec_comm, dotProduct_comm]
  rw [hsym, dotProduct_comm (B *ᵥ p.ofLp) h.ofLp]
  ring

/-- Exact Fréchet derivative formula for `quasiNewtonQuadModel f x B` when `B` is symmetric. -/
theorem fderiv_quasiNewtonQuadModel {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (p : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (quasiNewtonQuadModel f x B) p =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (gradient f x + WithLp.toLp 2 (B *ᵥ p.ofLp)) :=
  (hasFDerivAt_quasiNewtonQuadModel f x hB p).fderiv

/-- Gradient formula for `quasiNewtonQuadModel f x B` when `B` is symmetric. -/
theorem gradient_quasiNewtonQuadModel {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (p : EuclideanSpace ℝ (Fin n)) :
    gradient (quasiNewtonQuadModel f x B) p = gradient f x + WithLp.toLp 2 (B *ᵥ p.ofLp) := by
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    (hasFDerivAt_quasiNewtonQuadModel f x hB p).hasGradientAt.gradient

/-- First-order stationarity characterization for `quasiNewtonQuadModel`: for symmetric
nonsingular `B`, `fderiv ℝ (quasiNewtonQuadModel f x B) p = 0` iff `p = -B⁻¹ *ᵥ ∇f(x)`. -/
theorem fderiv_quasiNewtonQuadModel_eq_zero_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (hdet : B.det ≠ 0) (p : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (quasiNewtonQuadModel f x B) p = 0 ↔ p.ofLp = -(B⁻¹ *ᵥ (gradient f x).ofLp) := by
  rw [fderiv_quasiNewtonQuadModel f x hB p,
    map_eq_zero_iff _ (InnerProductSpace.toDual ℝ _).injective, add_eq_zero_iff_neg_eq]
  have hunit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hdet)
  constructor
  · intro hp
    have hof : B *ᵥ p.ofLp = -(gradient f x).ofLp := by
      have := congrArg WithLp.ofLp hp
      simpa using this.symm
    rw [← (secant_inv_iff_secant hunit p.ofLp (-(gradient f x).ofLp)).mp hof, Matrix.mulVec_neg]
  · intro hp
    apply WithLp.ofLp_injective 2
    have hBp : B *ᵥ p.ofLp = -(gradient f x).ofLp := by
      rw [hp, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
    simpa using hBp.symm

/-- Exact quadratic excess identity around the stationary point `pStar = -B⁻¹ ∇f(x)` for
symmetric nonsingular `B`. -/
theorem quasiNewtonQuadModel_eq_min_add_quad {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (hdet : B.det ≠ 0) (q : EuclideanSpace ℝ (Fin n)) :
    let pStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (-(B⁻¹ *ᵥ (gradient f x).ofLp))
    quasiNewtonQuadModel f x B q =
      quasiNewtonQuadModel f x B pStar +
        (1 / 2 : ℝ) * ((q - pStar).ofLp ⬝ᵥ (B *ᵥ (q - pStar).ofLp)) := by
  intro pStar
  have hBp : B *ᵥ pStar.ofLp = -(gradient f x).ofLp := by
    change B *ᵥ (-(B⁻¹ *ᵥ (gradient f x).ofLp)) = -(gradient f x).ofLp
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hsym : q.ofLp ⬝ᵥ (B *ᵥ pStar.ofLp) = pStar.ofLp ⬝ᵥ (B *ᵥ q.ofLp) := by
    rw [dotProduct_comm q.ofLp, ← hB.dotProduct_mulVec_comm, dotProduct_comm]
  have hgq : ⟪gradient f x, q⟫_ℝ = -(pStar.ofLp ⬝ᵥ (B *ᵥ q.ofLp)) := by
    rw [inner_eq_dotProduct, ← neg_neg (gradient f x).ofLp, ← hBp, neg_dotProduct, ← hsym,
      dotProduct_comm]
  have hgp : ⟪gradient f x, pStar⟫_ℝ = -(pStar.ofLp ⬝ᵥ (B *ᵥ pStar.ofLp)) := by
    rw [inner_eq_dotProduct, ← neg_neg (gradient f x).ofLp, ← hBp, neg_dotProduct, dotProduct_comm]
  have hdiff : (q - pStar).ofLp ⬝ᵥ (B *ᵥ (q - pStar).ofLp) =
      q.ofLp ⬝ᵥ (B *ᵥ q.ofLp) - 2 * (pStar.ofLp ⬝ᵥ (B *ᵥ q.ofLp)) +
        pStar.ofLp ⬝ᵥ (B *ᵥ pStar.ofLp) := by
    change (q.ofLp - pStar.ofLp) ⬝ᵥ (B *ᵥ (q.ofLp - pStar.ofLp)) = _
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym]
    ring
  rw [quasiNewtonQuadModel_def, quasiNewtonQuadModel_def, hgq, hgp, hdiff]
  ring

/-- Unique strict global minimization of `quasiNewtonQuadModel`: when `B.PosDef`, `p` is the
strict global minimizer of `quasiNewtonQuadModel f x B` iff
`p = WithLp.toLp 2 (-(B⁻¹ *ᵥ (gradient f x).ofLp))`. -/
theorem isStrictMin_quasiNewtonQuadModel_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (p : EuclideanSpace ℝ (Fin n)) :
    (∀ q : EuclideanSpace ℝ (Fin n), q ≠ p →
      quasiNewtonQuadModel f x B p < quasiNewtonQuadModel f x B q) ↔
      p = WithLp.toLp 2 (-(B⁻¹ *ᵥ (gradient f x).ofLp)) := by
  let pStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (-(B⁻¹ *ᵥ (gradient f x).ofLp))
  have hsym : B.IsSymm := hB.isHermitian.isSymm
  have hdet : B.det ≠ 0 := hB.det_pos.ne'
  constructor
  · intro hmin
    by_contra hne
    have h1 : quasiNewtonQuadModel f x B p < quasiNewtonQuadModel f x B pStar :=
      hmin pStar (Ne.symm hne)
    have h2 := quasiNewtonQuadModel_eq_min_add_quad f x hsym hdet p
    have hpos : 0 < (p - pStar).ofLp ⬝ᵥ (B *ᵥ (p - pStar).ofLp) := by
      have hne' : (p - pStar).ofLp ≠ 0 := fun h0 ↦
        hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
      simpa only [star_trivial] using hB.dotProduct_mulVec_pos hne'
    linarith
  · intro hp q hqp
    subst hp
    have h2 := quasiNewtonQuadModel_eq_min_add_quad f x hsym hdet q
    have hne' : (q - pStar).ofLp ≠ 0 := fun h0 ↦
      hqp (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
    have hpos : 0 < (q - pStar).ofLp ⬝ᵥ (B *ᵥ (q - pStar).ofLp) := by
      simpa only [star_trivial] using hB.dotProduct_mulVec_pos hne'
    linarith

/-- Non-strict global minimizer characterization of `quasiNewtonQuadModel` for `B.PosDef`. -/
theorem isMinOn_quasiNewtonQuadModel_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (p : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (quasiNewtonQuadModel f x B) Set.univ p ↔
      p = WithLp.toLp 2 (-(B⁻¹ *ᵥ (gradient f x).ofLp)) := by
  let pStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (-(B⁻¹ *ᵥ (gradient f x).ofLp))
  have hstrict := (isStrictMin_quasiNewtonQuadModel_iff (f := f) (x := x) hB pStar).mpr rfl
  constructor
  · intro hmin
    by_contra hne
    have hlt := hstrict p hne
    have hle : quasiNewtonQuadModel f x B p ≤ quasiNewtonQuadModel f x B pStar :=
      hmin (Set.mem_univ pStar)
    linarith
  · intro hp q _
    subst hp
    rcases eq_or_ne q pStar with rfl | hne
    · exact le_rfl
    · exact (hstrict q hne).le

/-- Strict descent property of the quasi-Newton search direction `-(B⁻¹ *ᵥ ∇f(x))` for positive
definite `B` and nonzero gradient `∇f(x) ≠ 0`. -/
theorem inner_gradient_neg_inv_mulVec_lt_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hg : gradient f x ≠ 0) :
    ⟪gradient f x, WithLp.toLp 2 (-(B⁻¹ *ᵥ (gradient f x).ofLp))⟫_ℝ < 0 := by
  rw [inner_eq_dotProduct]
  have hg' : (gradient f x).ofLp ≠ 0 := fun h0 ↦ hg (WithLp.ofLp_injective 2 h0)
  exact Optimization.dotProduct_neg_inv_mulVec_lt_zero hB hg'

/-- Equivalence of primal-inverse search direction `-(B⁻¹ *ᵥ g)` and inverse approximation
direction `-(H *ᵥ g)` when `H = B⁻¹`. -/
theorem quasiNewtonDir_eq_inv {n : ℕ} {B H : Matrix (Fin n) (Fin n) ℝ}
    (hHB : H = B⁻¹) (g : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (-(B⁻¹ *ᵥ g.ofLp)) = WithLp.toLp 2 (-(H *ᵥ g.ofLp)) := by
  rw [hHB]

/-- Directional-ray characterization of `Optimization.SatisfiesArmijo` along `t ↦ f (x + t • d)`
in `EuclideanSpace ℝ (Fin n)`. -/
theorem satisfiesArmijo_line_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} {c₁ α : ℝ} (hfx : DifferentiableAt ℝ f x) :
    Optimization.SatisfiesArmijo (fun t : ℝ ↦ f (x + t • d)) c₁ α ↔
      0 < α ∧ f (x + α • d) ≤ f x + c₁ * α * ⟪gradient f x, d⟫_ℝ := by
  have hd0 : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪gradient f x, d⟫_ℝ 0 := by
    simpa only [zero_smul, add_zero] using
      Optimization.hasDerivAt_line_eq_inner_gradient (x := x) (d := d) (t := 0) (by simpa using hfx)
  simpa only [zero_smul, add_zero] using Optimization.satisfiesArmijo_iff_of_hasDerivAt hd0

/-- Directional-ray characterization of `Optimization.SatisfiesWeakWolfe` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem satisfiesWeakWolfe_line_iff_euclidean {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} {c₁ c₂ α : ℝ}
    (hfx : DifferentiableAt ℝ f x) (hfα : DifferentiableAt ℝ f (x + α • d)) :
    Optimization.SatisfiesWeakWolfe (fun t : ℝ ↦ f (x + t • d)) c₁ c₂ α ↔
      0 < α ∧ f (x + α • d) ≤ f x + c₁ * α * ⟪gradient f x, d⟫_ℝ ∧
        c₂ * ⟪gradient f x, d⟫_ℝ ≤ ⟪gradient f (x + α • d), d⟫_ℝ :=
  Optimization.satisfiesWeakWolfe_line_iff hfx hfα

/-- Directional-ray characterization of `Optimization.SatisfiesStrongWolfe` on
`EuclideanSpace ℝ (Fin n)` for descent directions `⟪gradient f x, d⟫_ℝ ≤ 0`. -/
theorem satisfiesStrongWolfe_line_iff_euclidean {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} {c₁ c₂ α : ℝ}
    (hfx : DifferentiableAt ℝ f x) (hfα : DifferentiableAt ℝ f (x + α • d))
    (hdesc : ⟪gradient f x, d⟫_ℝ ≤ 0) :
    Optimization.SatisfiesStrongWolfe (fun t : ℝ ↦ f (x + t • d)) c₁ c₂ α ↔
      0 < α ∧ f (x + α • d) ≤ f x + c₁ * α * ⟪gradient f x, d⟫_ℝ ∧
        |⟪gradient f (x + α • d), d⟫_ℝ| ≤ -c₂ * ⟪gradient f x, d⟫_ℝ :=
  Optimization.satisfiesStrongWolfe_line_iff hfx hfα hdesc

end QuadraticModelAndWolfe

/-! ### 3. Oren–Spedicato Scaling and Operator / Spectral Condition Numbers -/

section OrenSpedicatoAndCond

/-- Oren–Spedicato scaling factor `(s ⬝ᵥ y) / (y ⬝ᵥ y)` for curvature pair `(s, y)`. -/
noncomputable def orenSpedicatoFactor {n : ℕ} (s y : Fin n → ℝ) : ℝ :=
  (s ⬝ᵥ y) / (y ⬝ᵥ y)

/-- Definitional unfolding of `orenSpedicatoFactor`. -/
theorem orenSpedicatoFactor_def {n : ℕ} (s y : Fin n → ℝ) :
    orenSpedicatoFactor s y = (s ⬝ᵥ y) / (y ⬝ᵥ y) := rfl

@[simp, grind =]
theorem orenSpedicatoFactor_zero_right {n : ℕ} (s : Fin n → ℝ) :
    orenSpedicatoFactor s 0 = 0 := by
  simp [orenSpedicatoFactor_def]

@[simp, grind =]
theorem orenSpedicatoFactor_zero_left {n : ℕ} (y : Fin n → ℝ) :
    orenSpedicatoFactor 0 y = 0 := by
  simp [orenSpedicatoFactor_def]

/-- `orenSpedicatoFactor s y` agrees with `Optimization.lbfgsScaleGamma ((s, y) :: tail)`. -/
theorem orenSpedicatoFactor_eq_lbfgsScaleGamma {n : ℕ} (s y : Fin n → ℝ)
    (tail : List ((Fin n → ℝ) × (Fin n → ℝ))) :
    orenSpedicatoFactor s y = Optimization.lbfgsScaleGamma ((s, y) :: tail) := rfl

/-- Exact agreement between the L-BFGS two-loop recursion, the explicit forward sweep, and the
dense iterated inverse BFGS matrix action. -/
theorem lbfgsTwoLoop_eq_forwardSweep_and_invMatrix {n : ℕ}
    (H₀ : Matrix (Fin n) (Fin n) ℝ) (pairs : List ((Fin n → ℝ) × (Fin n → ℝ)))
    (q : Fin n → ℝ) :
    Optimization.lbfgsTwoLoop H₀ pairs q = Optimization.lbfgsForwardSweep H₀ pairs q ∧
      Optimization.lbfgsTwoLoop H₀ pairs q = Optimization.lbfgsInvMatrix H₀ pairs *ᵥ q :=
  ⟨Optimization.lbfgsTwoLoop_eq_lbfgsForwardSweep H₀ pairs q,
    Optimization.lbfgsTwoLoop_eq_lbfgsInvMatrix_mulVec H₀ pairs q⟩

/-- Operator condition number `‖(A : X →L[ℝ] Y)‖ * ‖(A.symm : Y →L[ℝ] X)‖` of a continuous linear
equivalence `A : X ≃L[ℝ] Y` between real normed spaces. -/
noncomputable def opCondNumber {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X ≃L[ℝ] Y) : ℝ :=
  ‖(A : X →L[ℝ] Y)‖ * ‖(A.symm : Y →L[ℝ] X)‖

/-- Definitional unfolding of `opCondNumber`. -/
theorem opCondNumber_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X ≃L[ℝ] Y) :
    opCondNumber A = ‖(A : X →L[ℝ] Y)‖ * ‖(A.symm : Y →L[ℝ] X)‖ := rfl

/-- Nonnegativity of `opCondNumber`. -/
theorem opCondNumber_nonneg {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X ≃L[ℝ] Y) : 0 ≤ opCondNumber A :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Inversion symmetry `opCondNumber A.symm = opCondNumber A`. -/
@[simp, grind =]
theorem opCondNumber_symm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X ≃L[ℝ] Y) :
    opCondNumber A.symm = opCondNumber A := by
  rw [opCondNumber_def, opCondNumber_def, ContinuousLinearEquiv.symm_symm, mul_comm]

/-- Identity equivalence on a nontrivial normed space has condition number `1`. -/
@[simp, grind =]
theorem opCondNumber_refl {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] :
    opCondNumber (ContinuousLinearEquiv.refl ℝ X) = 1 := by
  rw [opCondNumber_def, ContinuousLinearEquiv.refl_symm]
  change ‖ContinuousLinearMap.id ℝ X‖ * ‖ContinuousLinearMap.id ℝ X‖ = 1
  rw [ContinuousLinearMap.norm_id, mul_one]

/-- Every continuous linear equivalence on a nontrivial normed space has `1 ≤ opCondNumber A`. -/
theorem one_le_opCondNumber {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial X] (A : X ≃L[ℝ] Y) :
    1 ≤ opCondNumber A := by
  have hid : (A.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y) = ContinuousLinearMap.id ℝ X := by
    ext x
    simp
  calc
    (1 : ℝ) = ‖ContinuousLinearMap.id ℝ X‖ := ContinuousLinearMap.norm_id.symm
    _ = ‖(A.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)‖ := by rw [hid]
    _ ≤ ‖(A.symm : Y →L[ℝ] X)‖ * ‖(A : X →L[ℝ] Y)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = opCondNumber A := by rw [opCondNumber_def, mul_comm]

/-- For an invertible matrix `A`, `opCondNumber (Matrix.toEuclideanCLE A hA)` equals
`A.l2CondNumber`. -/
theorem opCondNumber_toEuclideanCLE {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    opCondNumber (Matrix.toEuclideanCLE A hA) = A.l2CondNumber := by
  open scoped Matrix.Norms.L2Operator in
  have hsymm : ((Matrix.toEuclideanCLE A hA).symm :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A⁻¹ := by
    ext y i
    simp
  rw [opCondNumber_def, Matrix.coe_toEuclideanCLE, hsymm, Matrix.l2_opNorm_toEuclideanCLM,
    Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2CondNumber_def]

/-- Exact spectral bridge for real symmetric positive definite matrices on nonempty `Fin n`:
`A.l2CondNumber = hA.spectralCond` (`‖A‖₂ * ‖A⁻¹‖₂ = λ_max(A) / λ_min(A)`). -/
theorem l2CondNumber_eq_spectralCond {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) : A.l2CondNumber = hA.spectralCond := by
  open scoped Matrix.Norms.L2Operator in
  have hmaxA : ‖A‖ = hA.isHermitian.isSymm.maxEigenvalue := by
    rw [Matrix.l2_opNorm_def]
    exact hA.posSemidef.maxEigenvalue_eq_l2_opNorm.symm
  have hmaxInv : ‖A⁻¹‖ = hA.inv.isHermitian.isSymm.maxEigenvalue := by
    rw [Matrix.l2_opNorm_def]
    exact hA.inv.posSemidef.maxEigenvalue_eq_l2_opNorm.symm
  rw [Matrix.l2CondNumber_def, hmaxA, hmaxInv, hA.maxEigenvalue_inv, Matrix.PosDef.spectralCond_def,
    div_eq_mul_inv]

/-- Absolute-value spectral ratio form of `l2CondNumber` for positive definite matrices. -/
theorem l2CondNumber_eq_abs_eigenvalues_div {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    A.l2CondNumber =
      |hA.isHermitian.isSymm.maxEigenvalue| / |hA.isHermitian.isSymm.minEigenvalue| := by
  rw [l2CondNumber_eq_spectralCond hA, Matrix.PosDef.spectralCond_def,
    abs_of_pos hA.maxEigenvalue_pos, abs_of_pos hA.isSymm_minEigenvalue_pos]

/-- `opCondNumber` of `Matrix.toEuclideanCLE A` equals `hA.spectralCond` for positive definite
`A`. -/
theorem opCondNumber_toEuclideanCLE_eq_spectralCond {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    opCondNumber (Matrix.toEuclideanCLE A hA.det_pos.ne') = hA.spectralCond := by
  rw [opCondNumber_toEuclideanCLE, l2CondNumber_eq_spectralCond hA]

end OrenSpedicatoAndCond

/-! ### 4. Two-Sided `[ε, M]` Geometric Envelope -/

section TwoSidedEnvelope

/-- Two-sided `[ε, M]` geometric envelope condition on a curvature pair `(s, y)`:
`s ≠ 0`, `ε ≤ (y ⬝ᵥ s) / (s ⬝ᵥ s)`, and `(y ⬝ᵥ y) / (y ⬝ᵥ s) ≤ M`. -/
def InTwoSidedEnvelope {n : ℕ} (ε M : ℝ) (s y : Fin n → ℝ) : Prop :=
  s ≠ 0 ∧ ε ≤ (y ⬝ᵥ s) / (s ⬝ᵥ s) ∧ (y ⬝ᵥ y) / (y ⬝ᵥ s) ≤ M

/-- Definitional unfolding of `InTwoSidedEnvelope`. -/
theorem inTwoSidedEnvelope_def {n : ℕ} (ε M : ℝ) (s y : Fin n → ℝ) :
    InTwoSidedEnvelope ε M s y =
      (s ≠ 0 ∧ ε ≤ (y ⬝ᵥ s) / (s ⬝ᵥ s) ∧ (y ⬝ᵥ y) / (y ⬝ᵥ s) ≤ M) := rfl

@[simp, grind =]
theorem inTwoSidedEnvelope_iff {n : ℕ} (ε M : ℝ) (s y : Fin n → ℝ) :
    InTwoSidedEnvelope ε M s y ↔
      s ≠ 0 ∧ ε ≤ (y ⬝ᵥ s) / (s ⬝ᵥ s) ∧ (y ⬝ᵥ y) / (y ⬝ᵥ s) ≤ M := Iff.rfl

private lemma dotProduct_self_pos_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  simpa only [star_trivial] using dotProduct_self_star_pos_iff.mpr hv

private lemma sq_dotProduct_le_mul_dotProduct {n : ℕ} (u v : Fin n → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa only [Matrix.one_mulVec] using
    Optimization.sq_dotProduct_mulVec_le_of_posDef (Matrix.PosDef.one (n := Fin n) (R := ℝ)) u v

theorem InTwoSidedEnvelope.s_ne_zero {n : ℕ} {ε M : ℝ} {s y : Fin n → ℝ}
    (h : InTwoSidedEnvelope ε M s y) : s ≠ 0 := h.1

theorem InTwoSidedEnvelope.ss_pos {n : ℕ} {ε M : ℝ} {s y : Fin n → ℝ}
    (h : InTwoSidedEnvelope ε M s y) : 0 < s ⬝ᵥ s :=
  dotProduct_self_pos_of_ne_zero h.1

/-- Strict curvature positivity `0 < y ⬝ᵥ s` from `InTwoSidedEnvelope ε M s y` when `0 < ε`. -/
theorem InTwoSidedEnvelope.curv_pos {n : ℕ} {ε M : ℝ} {s y : Fin n → ℝ}
    (hε : 0 < ε) (h : InTwoSidedEnvelope ε M s y) : 0 < y ⬝ᵥ s := by
  have hss : 0 < s ⬝ᵥ s := h.ss_pos
  have hmul : ε * (s ⬝ᵥ s) ≤ y ⬝ᵥ s := (le_div_iff₀ hss).mp h.2.1
  exact lt_of_lt_of_le (mul_pos hε hss) hmul

/-- Nonvanishing of `y` from `InTwoSidedEnvelope ε M s y` when `0 < ε`. -/
theorem InTwoSidedEnvelope.y_ne_zero {n : ℕ} {ε M : ℝ} {s y : Fin n → ℝ}
    (hε : 0 < ε) (h : InTwoSidedEnvelope ε M s y) : y ≠ 0 := by
  intro hy
  have hpos := h.curv_pos hε
  simp [hy] at hpos

theorem InTwoSidedEnvelope.yy_pos {n : ℕ} {ε M : ℝ} {s y : Fin n → ℝ}
    (hε : 0 < ε) (h : InTwoSidedEnvelope ε M s y) : 0 < y ⬝ᵥ y :=
  dotProduct_self_pos_of_ne_zero (h.y_ne_zero hε)

/-- Feasibility constraint `ε ≤ M` forced by Cauchy–Schwarz whenever `InTwoSidedEnvelope ε M s y`
is inhabited and `0 < ε`. -/
theorem InTwoSidedEnvelope.eps_le_M {n : ℕ} {ε M : ℝ} {s y : Fin n → ℝ}
    (hε : 0 < ε) (h : InTwoSidedEnvelope ε M s y) : ε ≤ M := by
  have hss : 0 < s ⬝ᵥ s := h.ss_pos
  have hys : 0 < y ⬝ᵥ s := h.curv_pos hε
  have hcs : (y ⬝ᵥ s) ^ 2 ≤ (y ⬝ᵥ y) * (s ⬝ᵥ s) := sq_dotProduct_le_mul_dotProduct y s
  have hmid : (y ⬝ᵥ s) / (s ⬝ᵥ s) ≤ (y ⬝ᵥ y) / (y ⬝ᵥ s) := by
    rw [div_le_div_iff₀ hss hys]
    linarith [sq (y ⬝ᵥ s)]
  exact h.2.1.trans (hmid.trans h.2.2)

/-- Positivity `0 < M` whenever `InTwoSidedEnvelope ε M s y` holds with `0 < ε`. -/
theorem InTwoSidedEnvelope.M_pos {n : ℕ} {ε M : ℝ} {s y : Fin n → ℝ}
    (hε : 0 < ε) (h : InTwoSidedEnvelope ε M s y) : 0 < M :=
  lt_of_lt_of_le hε (h.eps_le_M hε)

/-- Euclidean step-norm bound `‖WithLp.toLp 2 s‖ ≤ ‖WithLp.toLp 2 y‖ / ε` from the lower envelope
bound when `0 < ε`. -/
theorem InTwoSidedEnvelope.norm_toLp_s_le {n : ℕ} {ε M : ℝ} {s y : Fin n → ℝ}
    (hε : 0 < ε) (h : InTwoSidedEnvelope ε M s y) :
    ‖WithLp.toLp 2 s‖ ≤ ‖WithLp.toLp 2 y‖ / ε := by
  have hss : 0 < s ⬝ᵥ s := h.ss_pos
  have hs_norm_pos : 0 < ‖WithLp.toLp 2 s‖ :=
    norm_pos_iff.mpr fun hs0 ↦ h.1 (congrArg WithLp.ofLp hs0)
  have hmul1 : ε * ‖WithLp.toLp 2 s‖ ^ 2 ≤ ⟪WithLp.toLp 2 y, WithLp.toLp 2 s⟫_ℝ := by
    rw [norm_sq_eq_dotProduct, inner_eq_dotProduct]
    exact (le_div_iff₀ hss).mp h.2.1
  have hcs : ⟪WithLp.toLp 2 y, WithLp.toLp 2 s⟫_ℝ ≤ ‖WithLp.toLp 2 y‖ * ‖WithLp.toLp 2 s‖ :=
    real_inner_le_norm _ _
  have hmul2 : (ε * ‖WithLp.toLp 2 s‖) * ‖WithLp.toLp 2 s‖ ≤
      ‖WithLp.toLp 2 y‖ * ‖WithLp.toLp 2 s‖ := by
    linarith [show (ε * ‖WithLp.toLp 2 s‖) * ‖WithLp.toLp 2 s‖ = ε * ‖WithLp.toLp 2 s‖ ^ 2 by ring]
  have hle : ε * ‖WithLp.toLp 2 s‖ ≤ ‖WithLp.toLp 2 y‖ :=
    le_of_mul_le_mul_right hmul2 hs_norm_pos
  exact (le_div_iff₀' hε).mpr hle

/-- Euclidean step-norm bound `‖s‖ ≤ ‖y‖ / ε` for `s, y : EuclideanSpace ℝ (Fin n)`. -/
theorem InTwoSidedEnvelope.norm_s_le {n : ℕ} {ε M : ℝ} {s y : EuclideanSpace ℝ (Fin n)}
    (hε : 0 < ε) (h : InTwoSidedEnvelope ε M s.ofLp y.ofLp) : ‖s‖ ≤ ‖y‖ / ε :=
  h.norm_toLp_s_le hε

/-- Oren–Spedicato scaling factor lies in `[1 / M, 1 / ε]` whenever `(s, y)` lies in the `[ε, M]`
geometric envelope and `0 < ε`. -/
theorem InTwoSidedEnvelope.orenSpedicato_mem_Icc {n : ℕ} {ε M : ℝ} {s y : Fin n → ℝ}
    (hε : 0 < ε) (h : InTwoSidedEnvelope ε M s y) :
    orenSpedicatoFactor s y ∈ Set.Icc (1 / M) (1 / ε) := by
  have hss : 0 < s ⬝ᵥ s := h.ss_pos
  have hys : 0 < y ⬝ᵥ s := h.curv_pos hε
  have hyy : 0 < y ⬝ᵥ y := h.yy_pos hε
  have hM : 0 < M := h.M_pos hε
  rw [Set.mem_Icc, orenSpedicatoFactor_def, dotProduct_comm s y]
  constructor
  · have hupper : y ⬝ᵥ y ≤ M * (y ⬝ᵥ s) := (div_le_iff₀ hys).mp h.2.2
    rw [div_le_div_iff₀ hM hyy]
    linarith
  · have hcs : (y ⬝ᵥ s) ^ 2 ≤ (s ⬝ᵥ s) * (y ⬝ᵥ y) := by
      simpa only [mul_comm] using sq_dotProduct_le_mul_dotProduct y s
    have hlow : ε * (s ⬝ᵥ s) ≤ y ⬝ᵥ s := (le_div_iff₀ hss).mp h.2.1
    have hmul : ε * (y ⬝ᵥ s) ^ 2 ≤ (y ⬝ᵥ s) * (y ⬝ᵥ y) := by
      calc
        ε * (y ⬝ᵥ s) ^ 2 ≤ ε * ((s ⬝ᵥ s) * (y ⬝ᵥ y)) := mul_le_mul_of_nonneg_left hcs hε.le
        _ = (ε * (s ⬝ᵥ s)) * (y ⬝ᵥ y) := by ring
        _ ≤ (y ⬝ᵥ s) * (y ⬝ᵥ y) := mul_le_mul_of_nonneg_right hlow hyy.le
    have hcancel : ε * (y ⬝ᵥ s) ≤ y ⬝ᵥ y := by
      have h' : (ε * (y ⬝ᵥ s)) * (y ⬝ᵥ s) ≤ (y ⬝ᵥ y) * (y ⬝ᵥ s) := by linarith [sq (y ⬝ᵥ s)]
      exact le_of_mul_le_mul_right h' hys
    rw [div_le_div_iff₀ hyy hε]
    linarith

/-- Equivalence between the upper envelope condition `(y ⬝ᵥ y) / (y ⬝ᵥ s) ≤ M` and the
Oren–Spedicato lower floor `1 / M ≤ orenSpedicatoFactor s y` when `0 < y ⬝ᵥ s` and `0 < M`. -/
theorem div_le_iff_inv_le_orenSpedicato {n : ℕ} {M : ℝ} {s y : Fin n → ℝ}
    (hM : 0 < M) (hys : 0 < y ⬝ᵥ s) :
    (y ⬝ᵥ y) / (y ⬝ᵥ s) ≤ M ↔ 1 / M ≤ orenSpedicatoFactor s y := by
  have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hys
  have hyy : 0 < y ⬝ᵥ y := dotProduct_self_pos_of_ne_zero hy_ne
  rw [orenSpedicatoFactor_def, dotProduct_comm s y, div_le_iff₀ hys, le_div_iff₀ hyy]
  constructor
  · intro h
    calc
      1 / M * (y ⬝ᵥ y) ≤ 1 / M * (M * (y ⬝ᵥ s)) :=
        mul_le_mul_of_nonneg_left h (one_div_nonneg.mpr hM.le)
      _ = y ⬝ᵥ s := by field_simp [hM.ne']
  · intro h
    calc
      y ⬝ᵥ y = M * (1 / M * (y ⬝ᵥ y)) := by field_simp [hM.ne']
      _ ≤ M * (y ⬝ᵥ s) := mul_le_mul_of_nonneg_left h hM.le

/-- Any weak Wolfe step with `c₂ < 1` along a strict descent direction `⟪gradient f x, p⟫_ℝ < 0`
automatically produces strict secant curvature `0 < y ⬝ᵥ s` and nonzero displacement `s ≠ 0`,
even for non-convex objectives. -/
theorem gradDiff_dot_stepVec_pos_of_weakWolfe {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} {c₁ c₂ α : ℝ}
    (hfx : DifferentiableAt ℝ f x) (hfα : DifferentiableAt ℝ f (x + α • p))
    (hw : Optimization.SatisfiesWeakWolfe (fun t : ℝ ↦ f (x + t • p)) c₁ c₂ α)
    (hc₂ : c₂ < 1) (hdesc : ⟪gradient f x, p⟫_ℝ < 0) :
    0 < (gradDiff f x (x + α • p)).ofLp ⬝ᵥ (stepVec x (x + α • p)).ofLp ∧
      (stepVec x (x + α • p)).ofLp ≠ 0 := by
  rw [satisfiesWeakWolfe_line_iff_euclidean hfx hfα] at hw
  rcases hw with ⟨hα, _, hcurv⟩
  have hinner : 0 < ⟪gradDiff f x (x + α • p), stepVec x (x + α • p)⟫_ℝ := by
    rw [gradDiff_def, stepVec_def, add_sub_cancel_left, inner_smul_right, inner_sub_left]
    have hdiff : (c₂ - 1) * ⟪gradient f x, p⟫_ℝ ≤
        ⟪gradient f (x + α • p), p⟫_ℝ - ⟪gradient f x, p⟫_ℝ := by linarith
    have hpos_rhs : 0 < (c₂ - 1) * ⟪gradient f x, p⟫_ℝ :=
      mul_pos_of_neg_of_neg (sub_neg.mpr hc₂) hdesc
    exact mul_pos hα (lt_of_lt_of_le hpos_rhs hdiff)
  rw [inner_eq_dotProduct] at hinner
  refine ⟨hinner, fun hs0 ↦ ?_⟩
  rw [hs0, dotProduct_zero] at hinner
  exact lt_irrefl 0 hinner

/-- Any strong Wolfe step with `c₂ < 1` along a strict descent direction `⟪gradient f x, p⟫_ℝ < 0`
automatically produces strict secant curvature `0 < y ⬝ᵥ s` and nonzero displacement `s ≠ 0`. -/
theorem gradDiff_dot_stepVec_pos_of_strongWolfe {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} {c₁ c₂ α : ℝ}
    (hfx : DifferentiableAt ℝ f x) (hfα : DifferentiableAt ℝ f (x + α • p))
    (hsw : Optimization.SatisfiesStrongWolfe (fun t : ℝ ↦ f (x + t • p)) c₁ c₂ α)
    (hc₂ : c₂ < 1) (hdesc : ⟪gradient f x, p⟫_ℝ < 0) :
    0 < (gradDiff f x (x + α • p)).ofLp ⬝ᵥ (stepVec x (x + α • p)).ofLp ∧
      (stepVec x (x + α • p)).ofLp ≠ 0 := by
  have hd0 : deriv (fun t : ℝ ↦ f (x + t • p)) 0 = ⟪gradient f x, p⟫_ℝ := by
    simpa only [zero_smul, add_zero] using
      (Optimization.hasDerivAt_line_eq_inner_gradient (x := x) (d := p) (t := 0)
        (by simpa using hfx)).deriv
  exact gradDiff_dot_stepVec_pos_of_weakWolfe hfx hfα
    (hsw.satisfiesWeakWolfe (by rw [hd0]; exact hdesc.le)) hc₂ hdesc

end TwoSidedEnvelope

/-! ### 5. Two-Sided L-BFGS State Machine and Trajectory Invariants -/

section Algorithm3

/-- State of the Two-Sided L-BFGS algorithm: bounded-depth history buffer `pairs` (newest pair at
the head) and current Oren–Spedicato scaling factor `gamma`. -/
@[ext]
structure TwoSidedLBFGSState (n : ℕ) where
  /-- Bounded-depth FIFO curvature buffer storing `(s_j, y_j)` pairs (newest pair at the head). -/
  pairs : List ((Fin n → ℝ) × (Fin n → ℝ))
  /-- Current Oren–Spedicato initial inverse-Hessian scaling factor `γ > 0`. -/
  gamma : ℝ

/-- Initial Two-Sided L-BFGS state with empty history buffer and `γ₀ = 1`. -/
def twoSidedLBFGSInit (n : ℕ) : TwoSidedLBFGSState n := ⟨[], 1⟩

/-- Definitional unfolding of `twoSidedLBFGSInit`. -/
theorem twoSidedLBFGSInit_def (n : ℕ) : twoSidedLBFGSInit n = ⟨[], 1⟩ := rfl

@[simp, grind =]
theorem twoSidedLBFGSInit_pairs (n : ℕ) : (twoSidedLBFGSInit n).pairs = [] := rfl

@[simp, grind =]
theorem twoSidedLBFGSInit_gamma (n : ℕ) : (twoSidedLBFGSInit n).gamma = 1 := rfl

/-- Conditional buffer and scaling update of Two-Sided L-BFGS: accepts `(s, y)` into the
FIFO queue of capacity `m` and sets `gamma` to `orenSpedicatoFactor s y` when
`InTwoSidedEnvelope ε M s y` holds, and carries `st` forward unchanged otherwise. -/
noncomputable def twoSidedLBFGSUpdateBuffer {n : ℕ} (m : ℕ) (ε M : ℝ)
    (st : TwoSidedLBFGSState n) (s y : Fin n → ℝ) : TwoSidedLBFGSState n := by
  classical
  exact if InTwoSidedEnvelope ε M s y then
    ⟨Optimization.lbfgsPushPair m s y st.pairs, orenSpedicatoFactor s y⟩
  else st

/-- Definitional unfolding of `twoSidedLBFGSUpdateBuffer`. -/
theorem twoSidedLBFGSUpdateBuffer_def {n : ℕ} (m : ℕ) (ε M : ℝ)
    (st : TwoSidedLBFGSState n) (s y : Fin n → ℝ) :
    twoSidedLBFGSUpdateBuffer m ε M st s y =
      by classical exact if InTwoSidedEnvelope ε M s y then
        ⟨Optimization.lbfgsPushPair m s y st.pairs, orenSpedicatoFactor s y⟩
      else st := rfl

/-- Accepted branch of `twoSidedLBFGSUpdateBuffer`. -/
theorem twoSidedLBFGSUpdateBuffer_of_inEnvelope {n : ℕ} (m : ℕ) {ε M : ℝ}
    (st : TwoSidedLBFGSState n) {s y : Fin n → ℝ} (h : InTwoSidedEnvelope ε M s y) :
    twoSidedLBFGSUpdateBuffer m ε M st s y =
      ⟨Optimization.lbfgsPushPair m s y st.pairs, orenSpedicatoFactor s y⟩ := by
  classical
  rw [twoSidedLBFGSUpdateBuffer_def]
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

/-- Skipped branch of `twoSidedLBFGSUpdateBuffer`. -/
theorem twoSidedLBFGSUpdateBuffer_of_not_inEnvelope {n : ℕ} (m : ℕ) {ε M : ℝ}
    (st : TwoSidedLBFGSState n) {s y : Fin n → ℝ} (h : ¬ InTwoSidedEnvelope ε M s y) :
    twoSidedLBFGSUpdateBuffer m ε M st s y = st := by
  classical
  rw [twoSidedLBFGSUpdateBuffer_def]
  exact ite_eq_right_of_eq_false _ _ (eq_false h)

/-- Implicit inverse Hessian approximation matrix `H = lbfgsInvMatrix (st.gamma • 1) st.pairs`
determined by a `TwoSidedLBFGSState n`. -/
noncomputable def twoSidedLBFGSInvMatrix {n : ℕ} (st : TwoSidedLBFGSState n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Optimization.lbfgsInvMatrix (st.gamma • 1) st.pairs

/-- Definitional unfolding of `twoSidedLBFGSInvMatrix`. -/
theorem twoSidedLBFGSInvMatrix_def {n : ℕ} (st : TwoSidedLBFGSState n) :
    twoSidedLBFGSInvMatrix st = Optimization.lbfgsInvMatrix (st.gamma • 1) st.pairs := rfl

@[simp, grind =]
theorem twoSidedLBFGSInvMatrix_init (n : ℕ) :
    twoSidedLBFGSInvMatrix (twoSidedLBFGSInit n) = 1 := by
  simp [twoSidedLBFGSInvMatrix_def]

/-- Matrix-free Two-Sided L-BFGS search direction `p = -lbfgsTwoLoop (st.gamma • 1) st.pairs g`
in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def twoSidedLBFGSDir {n : ℕ} (st : TwoSidedLBFGSState n)
    (g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (-(Optimization.lbfgsTwoLoop (st.gamma • 1) st.pairs g.ofLp))

/-- Definitional unfolding of `twoSidedLBFGSDir`. -/
theorem twoSidedLBFGSDir_def {n : ℕ} (st : TwoSidedLBFGSState n)
    (g : EuclideanSpace ℝ (Fin n)) :
    twoSidedLBFGSDir st g =
      WithLp.toLp 2 (-(Optimization.lbfgsTwoLoop (st.gamma • 1) st.pairs g.ofLp)) := rfl

@[simp, grind =]
theorem ofLp_twoSidedLBFGSDir {n : ℕ} (st : TwoSidedLBFGSState n)
    (g : EuclideanSpace ℝ (Fin n)) :
    (twoSidedLBFGSDir st g).ofLp =
      -(Optimization.lbfgsTwoLoop (st.gamma • 1) st.pairs g.ofLp) := rfl

@[simp, grind =]
theorem twoSidedLBFGSDir_apply {n : ℕ} (st : TwoSidedLBFGSState n)
    (g : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    twoSidedLBFGSDir st g i =
      -(Optimization.lbfgsTwoLoop (st.gamma • 1) st.pairs g.ofLp i) := rfl

/-- Exact two-loop matrix equivalence: `twoSidedLBFGSDir st g` equals
`-twoSidedLBFGSInvMatrix st *ᵥ g`. -/
theorem twoSidedLBFGSDir_eq_neg_mulVec {n : ℕ} (st : TwoSidedLBFGSState n)
    (g : EuclideanSpace ℝ (Fin n)) :
    twoSidedLBFGSDir st g = WithLp.toLp 2 (-(twoSidedLBFGSInvMatrix st *ᵥ g.ofLp)) := by
  rw [twoSidedLBFGSDir_def, twoSidedLBFGSInvMatrix_def,
    Optimization.lbfgsTwoLoop_eq_lbfgsInvMatrix_mulVec]

/-- Step-update equivalence between `x + α • p` and `x - α • H g` for `twoSidedLBFGSDir`. -/
theorem twoSidedLBFGSUpdateStep_eq_sub {n : ℕ} (st : TwoSidedLBFGSState n)
    (x g : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    x + α • twoSidedLBFGSDir st g =
      x - α • WithLp.toLp 2 (twoSidedLBFGSInvMatrix st *ᵥ g.ofLp) := by
  rw [twoSidedLBFGSDir_eq_neg_mulVec]
  ext i
  simp [sub_eq_add_neg]

/-- Two-pass sweep representation of `twoSidedLBFGSDir`. -/
theorem twoSidedLBFGSDir_eq_forwardSweep {n : ℕ} (st : TwoSidedLBFGSState n)
    (g : EuclideanSpace ℝ (Fin n)) :
    twoSidedLBFGSDir st g =
      WithLp.toLp 2 (-(Optimization.lbfgsForwardSweep (st.gamma • 1) st.pairs g.ofLp)) := by
  rw [twoSidedLBFGSDir_def, Optimization.lbfgsTwoLoop_eq_lbfgsForwardSweep]

/-- State invariant for Two-Sided L-BFGS: at most `m` pairs in the buffer, all lying in
`InTwoSidedEnvelope ε M`, and `st.gamma = 1 ∨ st.gamma ∈ Set.Icc (1 / M) (1 / ε)`. -/
def IsValidTwoSidedState {n : ℕ} (m : ℕ) (ε M : ℝ) (st : TwoSidedLBFGSState n) : Prop :=
  st.pairs.length ≤ m ∧ (∀ p ∈ st.pairs, InTwoSidedEnvelope ε M p.1 p.2) ∧
    (st.gamma = 1 ∨ st.gamma ∈ Set.Icc (1 / M) (1 / ε))

/-- Definitional unfolding of `IsValidTwoSidedState`. -/
theorem isValidTwoSidedState_def {n : ℕ} (m : ℕ) (ε M : ℝ) (st : TwoSidedLBFGSState n) :
    IsValidTwoSidedState m ε M st =
      (st.pairs.length ≤ m ∧ (∀ p ∈ st.pairs, InTwoSidedEnvelope ε M p.1 p.2) ∧
        (st.gamma = 1 ∨ st.gamma ∈ Set.Icc (1 / M) (1 / ε))) := rfl

@[simp, grind =]
theorem isValidTwoSidedState_iff {n : ℕ} (m : ℕ) (ε M : ℝ) (st : TwoSidedLBFGSState n) :
    IsValidTwoSidedState m ε M st ↔
      st.pairs.length ≤ m ∧ (∀ p ∈ st.pairs, InTwoSidedEnvelope ε M p.1 p.2) ∧
        (st.gamma = 1 ∨ st.gamma ∈ Set.Icc (1 / M) (1 / ε)) := Iff.rfl

/-- Sharpened Two-Sided L-BFGS state invariant distinguishing the un-updated empty state
`(st.pairs = [] ∧ st.gamma = 1)` from any post-update state with `st.gamma ∈ [1 / M, 1 / ε]`. -/
def IsExactTwoSidedState {n : ℕ} (m : ℕ) (ε M : ℝ) (st : TwoSidedLBFGSState n) : Prop :=
  st.pairs.length ≤ m ∧ (∀ p ∈ st.pairs, InTwoSidedEnvelope ε M p.1 p.2) ∧
    ((st.pairs = [] ∧ st.gamma = 1) ∨ st.gamma ∈ Set.Icc (1 / M) (1 / ε))

/-- Definitional unfolding of `IsExactTwoSidedState`. -/
theorem isExactTwoSidedState_def {n : ℕ} (m : ℕ) (ε M : ℝ) (st : TwoSidedLBFGSState n) :
    IsExactTwoSidedState m ε M st =
      (st.pairs.length ≤ m ∧ (∀ p ∈ st.pairs, InTwoSidedEnvelope ε M p.1 p.2) ∧
        ((st.pairs = [] ∧ st.gamma = 1) ∨ st.gamma ∈ Set.Icc (1 / M) (1 / ε))) := rfl

@[simp, grind =]
theorem isExactTwoSidedState_iff {n : ℕ} (m : ℕ) (ε M : ℝ) (st : TwoSidedLBFGSState n) :
    IsExactTwoSidedState m ε M st ↔
      st.pairs.length ≤ m ∧ (∀ p ∈ st.pairs, InTwoSidedEnvelope ε M p.1 p.2) ∧
        ((st.pairs = [] ∧ st.gamma = 1) ∨ st.gamma ∈ Set.Icc (1 / M) (1 / ε)) := Iff.rfl

theorem IsExactTwoSidedState.isValid {n : ℕ} {m : ℕ} {ε M : ℝ} {st : TwoSidedLBFGSState n}
    (h : IsExactTwoSidedState m ε M st) : IsValidTwoSidedState m ε M st :=
  ⟨h.1, h.2.1, h.2.2.imp And.right id⟩

theorem IsExactTwoSidedState.gamma_mem_Icc_of_pairs_nonempty {n : ℕ} {m : ℕ} {ε M : ℝ}
    {st : TwoSidedLBFGSState n} (h : IsExactTwoSidedState m ε M st) (hne : st.pairs ≠ []) :
    st.gamma ∈ Set.Icc (1 / M) (1 / ε) := by
  rcases h.2.2 with ⟨hnil, _⟩ | hmem
  · exact absurd hnil hne
  · exact hmem

/-- Initial state satisfies `IsExactTwoSidedState` for all `m, ε, M`. -/
theorem isExactTwoSidedState_init (n m : ℕ) (ε M : ℝ) :
    IsExactTwoSidedState m ε M (twoSidedLBFGSInit n) := by
  simp [isExactTwoSidedState_iff]

/-- Initial state satisfies `IsValidTwoSidedState` for all `m, ε, M`. -/
theorem isValidTwoSidedState_init (n m : ℕ) (ε M : ℝ) :
    IsValidTwoSidedState m ε M (twoSidedLBFGSInit n) :=
  (isExactTwoSidedState_init n m ε M).isValid

/-- Preservation of `IsExactTwoSidedState` under `twoSidedLBFGSUpdateBuffer` when `0 < ε`. -/
theorem IsExactTwoSidedState.updateBuffer {n : ℕ} {m : ℕ} {ε M : ℝ}
    {st : TwoSidedLBFGSState n} (h : IsExactTwoSidedState m ε M st) (hε : 0 < ε)
    (s y : Fin n → ℝ) :
    IsExactTwoSidedState m ε M (twoSidedLBFGSUpdateBuffer m ε M st s y) := by
  by_cases hcond : InTwoSidedEnvelope ε M s y
  · rw [twoSidedLBFGSUpdateBuffer_of_inEnvelope m st hcond]
    refine ⟨Optimization.length_lbfgsPushPair_le m s y st.pairs, fun p hp ↦ ?_,
      Or.inr (hcond.orenSpedicato_mem_Icc hε)⟩
    have hmem := List.mem_of_mem_take hp
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact hcond
    · exact h.2.1 p htail
  · rwa [twoSidedLBFGSUpdateBuffer_of_not_inEnvelope m st hcond]

/-- Preservation of `IsValidTwoSidedState` under `twoSidedLBFGSUpdateBuffer` when `0 < ε`. -/
theorem IsValidTwoSidedState.updateBuffer {n : ℕ} {m : ℕ} {ε M : ℝ}
    {st : TwoSidedLBFGSState n} (h : IsValidTwoSidedState m ε M st) (hε : 0 < ε)
    (s y : Fin n → ℝ) :
    IsValidTwoSidedState m ε M (twoSidedLBFGSUpdateBuffer m ε M st s y) := by
  by_cases hcond : InTwoSidedEnvelope ε M s y
  · rw [twoSidedLBFGSUpdateBuffer_of_inEnvelope m st hcond]
    refine ⟨Optimization.length_lbfgsPushPair_le m s y st.pairs, fun p hp ↦ ?_,
      Or.inr (hcond.orenSpedicato_mem_Icc hε)⟩
    have hmem := List.mem_of_mem_take hp
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact hcond
    · exact h.2.1 p htail
  · rwa [twoSidedLBFGSUpdateBuffer_of_not_inEnvelope m st hcond]

/-- Strict positivity of `st.gamma` for any `IsValidTwoSidedState m ε M st` with `0 < ε, 0 < M`. -/
theorem IsValidTwoSidedState.gamma_pos {n : ℕ} {m : ℕ} {ε M : ℝ}
    {st : TwoSidedLBFGSState n} (h : IsValidTwoSidedState m ε M st)
    (hM : 0 < M) : 0 < st.gamma := by
  rcases h.2.2 with h1 | hmem
  · linarith
  · exact lt_of_lt_of_le (one_div_pos.mpr hM) hmem.1

/-- Positive definiteness of `twoSidedLBFGSInvMatrix st` for any `IsValidTwoSidedState` with
`0 < ε` and `0 < M`. -/
theorem IsValidTwoSidedState.posDef_invMatrix {n : ℕ} {m : ℕ} {ε M : ℝ}
    {st : TwoSidedLBFGSState n} (h : IsValidTwoSidedState m ε M st)
    (hε : 0 < ε) (hM : 0 < M) : (twoSidedLBFGSInvMatrix st).PosDef := by
  rw [twoSidedLBFGSInvMatrix_def]
  exact Optimization.posDef_lbfgsInvMatrix
    ((Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul (h.gamma_pos hM))
    fun p hp ↦ (h.2.1 p hp).curv_pos hε

/-- Strict descent `⟪g, twoSidedLBFGSDir st g⟫_ℝ < 0` for any nonzero `g` and valid state `st`
when `0 < ε` and `0 < M`. -/
theorem IsValidTwoSidedState.descent {n : ℕ} {m : ℕ} {ε M : ℝ}
    {st : TwoSidedLBFGSState n} (h : IsValidTwoSidedState m ε M st)
    (hε : 0 < ε) (hM : 0 < M) {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    ⟪g, twoSidedLBFGSDir st g⟫_ℝ < 0 := by
  rw [inner_eq_dotProduct, ofLp_twoSidedLBFGSDir]
  have hg' : g.ofLp ≠ 0 := fun h0 ↦ hg (WithLp.ofLp_injective 2 h0)
  exact Optimization.dotProduct_neg_lbfgsTwoLoop_lt_zero
    ((Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul (h.gamma_pos hM))
    (fun p hp ↦ (h.2.1 p hp).curv_pos hε) hg'

/-- Full execution trajectory of the Two-Sided L-BFGS algorithm on objective
`f : EuclideanSpace ℝ (Fin n) → ℝ` with memory depth `m`, envelope bounds `ε, M`, strong Wolfe
parameters `c₁, c₂`, iterates `x`, step lengths `α`, and states `st`. -/
structure IsTwoSidedLBFGSTrajectory {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (m : ℕ) (ε M c₁ c₂ : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (st : ℕ → TwoSidedLBFGSState n) : Prop where
  init_eq : st 0 = twoSidedLBFGSInit n
  strongWolfe : ∀ k : ℕ,
    Optimization.SatisfiesStrongWolfe
      (fun t : ℝ ↦ f (x k + t • twoSidedLBFGSDir (st k) (gradient f (x k)))) c₁ c₂ (α k)
  step_eq : ∀ k : ℕ, x (k + 1) = x k + α k • twoSidedLBFGSDir (st k) (gradient f (x k))
  state_eq : ∀ k : ℕ,
    st (k + 1) = twoSidedLBFGSUpdateBuffer m ε M (st k)
      (x (k + 1) - x k).ofLp (gradient f (x (k + 1)) - gradient f (x k)).ofLp

/-- Definitional unfolding of `IsTwoSidedLBFGSTrajectory`. -/
theorem isTwoSidedLBFGSTrajectory_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (m : ℕ) (ε M c₁ c₂ : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (st : ℕ → TwoSidedLBFGSState n) :
    IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st ↔
      st 0 = twoSidedLBFGSInit n ∧
        (∀ k : ℕ, Optimization.SatisfiesStrongWolfe
          (fun t : ℝ ↦ f (x k + t • twoSidedLBFGSDir (st k) (gradient f (x k)))) c₁ c₂ (α k)) ∧
        (∀ k : ℕ, x (k + 1) = x k + α k • twoSidedLBFGSDir (st k) (gradient f (x k))) ∧
        (∀ k : ℕ, st (k + 1) = twoSidedLBFGSUpdateBuffer m ε M (st k)
          (x (k + 1) - x k).ofLp (gradient f (x (k + 1)) - gradient f (x k)).ofLp) :=
  ⟨fun h ↦ ⟨h.init_eq, h.strongWolfe, h.step_eq, h.state_eq⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

@[simp, grind =]
theorem isTwoSidedLBFGSTrajectory_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (m : ℕ) (ε M c₁ c₂ : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (st : ℕ → TwoSidedLBFGSState n) :
    IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st ↔
      st 0 = twoSidedLBFGSInit n ∧
        (∀ k : ℕ, Optimization.SatisfiesStrongWolfe
          (fun t : ℝ ↦ f (x k + t • twoSidedLBFGSDir (st k) (gradient f (x k)))) c₁ c₂ (α k)) ∧
        (∀ k : ℕ, x (k + 1) = x k + α k • twoSidedLBFGSDir (st k) (gradient f (x k))) ∧
        (∀ k : ℕ, st (k + 1) = twoSidedLBFGSUpdateBuffer m ε M (st k)
          (x (k + 1) - x k).ofLp (gradient f (x (k + 1)) - gradient f (x k)).ofLp) :=
  isTwoSidedLBFGSTrajectory_def f m ε M c₁ c₂ x α st

section TrajectoryTheorems

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ} {ε M c₁ c₂ : ℝ}
  {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {st : ℕ → TwoSidedLBFGSState n}

/-- Every state along an `IsTwoSidedLBFGSTrajectory` satisfies `IsExactTwoSidedState` when
`0 < ε`. -/
theorem IsTwoSidedLBFGSTrajectory.exactState
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st) (hε : 0 < ε) (k : ℕ) :
    IsExactTwoSidedState m ε M (st k) := by
  induction k with
  | zero =>
    rw [htraj.init_eq]
    exact isExactTwoSidedState_init n m ε M
  | succ k ih =>
    rw [htraj.state_eq k]
    exact ih.updateBuffer hε _ _

/-- Every state along an `IsTwoSidedLBFGSTrajectory` satisfies `IsValidTwoSidedState`. -/
theorem IsTwoSidedLBFGSTrajectory.validState
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st) (hε : 0 < ε) (k : ℕ) :
    IsValidTwoSidedState m ε M (st k) :=
  (htraj.exactState hε k).isValid

theorem IsTwoSidedLBFGSTrajectory.pairs_length_le
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st) (hε : 0 < ε) (k : ℕ) :
    (st k).pairs.length ≤ m :=
  (htraj.exactState hε k).1

theorem IsTwoSidedLBFGSTrajectory.pairs_mem_envelope
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st) (hε : 0 < ε) (k : ℕ) :
    ∀ p ∈ (st k).pairs, InTwoSidedEnvelope ε M p.1 p.2 :=
  (htraj.exactState hε k).2.1

theorem IsTwoSidedLBFGSTrajectory.gamma_eq_one_or_mem_Icc
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st) (hε : 0 < ε) (k : ℕ) :
    (st k).gamma = 1 ∨ (st k).gamma ∈ Set.Icc (1 / M) (1 / ε) :=
  (htraj.validState hε k).2.2

theorem IsTwoSidedLBFGSTrajectory.gamma_mem_Icc_of_pairs_nonempty
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st) (hε : 0 < ε) (k : ℕ)
    (hne : (st k).pairs ≠ []) : (st k).gamma ∈ Set.Icc (1 / M) (1 / ε) :=
  (htraj.exactState hε k).gamma_mem_Icc_of_pairs_nonempty hne

/-- If no pair before step `k` satisfied `InTwoSidedEnvelope`, then `st k = twoSidedLBFGSInit n`. -/
theorem IsTwoSidedLBFGSTrajectory.eq_init_of_never_accepted
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st) (k : ℕ)
    (hnone : ∀ j < k, ¬ InTwoSidedEnvelope ε M
      (x (j + 1) - x j).ofLp (gradient f (x (j + 1)) - gradient f (x j)).ofLp) :
    st k = twoSidedLBFGSInit n := by
  induction k with
  | zero => exact htraj.init_eq
  | succ k ih =>
    have hk := ih fun j hj ↦ hnone j (Nat.lt_succ_of_lt hj)
    rw [htraj.state_eq k,
      twoSidedLBFGSUpdateBuffer_of_not_inEnvelope m (st k) (hnone k (Nat.lt_succ_self k)), hk]

/-- Once at least one step before `k` satisfied `InTwoSidedEnvelope`,
`(st k).gamma ∈ [1 / M, 1 / ε]` unconditionally (even when `m = 0`). -/
theorem IsTwoSidedLBFGSTrajectory.gamma_mem_Icc_of_exists_accepted
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st) (hε : 0 < ε) (k : ℕ)
    (hex : ∃ j < k, InTwoSidedEnvelope ε M
      (x (j + 1) - x j).ofLp (gradient f (x (j + 1)) - gradient f (x j)).ofLp) :
    (st k).gamma ∈ Set.Icc (1 / M) (1 / ε) := by
  induction k with
  | zero =>
    rcases hex with ⟨j, hj, _⟩
    exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    by_cases hcond : InTwoSidedEnvelope ε M
        (x (k + 1) - x k).ofLp (gradient f (x (k + 1)) - gradient f (x k)).ofLp
    · rw [htraj.state_eq k, twoSidedLBFGSUpdateBuffer_of_inEnvelope m (st k) hcond]
      exact hcond.orenSpedicato_mem_Icc hε
    · rw [htraj.state_eq k, twoSidedLBFGSUpdateBuffer_of_not_inEnvelope m (st k) hcond]
      rcases hex with ⟨j, hj, hacc⟩
      have hjk : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) fun heq ↦ hcond (heq ▸ hacc)
      exact ih ⟨j, hjk, hacc⟩

theorem IsTwoSidedLBFGSTrajectory.gamma_pos
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st) (hε : 0 < ε) (hM : 0 < M)
    (k : ℕ) : 0 < (st k).gamma :=
  (htraj.validState hε k).gamma_pos hM

theorem IsTwoSidedLBFGSTrajectory.posDef_invMatrix
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st) (hε : 0 < ε) (hM : 0 < M)
    (k : ℕ) : (twoSidedLBFGSInvMatrix (st k)).PosDef :=
  (htraj.validState hε k).posDef_invMatrix hε hM

theorem IsTwoSidedLBFGSTrajectory.descent
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st) (hε : 0 < ε) (hM : 0 < M)
    (k : ℕ) (hg : gradient f (x k) ≠ 0) :
    ⟪gradient f (x k), twoSidedLBFGSDir (st k) (gradient f (x k))⟫_ℝ < 0 :=
  (htraj.validState hε k).descent hε hM hg

theorem IsTwoSidedLBFGSTrajectory.step_pos
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st) (k : ℕ) : 0 < α k :=
  (htraj.strongWolfe k).pos

end TrajectoryTheorems

end Algorithm3

/-! ### 6. Concrete `Fin 2` Non-Vacuity and Separation Witnesses -/

section ConcreteWitnesses

/-- Concrete `Fin 2` non-vacuity witness demonstrating both accepted and skipped updates
(violating either the upper bound `M` or lower bound `ε` of `InTwoSidedEnvelope`) in
`twoSidedLBFGSUpdateBuffer`, while preserving `IsExactTwoSidedState`, positive definiteness of
`twoSidedLBFGSInvMatrix`, and `gamma ∈ [1 / M, 1 / ε]`. -/
theorem exists_finTwo_twoSidedLBFGSUpdateBuffer_accept_and_skip :
    let m : ℕ := 2
    let ε : ℝ := 1 / 2
    let M : ℝ := 5
    let s₁ : Fin 2 → ℝ := ![1, 0]
    let y₁ : Fin 2 → ℝ := ![2, 1]
    let s₂ : Fin 2 → ℝ := ![1, 0]
    let y₂ : Fin 2 → ℝ := ![1, 3]
    let s₃ : Fin 2 → ℝ := ![1, 0]
    let y₃ : Fin 2 → ℝ := ![1 / 4, 0]
    let s₄ : Fin 2 → ℝ := ![0, 1]
    let y₄ : Fin 2 → ℝ := ![1, 3]
    let st₀ := twoSidedLBFGSInit 2
    let st₁ := twoSidedLBFGSUpdateBuffer m ε M st₀ s₁ y₁
    let st₂ := twoSidedLBFGSUpdateBuffer m ε M st₁ s₂ y₂
    let st₃ := twoSidedLBFGSUpdateBuffer m ε M st₂ s₃ y₃
    let st₄ := twoSidedLBFGSUpdateBuffer m ε M st₃ s₄ y₄
    InTwoSidedEnvelope ε M s₁ y₁ ∧
      ε ≤ (y₂ ⬝ᵥ s₂) / (s₂ ⬝ᵥ s₂) ∧ ¬ InTwoSidedEnvelope ε M s₂ y₂ ∧
      ¬ InTwoSidedEnvelope ε M s₃ y₃ ∧
      InTwoSidedEnvelope ε M s₄ y₄ ∧
      st₁ = ⟨[(s₁, y₁)], 2 / 5⟩ ∧ st₂ = st₁ ∧ st₃ = st₁ ∧
      st₄ = ⟨[(s₄, y₄), (s₁, y₁)], 3 / 10⟩ ∧
      IsExactTwoSidedState m ε M st₄ ∧ (twoSidedLBFGSInvMatrix st₄).PosDef := by
  intro m ε M s₁ y₁ s₂ y₂ s₃ y₃ s₄ y₄ st₀ st₁ st₂ st₃ st₄
  have hs1 : s₁ ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; norm_num [s₁] at h0
  have hs4 : s₄ ≠ 0 := fun h ↦ by have h1 := congr_fun h 1; norm_num [s₄] at h1
  have h1 : InTwoSidedEnvelope ε M s₁ y₁ := by
    refine ⟨hs1, ?_, ?_⟩ <;> norm_num [ε, M, s₁, y₁, dotProduct, Fin.sum_univ_two]
  have h2_low : ε ≤ (y₂ ⬝ᵥ s₂) / (s₂ ⬝ᵥ s₂) := by
    norm_num [ε, s₂, y₂, dotProduct, Fin.sum_univ_two]
  have h2_not : ¬ InTwoSidedEnvelope ε M s₂ y₂ := by
    rintro ⟨_, _, hup⟩
    norm_num [M, s₂, y₂, dotProduct, Fin.sum_univ_two] at hup
  have h3_not : ¬ InTwoSidedEnvelope ε M s₃ y₃ := by
    rintro ⟨_, hlo, _⟩
    norm_num [ε, s₃, y₃, dotProduct, Fin.sum_univ_two] at hlo
  have h4 : InTwoSidedEnvelope ε M s₄ y₄ := by
    refine ⟨hs4, ?_, ?_⟩ <;> norm_num [ε, M, s₄, y₄, dotProduct, Fin.sum_univ_two]
  have hst1 : st₁ = ⟨[(s₁, y₁)], 2 / 5⟩ := by
    dsimp [st₁]
    rw [twoSidedLBFGSUpdateBuffer_of_inEnvelope m st₀ h1]
    simp [st₀, Optimization.lbfgsPushPair_def, orenSpedicatoFactor_def, s₁, y₁, dotProduct,
      Fin.sum_univ_two]
    norm_num
  have hst2 : st₂ = st₁ := twoSidedLBFGSUpdateBuffer_of_not_inEnvelope m st₁ h2_not
  have hst3 : st₃ = st₁ := by
    dsimp [st₃]
    rw [hst2]
    exact twoSidedLBFGSUpdateBuffer_of_not_inEnvelope m st₁ h3_not
  have hst4 : st₄ = ⟨[(s₄, y₄), (s₁, y₁)], 3 / 10⟩ := by
    dsimp [st₄]
    rw [hst3, twoSidedLBFGSUpdateBuffer_of_inEnvelope m st₁ h4, hst1]
    simp [Optimization.lbfgsPushPair_def, orenSpedicatoFactor_def, s₄, y₄, dotProduct,
      Fin.sum_univ_two]
    norm_num
  have hex : IsExactTwoSidedState m ε M st₄ := by
    have h0 := isExactTwoSidedState_init 2 m ε M
    have hε : 0 < ε := by norm_num [ε]
    exact (((h0.updateBuffer hε s₁ y₁).updateBuffer hε s₂ y₂).updateBuffer hε s₃ y₃).updateBuffer
      hε s₄ y₄
  exact ⟨h1, h2_low, h2_not, h3_not, h4, hst1, hst2, hst3, hst4, hex,
    hex.isValid.posDef_invMatrix (by norm_num [ε]) (by norm_num [M])⟩

private lemma hasGradientAt_half_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, z⟫_ℝ)
      (fderivInnerCLM ℝ (x, x) |>.comp
        ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))) x :=
    (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x) x := by
    have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) =
        fun z ↦ (1 / 2 : ℝ) * ⟪z, z⟫_ℝ := by
      ext1 z
      rw [real_inner_self_eq_norm_sq]
    rw [heq]
    convert h1.const_smul (1 / 2 : ℝ) using 1
    ext v
    simp [real_inner_comm]
    ring
  simpa using h2.hasGradientAt

private lemma bfgsInvUpdate_one_self_self {n : ℕ} {s : Fin n → ℝ} (hs : s ≠ 0) :
    Optimization.bfgsInvUpdate (1 : Matrix (Fin n) (Fin n) ℝ) s s = 1 := by
  have hss : s ⬝ᵥ s ≠ 0 := (dotProduct_self_pos_of_ne_zero hs).ne'
  rw [Optimization.bfgsInvUpdate_eq_add_rankTwo, Matrix.one_mulVec, Matrix.vecMul_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  field_simp [hss]
  ring

/-- Concrete `Fin 2` non-vacuity witness for `IsTwoSidedLBFGSTrajectory` on the smooth objective
`f z = (1 / 2) * ‖z‖ ^ 2`: starting from `x₀ = WithLp.toLp 2 ![1, 0]` with constant strong Wolfe
step length `α k = 1 / 2`, every iterate satisfies `x k ≠ 0`, every secant pair is accepted into the
`[1 / 2, 2]` envelope, and `twoSidedLBFGSInvMatrix (st k) = 1` for all `k`. -/
theorem exists_finTwo_isTwoSidedLBFGSTrajectory_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (α : ℕ → ℝ)
      (st : ℕ → TwoSidedLBFGSState 2),
      IsTwoSidedLBFGSTrajectory f 1 (1 / 2) 2 (1 / 4) (3 / 4) x α st ∧
        (∀ k : ℕ, gradient f (x k) = x k ∧ x k ≠ 0 ∧
          twoSidedLBFGSInvMatrix (st k) = 1 ∧ (st k).gamma = 1) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ ((1 / 2 : ℝ) ^ k) • e₀
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  let st : ℕ → TwoSidedLBFGSState 2 :=
    Nat.rec (twoSidedLBFGSInit 2) fun k stk ↦
      twoSidedLBFGSUpdateBuffer 1 (1 / 2) 2 stk
        (x (k + 1) - x k).ofLp (gradient f (x (k + 1)) - gradient f (x k)).ofLp
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 2), gradient f z = z :=
    fun z ↦ (hasGradientAt_half_norm_sq z).gradient
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congrArg WithLp.ofLp h) 0
    norm_num [e₀] at h0
  have hx_ne : ∀ k : ℕ, x k ≠ 0 := fun k ↦ by
    simp only [x, smul_eq_zero, pow_eq_zero_iff', one_div, inv_eq_zero, OfNat.ofNat_ne_zero,
      ne_eq, false_and, false_or]
    exact he₀_ne
  have hinv_gamma : ∀ k : ℕ, twoSidedLBFGSInvMatrix (st k) = 1 ∧ (st k).gamma = 1 := by
    intro k
    induction k with
    | zero => simp [st]
    | succ k ih =>
      have hk_step : (x (k + 1) - x k).ofLp = (-((1 / 2 : ℝ) ^ (k + 1))) • e₀.ofLp := by
        dsimp [x]
        rw [← sub_smul, pow_succ]
        ext i
        simp
        ring
      have hk_grad : (gradient f (x (k + 1)) - gradient f (x k)).ofLp =
          (x (k + 1) - x k).ofLp := by
        rw [hgrad, hgrad]
      have hs_ne : (x (k + 1) - x k).ofLp ≠ 0 := by
        rw [hk_step]
        refine smul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))) ?_
        exact fun h ↦ he₀_ne (WithLp.ofLp_injective 2 h)
      have hss_pos : 0 < (x (k + 1) - x k).ofLp ⬝ᵥ (x (k + 1) - x k).ofLp :=
        dotProduct_self_pos_of_ne_zero hs_ne
      have henv : InTwoSidedEnvelope (1 / 2) 2
          (x (k + 1) - x k).ofLp (gradient f (x (k + 1)) - gradient f (x k)).ofLp := by
        rw [hk_grad, inTwoSidedEnvelope_iff, div_self hss_pos.ne']
        exact ⟨hs_ne, by norm_num, by norm_num⟩
      have hst_eq : st (k + 1) = ⟨[((x (k + 1) - x k).ofLp, (x (k + 1) - x k).ofLp)], 1⟩ := by
        change twoSidedLBFGSUpdateBuffer 1 (1 / 2) 2 (st k) _ _ = _
        rw [twoSidedLBFGSUpdateBuffer_of_inEnvelope 1 (st k) henv, hk_grad,
          Optimization.lbfgsPushPair_def, List.take_succ_cons, List.take_zero,
          orenSpedicatoFactor_def, div_self hss_pos.ne']
      rw [hst_eq]
      refine ⟨?_, rfl⟩
      simp only [twoSidedLBFGSInvMatrix_def, one_smul, Optimization.lbfgsInvMatrix_cons,
        Optimization.lbfgsInvMatrix_nil]
      exact bfgsInvUpdate_one_self_self hs_ne
  have hdir : ∀ k : ℕ, twoSidedLBFGSDir (st k) (gradient f (x k)) = -(x k) := by
    intro k
    rw [twoSidedLBFGSDir_eq_neg_mulVec, (hinv_gamma k).1, Matrix.one_mulVec, hgrad]
    rfl
  refine ⟨f, x, α, st, ⟨rfl, fun k ↦ ?_, fun k ↦ ?_, fun _ ↦ rfl⟩, fun k ↦ ?_⟩
  · have hdiff : Differentiable ℝ f := fun z ↦ (hasGradientAt_half_norm_sq z).differentiableAt
    rw [satisfiesStrongWolfe_line_iff_euclidean (hdiff (x k)) (hdiff _)]
    · rw [hdir k, hgrad, hgrad, inner_neg_right, real_inner_self_eq_norm_sq]
      have hhalf : x k + (1 / 2 : ℝ) • -(x k) = (1 / 2 : ℝ) • x k := by
        rw [smul_neg, ← neg_smul]
        nth_rw 1 [← one_smul ℝ (x k)]
        rw [← add_smul]
        norm_num
      rw [hhalf]
      dsimp only [f]
      simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hnorm_nn : 0 ≤ ‖x k‖ ^ 2 := sq_nonneg _
      refine ⟨by norm_num [α], ?_, ?_⟩
      · dsimp [α]
        nlinarith
      · rw [abs_neg, abs_of_nonneg (by positivity)]
        nlinarith
    · rw [hdir k, hgrad, inner_neg_right, real_inner_self_eq_norm_sq]
      exact neg_nonpos.mpr (sq_nonneg _)
  · rw [hdir k]
    dsimp [x, α]
    rw [smul_neg, ← neg_smul, pow_succ]
    nth_rw 1 [← one_smul ℝ (((1 / 2 : ℝ) ^ k) • e₀)]
    rw [← add_smul, smul_smul]
    ring_nf
  · exact ⟨hgrad (x k), hx_ne k, (hinv_gamma k).1, (hinv_gamma k).2⟩

end ConcreteWitnesses

end Papers.arxiv_2607_05836
