module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit,
Efe C. Balta, and John Lygeros, "A Unified Control-Theoretic Framework for Saddle-Point
Dynamics in Constrained Optimization", arXiv:2604.09252 (v2),
https://arxiv.org/abs/2604.09252. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2604_09252.SaddleMatrix
public import Papers.arxiv_2604_09252.UnifiedFramework

import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Convergence Analysis of Affine-Constrained PID Saddle-Point Flows

Formalizes Section 4.2 of Veronica Centorrino, Rawan Hoteit, Efe C. Balta, and John Lygeros,
*"A Unified Control-Theoretic Framework for Saddle-Point Dynamics in Constrained Optimization"*
(`arXiv:2604.09252v2`), establishing global exponential contraction, equilibrium uniqueness,
constrained optimality, quadratic Lyapunov decay, and input-to-state stability (ISS) for
affine-constrained PID saddle-point flows (PID-SPF).

In `arXiv:2604.09252v2`, Theorem 4.2 uses $b_{\min} = \rho$ and $m_{\min} = 1$; here
`Papers.arxiv_2604_09252.affinePIDAlphaSharp` and `Papers.arxiv_2604_09252.affinePIDRateSharp`
tighten the `v2` contraction rate via $m_{\min} = 1 + k_d a_{\min}$ using the subspace-refined LMI
from `SaddleMatrix.lean`. For completeness, `Papers.arxiv_2604_09252.affinePIDAlphaPaper`,
`affinePIDRatePaper`, `affine_pid_contractivity_paper`,
and `Papers.arxiv_2604_09252.affineRatePaper_counterexample` are retained for the earlier `v1` rate
with $b_{\min} = \rho + k_p a_{\min}$.

## Main declarations

- `Papers.arxiv_2604_09252.affineEqConstrainedProblem`,
  `Papers.arxiv_2604_09252.jacobian_affineEqConstrainedProblem_h`,
  `Papers.arxiv_2604_09252.pidMetric_affineEqConstrainedProblem_h`,
  `Papers.arxiv_2604_09252.affinePIDSaddleVectorField`,
  `Papers.arxiv_2604_09252.riemannianSaddleVectorField_affineEqConstrainedProblem`,
  `Papers.arxiv_2604_09252.isPIDSPFTrajectory_affineEqConstrainedProblem_iff`.
- `Papers.arxiv_2604_09252.affinePIDAlphaSharp`, `Papers.arxiv_2604_09252.affinePIDRateSharp`,
  `Papers.arxiv_2604_09252.affinePIDAlphaPaper`, `Papers.arxiv_2604_09252.affinePIDRatePaper`,
  `Papers.arxiv_2604_09252.affinePIDLyapunovMatrix`,
  `Papers.arxiv_2604_09252.primalDualToWeighted`,
  `Papers.arxiv_2604_09252.affinePIDSaddleWeightedField`,
  `Papers.arxiv_2604_09252.affinePIDLyapunovFunction`,
  `Papers.arxiv_2604_09252.affinePIDLyapunovFunction_eq_norm_sq`,
  `Papers.arxiv_2604_09252.affinePIDLyapunovFunction_eq_quadratic`.
- `Papers.arxiv_2604_09252.hessianMatrix`, `Papers.arxiv_2604_09252.isSymm_hessianMatrix`,
  `Papers.arxiv_2604_09252.hessianMatrix_bounds`,
  `Papers.arxiv_2604_09252.exists_lipschitzWith_affinePIDSaddleWeightedField`,
  `Papers.arxiv_2604_09252.differentiableAt_affinePIDSaddleWeightedField_iff`,
  `Papers.arxiv_2604_09252.fderiv_affinePIDSaddleWeightedField`.
- `Papers.arxiv_2604_09252.posDef_affinePIDLyapunovMatrix_sharp`,
  `Papers.arxiv_2604_09252.affine_pid_contractivity`,
  `Papers.arxiv_2604_09252.isStronglyContractingAutonomousOn_affinePIDSaddleWeightedField`,
  `Papers.arxiv_2604_09252.posDef_affinePIDLyapunovMatrix_paper`,
  `Papers.arxiv_2604_09252.affine_pid_contractivity_paper`,
  `Papers.arxiv_2604_09252.counterexampleObjective`,
  `Papers.arxiv_2604_09252.counterexampleMatrix`,
  `Papers.arxiv_2604_09252.affineRatePaper_counterexample`.
- `Papers.arxiv_2604_09252.affinePIDSaddleVectorField_eq_zero_iff`,
  `Papers.arxiv_2604_09252.existsUnique_affine_equilibrium_and_constrained_min`,
  `Papers.arxiv_2604_09252.affinePIDLyapunovFunction_le_exp_mul`,
  `Papers.arxiv_2604_09252.norm_primalDualToWeighted_sub_equilibrium_le_of_disturbance`.

## Source correspondence

- `\label{sec:convergence}`, `\label{eq:riemannian_saddle_affine}`:
  `Papers.arxiv_2604_09252.affineEqConstrainedProblem`,
  `Papers.arxiv_2604_09252.affinePIDSaddleVectorField`,
  `Papers.arxiv_2604_09252.riemannianSaddleVectorField_affineEqConstrainedProblem`,
  `Papers.arxiv_2604_09252.isPIDSPFTrajectory_affineEqConstrainedProblem_iff`.
- `\label{ass:1_f}`, `\label{ass:2_A}`,
  `\label{thm:riemannian_saddle_affine-contractivity}`, `\label{thm:def:P}`,
  `\label{thm:def:alpha}`, `\label{thm:def:c}`, and quadratic Lyapunov energy:
  `Papers.arxiv_2604_09252.hessianMatrix_bounds`,
  `Papers.arxiv_2604_09252.affinePIDAlphaSharp`,
  `Papers.arxiv_2604_09252.affinePIDRateSharp`,
  `Papers.arxiv_2604_09252.affinePIDLyapunovMatrix`,
  `Papers.arxiv_2604_09252.affinePIDLyapunovFunction`,
  `Papers.arxiv_2604_09252.affine_pid_contractivity`,
  `Papers.arxiv_2604_09252.existsUnique_affine_equilibrium_and_constrained_min`,
  `Papers.arxiv_2604_09252.affinePIDLyapunovFunction_le_exp_mul`,
  `Papers.arxiv_2604_09252.norm_primalDualToWeighted_sub_equilibrium_le_of_disturbance`.
-/

public section

noncomputable section

open Filter InnerProductSpace PaperLib.Optimization.FirstOrder Set
open scoped ContDiff Gradient InnerProductSpace Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2604_09252

/-! ### 1. Affine Equality-Constrained Problem and Affine PID-SPF Vector Field -/

section AffineProblem

variable {n m : ℕ}

/-- Equality-constrained problem $\min_{x \in \mathbb{R}^n} f(x)$ subject to $A x - b = 0_m$. -/
def affineEqConstrainedProblem (f : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : EqConstrainedProblem n m :=
  ⟨f, fun x ↦ A.toEuclideanLin x - b⟩

/-- Definitional expansion of `Papers.arxiv_2604_09252.affineEqConstrainedProblem`. -/
lemma affineEqConstrainedProblem_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    affineEqConstrainedProblem f A b = ⟨f, fun x ↦ A.toEuclideanLin x - b⟩ := by rfl

/-- Objective projection of `Papers.arxiv_2604_09252.affineEqConstrainedProblem`. -/
@[simp, grind =] lemma affineEqConstrainedProblem_f (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    (affineEqConstrainedProblem f A b).f = f := by rfl

/-- Constraint-map evaluation of `Papers.arxiv_2604_09252.affineEqConstrainedProblem`. -/
@[simp, grind =] lemma affineEqConstrainedProblem_h_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    (affineEqConstrainedProblem f A b).h x = A.toEuclideanLin x - b := by rfl

/-- The Jacobian of `(affineEqConstrainedProblem f A b).h` is everywhere equal to `A`. -/
@[simp, grind =] theorem jacobian_affineEqConstrainedProblem_h (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    jacobian (affineEqConstrainedProblem f A b).h x = A := jacobian_affine A b x

/-- The PID Riemannian metric of `affineEqConstrainedProblem f A b` is $I_n + k_d A^\top A$. -/
@[simp, grind =] theorem pidMetric_affineEqConstrainedProblem_h (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (kd : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pidMetric (affineEqConstrainedProblem f A b).h kd x = 1 + kd • (Aᵀ * A) := by
  rw [pidMetric_def, jacobian_affineEqConstrainedProblem_h]

private lemma differentiable_affineConstraint (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin x - b) :=
  fun x ↦ (A.toEuclideanLin.toContinuousLinearMap.differentiableAt (x := x)).sub
    (differentiableAt_const b)

/-- Explicit primal-dual vector field
$(-(I_n + k_d A^\top A)^{-1}(\nabla f(x) + A^\top \xi + k_p A^\top(A x - b)),\, k_i(A x - b))$
of the affine-constrained PID saddle-point flow. -/
def affinePIDSaddleVectorField (f : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (kp ki kd : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (-(1 + kd • (Aᵀ * A))⁻¹.toEuclideanLin
      (gradient f z.1 + Aᵀ.toEuclideanLin z.2 + kp • Aᵀ.toEuclideanLin (A.toEuclideanLin z.1 - b)),
    ki • (A.toEuclideanLin z.1 - b))

/-- Definitional expansion of `Papers.arxiv_2604_09252.affinePIDSaddleVectorField`. -/
lemma affinePIDSaddleVectorField_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (kp ki kd : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    affinePIDSaddleVectorField f A b kp ki kd z = (-(1 + kd • (Aᵀ * A))⁻¹.toEuclideanLin
      (gradient f z.1 + Aᵀ.toEuclideanLin z.2 + kp • Aᵀ.toEuclideanLin (A.toEuclideanLin z.1 - b)),
      ki • (A.toEuclideanLin z.1 - b)) := by rfl

/-- Primal component of `Papers.arxiv_2604_09252.affinePIDSaddleVectorField`. -/
@[simp, grind =] lemma affinePIDSaddleVectorField_fst (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (kp ki kd : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (affinePIDSaddleVectorField f A b kp ki kd z).1 = -(1 + kd • (Aᵀ * A))⁻¹.toEuclideanLin
      (gradient f z.1 + Aᵀ.toEuclideanLin z.2 +
        kp • Aᵀ.toEuclideanLin (A.toEuclideanLin z.1 - b)) := by rfl

/-- Dual component of `Papers.arxiv_2604_09252.affinePIDSaddleVectorField`. -/
@[simp, grind =] lemma affinePIDSaddleVectorField_snd (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (kp ki kd : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (affinePIDSaddleVectorField f A b kp ki kd z).2 = ki • (A.toEuclideanLin z.1 - b) := by rfl

/-- When `f` is differentiable at `z.1`, the Riemannian saddle-point vector field of
`affineEqConstrainedProblem f A b` coincides with `affinePIDSaddleVectorField f A b kp ki kd z`. -/
theorem riemannianSaddleVectorField_affineEqConstrainedProblem {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (kp ki kd : ℝ)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} (hf : DifferentiableAt ℝ f z.1) :
    (affineEqConstrainedProblem f A b).riemannianSaddleVectorField kp ki kd z =
      affinePIDSaddleVectorField f A b kp ki kd z := by
  ext1
  · rw [EqConstrainedProblem.riemannianSaddleVectorField_fst,
      EqConstrainedProblem.gradient_augLagrangian_fst _ kp z.2 hf
        (differentiable_affineConstraint A b z.1),
      pidMetric_affineEqConstrainedProblem_h, jacobian_affineEqConstrainedProblem_h,
      affineEqConstrainedProblem_f, affineEqConstrainedProblem_h_apply,
      affinePIDSaddleVectorField_fst]
  · rw [EqConstrainedProblem.riemannianSaddleVectorField_snd,
      affineEqConstrainedProblem_h_apply, affinePIDSaddleVectorField_snd]

/-- For `0 ≤ kd` and differentiable `f`, `(x, xi, t ↦ A x(t) - b)` is a PID-SPF trajectory of
`affineEqConstrainedProblem f A b` iff `s ↦ (x s, xi s)` solves `affinePIDSaddleVectorField`. -/
theorem isPIDSPFTrajectory_affineEqConstrainedProblem_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (kp ki : ℝ) {kd : ℝ}
    (hkd : 0 ≤ kd) (hf : Differentiable ℝ f) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (xi : ℝ → EuclideanSpace ℝ (Fin m)) :
    (affineEqConstrainedProblem f A b).IsPIDSPFTrajectory kp ki kd x xi
        (fun t ↦ A.toEuclideanLin (x t) - b) ↔
      ∀ t, HasDerivAt (fun s ↦ (x s, xi s))
        (affinePIDSaddleVectorField f A b kp ki kd (x t, xi t)) t := by
  have hh := differentiable_affineConstraint A b
  have hiff := (affineEqConstrainedProblem f A b).isPIDSPFTrajectory_iff_riemannianSaddle
    (x := x) (xi := xi) kp ki hkd (fun t ↦ hf (x t)) (fun t ↦ hh (x t))
  change (affineEqConstrainedProblem f A b).IsPIDSPFTrajectory kp ki kd x xi
      (fun t ↦ (affineEqConstrainedProblem f A b).h (x t)) ↔ _
  rw [hiff]
  simp only [fun t ↦ riemannianSaddleVectorField_affineEqConstrainedProblem
    (z := (x t, xi t)) A b kp ki kd (hf (x t))]
  refine ⟨fun ⟨hx, hxi⟩ t ↦ (((hx t).hasFDerivAt.prodMk (hxi t).hasFDerivAt).hasDerivAt
    ).congr_deriv (by ext1 <;> simp), fun hz ↦ ⟨fun t ↦ ?_, fun t ↦ ?_⟩⟩
  · exact (hasFDerivAt_fst.comp_hasDerivAt t (hz t)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  · exact (hasFDerivAt_snd.comp_hasDerivAt t (hz t)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)

end AffineProblem

/-! ### 2. Block Lyapunov Matrix, Weighted Space Equivalence, and Quadratic Energy -/

section LyapunovAndWeightedSpace

variable {n m : ℕ}

/-- Unconditional cross-coupling parameter $\alpha_{\mathrm{sharp}}$. -/
def affinePIDAlphaSharp (ρ L aMin aMax kp ki kd : ℝ) : ℝ :=
  saddleAlpha (1 + kd * aMin) ρ (L + kp * aMax) aMax ki⁻¹

/-- Definitional expansion of `Papers.arxiv_2604_09252.affinePIDAlphaSharp`. -/
lemma affinePIDAlphaSharp_def (ρ L aMin aMax kp ki kd : ℝ) : affinePIDAlphaSharp ρ L aMin aMax kp
    ki kd = saddleAlpha (1 + kd * aMin) ρ (L + kp * aMax) aMax ki⁻¹ := by rfl

/-- Explicit minimum formula for `Papers.arxiv_2604_09252.affinePIDAlphaSharp`. -/
@[simp, grind =] lemma affinePIDAlphaSharp_apply (ρ L aMin aMax kp ki kd : ℝ) :
    affinePIDAlphaSharp ρ L aMin aMax kp ki kd =
      (1 / 2) * min ((1 + kd * aMin) / (L + kp * aMax)) (ki⁻¹ * (ρ / aMax)) := by
  rw [affinePIDAlphaSharp_def, saddleAlpha_apply]

/-- Unconditional contraction rate $c_{\mathrm{sharp}}$. -/
def affinePIDRateSharp (ρ L aMin aMax kp ki kd : ℝ) : ℝ :=
  saddleRate (1 + kd * aMin) (1 + kd * aMax) ρ (L + kp * aMax) aMin aMax ki⁻¹

/-- Definitional expansion of `Papers.arxiv_2604_09252.affinePIDRateSharp`. -/
lemma affinePIDRateSharp_def (ρ L aMin aMax kp ki kd : ℝ) : affinePIDRateSharp ρ L aMin aMax kp ki
    kd = saddleRate (1 + kd * aMin) (1 + kd * aMax) ρ (L + kp * aMax) aMin aMax ki⁻¹ := by rfl

/-- Explicit formula for `affinePIDRateSharp` simplifying `(ki⁻¹)⁻¹ = ki`. -/
@[simp, grind =] lemma affinePIDRateSharp_apply (ρ L aMin aMax kp ki kd : ℝ) :
    affinePIDRateSharp ρ L aMin aMax kp ki kd =
      (1 / 2) * affinePIDAlphaSharp ρ L aMin aMax kp ki kd * ki * (aMin / (1 + kd * aMax)) := by
  rw [affinePIDRateSharp_def, saddleRate_apply, inv_inv, ← affinePIDAlphaSharp_def]

/-- Paper cross-coupling parameter $\alpha_{\mathrm{paper}}$ with shift $k_p a_{\min}$. -/
def affinePIDAlphaPaper (ρ L aMin aMax kp ki kd : ℝ) : ℝ :=
  saddleAlpha (1 + kd * aMin) (ρ + kp * aMin) (L + kp * aMax) aMax ki⁻¹

/-- Definitional expansion of `Papers.arxiv_2604_09252.affinePIDAlphaPaper`. -/
lemma affinePIDAlphaPaper_def (ρ L aMin aMax kp ki kd : ℝ) : affinePIDAlphaPaper ρ L aMin aMax kp
    ki kd = saddleAlpha (1 + kd * aMin) (ρ + kp * aMin) (L + kp * aMax) aMax ki⁻¹ := by rfl

/-- Explicit minimum formula for `Papers.arxiv_2604_09252.affinePIDAlphaPaper`. -/
@[simp, grind =] lemma affinePIDAlphaPaper_apply (ρ L aMin aMax kp ki kd : ℝ) :
    affinePIDAlphaPaper ρ L aMin aMax kp ki kd =
      (1 / 2) * min ((1 + kd * aMin) / (L + kp * aMax)) (ki⁻¹ * ((ρ + kp * aMin) / aMax)) := by
  rw [affinePIDAlphaPaper_def, saddleAlpha_apply]

/-- Paper contraction rate $c_{\mathrm{paper}}$. -/
def affinePIDRatePaper (ρ L aMin aMax kp ki kd : ℝ) : ℝ :=
  saddleRate (1 + kd * aMin) (1 + kd * aMax) (ρ + kp * aMin) (L + kp * aMax) aMin aMax ki⁻¹

/-- Definitional expansion of `Papers.arxiv_2604_09252.affinePIDRatePaper`. -/
lemma affinePIDRatePaper_def (ρ L aMin aMax kp ki kd : ℝ) :
    affinePIDRatePaper ρ L aMin aMax kp ki kd =
      saddleRate (1 + kd * aMin) (1 + kd * aMax) (ρ + kp * aMin) (L + kp * aMax) aMin aMax ki⁻¹ :=
  by rfl

/-- Explicit formula for `affinePIDRatePaper` simplifying `(ki⁻¹)⁻¹ = ki`. -/
@[simp, grind =] lemma affinePIDRatePaper_apply (ρ L aMin aMax kp ki kd : ℝ) :
    affinePIDRatePaper ρ L aMin aMax kp ki kd =
      (1 / 2) * affinePIDAlphaPaper ρ L aMin aMax kp ki kd * ki * (aMin / (1 + kd * aMax)) := by
  rw [affinePIDRatePaper_def, saddleRate_apply, inv_inv, ← affinePIDAlphaPaper_def]

/-- Symmetric block Lyapunov weight matrix for the affine-constrained PID saddle-point flow. -/
def affinePIDLyapunovMatrix (A : Matrix (Fin m) (Fin n) ℝ) (α ki kd : ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := saddleLyapunovMatrix (1 + kd • (Aᵀ * A)) A α ki⁻¹

/-- Definitional expansion of `Papers.arxiv_2604_09252.affinePIDLyapunovMatrix`. -/
lemma affinePIDLyapunovMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) (α ki kd : ℝ) :
    affinePIDLyapunovMatrix A α ki kd = saddleLyapunovMatrix (1 + kd • (Aᵀ * A)) A α ki⁻¹ := by rfl

/-- Upper-left block of `Papers.arxiv_2604_09252.affinePIDLyapunovMatrix`. -/
@[simp, grind =] lemma affinePIDLyapunovMatrix_toBlocks₁₁ (A : Matrix (Fin m) (Fin n) ℝ)
    (α ki kd : ℝ) : (affinePIDLyapunovMatrix A α ki kd).toBlocks₁₁ = 1 + kd • (Aᵀ * A) := by
  rw [affinePIDLyapunovMatrix_def, saddleLyapunovMatrix_toBlocks₁₁]

/-- Upper-right block of `Papers.arxiv_2604_09252.affinePIDLyapunovMatrix`. -/
@[simp, grind =] lemma affinePIDLyapunovMatrix_toBlocks₁₂ (A : Matrix (Fin m) (Fin n) ℝ)
    (α ki kd : ℝ) : (affinePIDLyapunovMatrix A α ki kd).toBlocks₁₂ = α • Aᵀ := by
  rw [affinePIDLyapunovMatrix_def, saddleLyapunovMatrix_toBlocks₁₂]

/-- Lower-left block of `Papers.arxiv_2604_09252.affinePIDLyapunovMatrix`. -/
@[simp, grind =] lemma affinePIDLyapunovMatrix_toBlocks₂₁ (A : Matrix (Fin m) (Fin n) ℝ)
    (α ki kd : ℝ) : (affinePIDLyapunovMatrix A α ki kd).toBlocks₂₁ = α • A := by
  rw [affinePIDLyapunovMatrix_def, saddleLyapunovMatrix_toBlocks₂₁]

/-- Lower-right block of `Papers.arxiv_2604_09252.affinePIDLyapunovMatrix`. -/
@[simp, grind =] lemma affinePIDLyapunovMatrix_toBlocks₂₂ (A : Matrix (Fin m) (Fin n) ℝ)
    (α ki kd : ℝ) : (affinePIDLyapunovMatrix A α ki kd).toBlocks₂₂ = ki⁻¹ • 1 := by
  rw [affinePIDLyapunovMatrix_def, saddleLyapunovMatrix_toBlocks₂₂]

/-- `Papers.arxiv_2604_09252.affinePIDLyapunovMatrix A α ki kd` is symmetric for all parameters. -/
theorem isSymm_affinePIDLyapunovMatrix (A : Matrix (Fin m) (Fin n) ℝ) (α ki kd : ℝ) :
    (affinePIDLyapunovMatrix A α ki kd).IsSymm :=
  affinePIDLyapunovMatrix_def A α ki kd ▸ isSymm_saddleLyapunovMatrix
    (by rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose]) A α ki⁻¹

private def primalDualToWeightedLinearEquiv (P : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ] Matrix.WeightedEuclidean P where
  toFun z := Matrix.toWeightedEuclidean (Sum.elim z.1.ofLp z.2.ofLp)
  invFun w := (WithLp.toLp 2 (fun i ↦ Matrix.ofWeightedEuclidean w (Sum.inl i)),
    WithLp.toLp 2 (fun j ↦ Matrix.ofWeightedEuclidean w (Sum.inr j)))
  map_add' _ _ := by rw [Matrix.weightedEuclidean_ext_iff]; ext (i | j) <;> simp
  map_smul' _ _ := by rw [Matrix.weightedEuclidean_ext_iff]; ext (i | j) <;> simp
  left_inv _ := by ext i <;> simp
  right_inv _ := by rw [Matrix.weightedEuclidean_ext_iff]; ext (i | j) <;> simp

/-- Continuous `ℝ`-linear equivalence between
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)` and `Matrix.WeightedEuclidean P`. -/
def primalDualToWeighted (P : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) [Fact P.PosDef] :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] Matrix.WeightedEuclidean P :=
  (primalDualToWeightedLinearEquiv P).toContinuousLinearEquiv

/-- Definitional expansion of `Papers.arxiv_2604_09252.primalDualToWeighted` on points. -/
lemma primalDualToWeighted_def (P : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) [Fact P.PosDef]
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    primalDualToWeighted P z = Matrix.toWeightedEuclidean (Sum.elim z.1.ofLp z.2.ofLp) := by rfl

/-- Underlying partitioned coordinate tuple of `primalDualToWeighted P z`. -/
@[simp, grind =] lemma ofWeightedEuclidean_primalDualToWeighted
    (P : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) [Fact P.PosDef]
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    Matrix.ofWeightedEuclidean (primalDualToWeighted P z) = Sum.elim z.1.ofLp z.2.ofLp := by
  rw [primalDualToWeighted_def, Matrix.ofWeightedEuclidean_toWeightedEuclidean]

/-- Primal component of `(primalDualToWeighted P).symm w`. -/
@[simp, grind =] lemma primalDualToWeighted_symm_fst
    (P : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) [Fact P.PosDef]
    (w : Matrix.WeightedEuclidean P) : ((primalDualToWeighted P).symm w).1 =
      WithLp.toLp 2 (fun i ↦ Matrix.ofWeightedEuclidean w (Sum.inl i)) := by rfl

/-- Dual component of `(primalDualToWeighted P).symm w`. -/
@[simp, grind =] lemma primalDualToWeighted_symm_snd
    (P : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) [Fact P.PosDef]
    (w : Matrix.WeightedEuclidean P) : ((primalDualToWeighted P).symm w).2 =
      WithLp.toLp 2 (fun j ↦ Matrix.ofWeightedEuclidean w (Sum.inr j)) := by rfl

/-- Conjugation of `affinePIDSaddleVectorField` onto `Matrix.WeightedEuclidean P`. -/
def affinePIDSaddleWeightedField (P : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) [Fact P.PosDef]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (kp ki kd : ℝ) :
    Matrix.WeightedEuclidean P → Matrix.WeightedEuclidean P :=
  fun w ↦ primalDualToWeighted P
    (affinePIDSaddleVectorField f A b kp ki kd ((primalDualToWeighted P).symm w))

/-- Definitional expansion of `Papers.arxiv_2604_09252.affinePIDSaddleWeightedField`. -/
lemma affinePIDSaddleWeightedField_def (P : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)
    [Fact P.PosDef] (f : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (kp ki kd : ℝ) :
    affinePIDSaddleWeightedField P f A b kp ki kd = fun w ↦ primalDualToWeighted P
      (affinePIDSaddleVectorField f A b kp ki kd ((primalDualToWeighted P).symm w)) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2604_09252.affinePIDSaddleWeightedField`. -/
@[simp, grind =] lemma affinePIDSaddleWeightedField_apply
    (P : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) [Fact P.PosDef]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (kp ki kd : ℝ) (w : Matrix.WeightedEuclidean P) :
    affinePIDSaddleWeightedField P f A b kp ki kd w = primalDualToWeighted P
      (affinePIDSaddleVectorField f A b kp ki kd ((primalDualToWeighted P).symm w)) := by rfl

/-- Quadratic Lyapunov energy centered at `zStar`. -/
def affinePIDLyapunovFunction (A : Matrix (Fin m) (Fin n) ℝ) (α ki kd : ℝ)
    (zStar z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  Sum.elim (z.1 - zStar.1).ofLp (z.2 - zStar.2).ofLp ⬝ᵥ
    (affinePIDLyapunovMatrix A α ki kd *ᵥ Sum.elim (z.1 - zStar.1).ofLp (z.2 - zStar.2).ofLp)

/-- Definitional expansion of `Papers.arxiv_2604_09252.affinePIDLyapunovFunction`. -/
lemma affinePIDLyapunovFunction_def (A : Matrix (Fin m) (Fin n) ℝ) (α ki kd : ℝ)
    (zStar z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    affinePIDLyapunovFunction A α ki kd zStar z =
      Sum.elim (z.1 - zStar.1).ofLp (z.2 - zStar.2).ofLp ⬝ᵥ (affinePIDLyapunovMatrix A α ki kd *ᵥ
        Sum.elim (z.1 - zStar.1).ofLp (z.2 - zStar.2).ofLp) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2604_09252.affinePIDLyapunovFunction`. -/
@[simp, grind =] lemma affinePIDLyapunovFunction_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (α ki kd : ℝ) (zStar z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    affinePIDLyapunovFunction A α ki kd zStar z =
      Sum.elim (z.1 - zStar.1).ofLp (z.2 - zStar.2).ofLp ⬝ᵥ (affinePIDLyapunovMatrix A α ki kd *ᵥ
        Sum.elim (z.1 - zStar.1).ofLp (z.2 - zStar.2).ofLp) := by rfl

/-- When `P = affinePIDLyapunovMatrix A α ki kd` is positive definite, the quadratic Lyapunov
energy equals `‖primalDualToWeighted P (z - zStar)‖ ^ 2`. -/
theorem affinePIDLyapunovFunction_eq_norm_sq (A : Matrix (Fin m) (Fin n) ℝ) (α ki kd : ℝ)
    [Fact (affinePIDLyapunovMatrix A α ki kd).PosDef]
    (zStar z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    affinePIDLyapunovFunction A α ki kd zStar z =
      ‖primalDualToWeighted (affinePIDLyapunovMatrix A α ki kd) (z - zStar)‖ ^ 2 := by
  rw [Matrix.norm_sq_weightedEuclidean_apply, ofWeightedEuclidean_primalDualToWeighted,
    Prod.fst_sub, Prod.snd_sub, affinePIDLyapunovFunction_def]

/-- Three-term quadratic expansion of `Papers.arxiv_2604_09252.affinePIDLyapunovFunction`:
$V(x, \xi) = \delta x^\top (I_n + k_d A^\top A) \delta x + 2 \alpha \delta x^\top A^\top \delta \xi
+ k_i^{-1} \|\delta \xi\|_2^2$. -/
theorem affinePIDLyapunovFunction_eq_quadratic (A : Matrix (Fin m) (Fin n) ℝ) (α ki kd : ℝ)
    (zStar z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    affinePIDLyapunovFunction A α ki kd zStar z =
      (z.1 - zStar.1).ofLp ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) + kd • (Aᵀ * A)) *ᵥ
          (z.1 - zStar.1).ofLp) +
        2 * α * ((z.1 - zStar.1).ofLp ⬝ᵥ (Aᵀ *ᵥ (z.2 - zStar.2).ofLp)) +
        ki⁻¹ * ‖z.2 - zStar.2‖ ^ 2 := by
  rw [affinePIDLyapunovFunction_def, affinePIDLyapunovMatrix_def,
    dotProduct_saddleLyapunovMatrix_mulVec (1 + kd • (Aᵀ * A)), EuclideanSpace.norm_sq_eq,
    dotProduct]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

end LyapunovAndWeightedSpace

/-! ### 3. Rademacher Hessian Symmetry, Loewner Bounds, Lipschitzness, and Jacobian -/

section HessianAndJacobian

variable {n m : ℕ}

/-- Hessian matrix $\nabla^2 f(x) := J_{\nabla f}(x) \in \mathbb{R}^{n \times n}$ of `f` at `x`. -/
def hessianMatrix (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := jacobian (gradient f) x

/-- Definitional expansion of `Papers.arxiv_2604_09252.hessianMatrix`. -/
lemma hessianMatrix_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix f x = jacobian (gradient f) x := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2604_09252.hessianMatrix`. -/
@[simp, grind =] lemma hessianMatrix_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix f x i j = (fderiv ℝ (gradient f) x (EuclideanSpace.single j 1)).ofLp i := by
  rw [hessianMatrix_def, jacobian_apply]

/-- Applying `(hessianMatrix f x).toEuclideanLin` recovers `fderiv ℝ (gradient f) x`. -/
@[simp, grind =] theorem toEuclideanLin_hessianMatrix_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    (hessianMatrix f x).toEuclideanLin v = fderiv ℝ (gradient f) x v := by
  rw [hessianMatrix_def, toEuclideanLin_jacobian_apply]

private lemma norm_single_one_le (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ k : Fin n, ‖(EuclideanSpace.single i (1 : ℝ)).ofLp k‖ ^ 2) = 1 := by simp
  rw [hsum, Real.sqrt_one]

private lemma tendsto_second_diff_hessian {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : Differentiable ℝ f)
    (hg : DifferentiableAt ℝ (gradient f) x) (i j : Fin n) :
    Tendsto (fun t : ℝ ↦
        (f (x + t • EuclideanSpace.single i 1 + t • EuclideanSpace.single j 1) -
          f (x + t • EuclideanSpace.single i 1) -
          f (x + t • EuclideanSpace.single j 1) + f x) / t ^ 2)
      (𝓝[>] 0)
      (𝓝 ⟪fderiv ℝ (gradient f) x (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ) := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ EuclideanSpace.single k 1
  let L := fderiv ℝ (gradient f) x
  let r := fun y ↦ gradient f y - gradient f x - L (y - x)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp ((hasFDerivAt_iff_isLittleO.mp hg.hasFDerivAt).bound hε4)
  have hmem : Ioo (0 : ℝ) (δ / 2) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio (δ / 2), isOpen_Iio, half_pos hδ_pos, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  filter_upwards [hmem] with t ⟨ht_pos, ht_lt⟩
  let φ : ℝ → ℝ := fun s ↦ f (x + (s * t) • e i + t • e j) - f (x + (s * t) • e i)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ
      ⟪gradient f (x + (s * t) • e i + t • e j) - gradient f (x + (s * t) • e i), t • e i⟫_ℝ s :=
    fun s ↦ by
      have hmul : HasDerivAt (fun u : ℝ ↦ u * t) t s := by simpa using (hasDerivAt_id s).mul_const t
      have hγ₂ : HasDerivAt (fun u : ℝ ↦ x + (u * t) • e i) (t • e i) s := by
        simpa using (hmul.smul_const (e i)).const_add x
      have hγ₁ : HasDerivAt (fun u : ℝ ↦ x + (u * t) • e i + t • e j) (t • e i) s := by
        simpa using hγ₂.add_const (t • e j)
      have hf₁ := (hasGradientAt_iff_hasFDerivAt.mp
        (hf (x + (s * t) • e i + t • e j)).hasGradientAt).comp_hasDerivAt s hγ₁
      have hf₂ := (hasGradientAt_iff_hasFDerivAt.mp
        (hf (x + (s * t) • e i)).hasGradientAt).comp_hasDerivAt s hγ₂
      rw [inner_sub_left]
      exact (hf₁.sub hf₂).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun s ↦ ⟪gradient f (x + (s * t) • e i + t • e j) - gradient f (x + (s * t) • e i), t • e i⟫_ℝ)
    zero_lt_one (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hφ_deriv s)
  let y₁ := x + (θ * t) • e i + t • e j
  let y₂ := x + (θ * t) • e i
  have hquot : (f (x + t • e i + t • e j) - f (x + t • e i) - f (x + t • e j) + f x) / t ^ 2 -
      ⟪L (e j), e i⟫_ℝ = t⁻¹ * ⟪r y₁ - r y₂, e i⟫_ℝ := by
    have h1 : ⟪gradient f y₁ - gradient f y₂, t • e i⟫_ℝ =
        f (x + t • e i + t • e j) - f (x + t • e i) - f (x + t • e j) + f x := by
      have hΔ : φ 1 - φ 0 =
          f (x + t • e i + t • e j) - f (x + t • e i) - f (x + t • e j) + f x := by
        simp only [φ, one_mul, zero_mul, zero_smul, add_zero]; ring
      rw [← hΔ]; simpa [y₁, y₂] using hslope
    have hgrad_sub : gradient f y₁ - gradient f y₂ = t • L (e j) + (r y₁ - r y₂) := by
      have hy_diff : L (y₁ - x) - L (y₂ - x) = t • L (e j) := by
        rw [← map_sub, show (y₁ - x) - (y₂ - x) = t • e j by dsimp [y₁, y₂]; abel, map_smul]
      dsimp only [r]; rw [← hy_diff]; abel
    rw [← h1, hgrad_sub, inner_smul_right, inner_add_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]; field_simp [ht_pos.ne']; ring
  have hy₂_norm : ‖y₂ - x‖ ≤ t := by
    calc ‖y₂ - x‖ = (θ * t) * ‖e i‖ := by
          rw [show y₂ - x = (θ * t) • e i by dsimp [y₂]; abel, norm_smul,
            Real.norm_of_nonneg (mul_nonneg hθ0.le ht_pos.le)]
      _ ≤ (1 * t) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hθ1.le ht_pos.le)
          (norm_single_one_le i) (norm_nonneg _) (by positivity)
      _ = t := by ring
  have hy₁_norm : ‖y₁ - x‖ ≤ 2 * t := by
    rw [show y₁ - x = (y₂ - x) + t • e j by dsimp [y₁, y₂]; abel]
    have hte : ‖t • e j‖ ≤ t := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact mul_le_of_le_one_right ht_pos.le (norm_single_one_le j)
    linarith [norm_add_le (y₂ - x) (t • e j)]
  have hr₂ : ‖r y₂‖ ≤ (ε / 4) * t :=
    (hδ (by rw [dist_eq_norm]; linarith)).trans (mul_le_mul_of_nonneg_left hy₂_norm hε4.le)
  have hr₁ : ‖r y₁‖ ≤ (ε / 2) * t :=
    (hδ (by rw [dist_eq_norm]; linarith)).trans
      ((mul_le_mul_of_nonneg_left hy₁_norm hε4.le).trans_eq (by ring))
  rw [Real.dist_eq, hquot, abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
  have hin : |⟪r y₁ - r y₂, e i⟫_ℝ| ≤ (3 * ε / 4) * t :=
    (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul (norm_sub_le _ _) (norm_single_one_le i) (norm_nonneg _) (by positivity)).trans
        (by linarith)
  calc t⁻¹ * |⟪r y₁ - r y₂, e i⟫_ℝ|
      ≤ t⁻¹ * ((3 * ε / 4) * t) := mul_le_mul_of_nonneg_left hin (inv_pos.mpr ht_pos).le
    _ = 3 * ε / 4 := by field_simp [ht_pos.ne']
    _ < ε := by linarith

/-- **Pointwise Rademacher Hessian symmetry (without $C^2$ regularity)**: if `f` is differentiable
everywhere and `gradient f` is differentiable at `x`, then `hessianMatrix f x` is symmetric. -/
theorem isSymm_hessianMatrix {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : Differentiable ℝ f) (hg : DifferentiableAt ℝ (gradient f) x) :
    (hessianMatrix f x).IsSymm := by
  have hsingle : ∀ (w : EuclideanSpace ℝ (Fin n)) (k : Fin n),
      ⟪w, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = w.ofLp k := fun w k ↦ by simp [PiLp.inner_apply]
  ext i j
  rw [Matrix.transpose_apply, hessianMatrix_apply, hessianMatrix_apply, ← hsingle _ j,
    ← hsingle _ i]
  have hsymm : (fun t : ℝ ↦
        (f (x + t • EuclideanSpace.single j 1 + t • EuclideanSpace.single i 1) -
          f (x + t • EuclideanSpace.single j 1) -
          f (x + t • EuclideanSpace.single i 1) + f x) / t ^ 2) =
      (fun t : ℝ ↦
        (f (x + t • EuclideanSpace.single i 1 + t • EuclideanSpace.single j 1) -
          f (x + t • EuclideanSpace.single i 1) -
          f (x + t • EuclideanSpace.single j 1) + f x) / t ^ 2) := by
    ext t
    rw [show x + t • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) +
        t • EuclideanSpace.single i 1 =
      x + t • EuclideanSpace.single i 1 + t • EuclideanSpace.single j 1 by abel]
    ring
  exact tendsto_nhds_unique (hsymm ▸ tendsto_second_diff_hessian hf hg j i)
    (tendsto_second_diff_hessian hf hg i j)

/-- **Pointwise Rademacher Loewner bounds on the Hessian**: if `f` is $\rho$-strongly convex on
`Set.univ`, differentiable everywhere with $L$-Lipschitz gradient, and `gradient f` is
differentiable at `x`, then $\rho I_n \preceq \nabla^2 f(x) \preceq L I_n$. -/
theorem hessianMatrix_bounds {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ L : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf_sc : StrongConvexOn Set.univ ρ f)
    (hf_diff : Differentiable ℝ f) (hf_lip : ∀ u v, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hg : DifferentiableAt ℝ (gradient f) x) :
    ρ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMatrix f x ∧
      hessianMatrix f x ≤ L • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hsymm := isSymm_hessianMatrix hf_diff hg
  have hray : ∀ w : EuclideanSpace ℝ (Fin n),
      ρ * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (gradient f) x w, w⟫_ℝ ∧
        ⟪fderiv ℝ (gradient f) x w, w⟫_ℝ ≤ L * ‖w‖ ^ 2 := fun w ↦ by
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    have h0 : x + (0 : ℝ) • w = x := by simp
    have hg0 : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) x) (x + (0 : ℝ) • w) :=
      h0.symm ▸ hg.hasFDerivAt
    have hgd := hg0.comp_hasDerivAt 0 hpath
    have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ • (gradient f (x + t • w) - gradient f x))
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ (gradient f) x w)) := by
      have hne := (hasDerivAt_iff_tendsto_slope_zero.mp hgd).mono_left
        (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ht.ne')
      simpa only [Function.comp_apply, zero_add, h0] using hne
    have hlow : ρ * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (gradient f) x w, w⟫_ℝ := by
      refine ge_of_tendsto (hsl.inner tendsto_const_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf_sc
        (fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff z).hasGradientAt) (x + t • w) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
        inner_smul_right] at hmono
      rw [inner_smul_left]; simp only [starRingEnd_apply, star_trivial]
      calc ρ * ‖w‖ ^ 2 = (t ^ 2)⁻¹ * (ρ * (t ^ 2 * ‖w‖ ^ 2)) := by field_simp [ht.ne']
        _ ≤ (t ^ 2)⁻¹ * (t * ⟪gradient f (x + t • w) - gradient f x, w⟫_ℝ) :=
            mul_le_mul_of_nonneg_left hmono (inv_pos.mpr (sq_pos_of_pos ht)).le
        _ = t⁻¹ * ⟪gradient f (x + t • w) - gradient f x, w⟫_ℝ := by field_simp [ht.ne']
    have hnorm_up : ‖fderiv ℝ (gradient f) x w‖ ≤ L * ‖w‖ := by
      refine le_of_tendsto hsl.norm ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le]
      have hlip := hf_lip (x + t • w) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hlip
      calc t⁻¹ * ‖gradient f (x + t • w) - gradient f x‖
          ≤ t⁻¹ * (L * (t * ‖w‖)) := mul_le_mul_of_nonneg_left hlip (inv_pos.mpr ht).le
        _ = L * ‖w‖ := by field_simp [ht.ne']
    exact ⟨hlow, (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hnorm_up (norm_nonneg w)).trans_eq (by ring))⟩
  have hquad_eq : ∀ v : Fin n → ℝ,
      v ⬝ᵥ (hessianMatrix f x *ᵥ v) =
        ⟪fderiv ℝ (gradient f) x (WithLp.toLp 2 v), WithLp.toLp 2 v⟫_ℝ ∧
      v ⬝ᵥ v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 := fun v ↦ by
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hw : hessianMatrix f x *ᵥ v = (fderiv ℝ (gradient f) x w).ofLp := by
      simpa [w, Matrix.toLpLin_apply] using
        congrArg WithLp.ofLp (toEuclideanLin_hessianMatrix_apply f x w)
    refine ⟨?_, ?_⟩
    · dsimp only [w] at hw ⊢
      rw [hw, PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply]
    · rw [EuclideanSpace.norm_sq_eq, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  have hpsd : ∀ (Q : Matrix (Fin n) (Fin n) ℝ), Q.IsSymm →
      (∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (Q *ᵥ v)) → Q.PosSemidef := fun Q hQ hnn ↦
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hQ.eq])
      (fun v ↦ by simpa only [star_trivial] using hnn v)
  refine ⟨Matrix.le_iff.mpr (hpsd _ (hsymm.sub (Matrix.isSymm_one.smul ρ)) fun v ↦ ?_),
    Matrix.le_iff.mpr (hpsd _ ((Matrix.isSymm_one.smul L).sub hsymm) fun v ↦ ?_)⟩ <;>
  · obtain ⟨h1, h2⟩ := hquad_eq v
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, h1, h2, sub_nonneg]
    first | exact (hray (WithLp.toLp 2 v)).1 | exact (hray (WithLp.toLp 2 v)).2

private def affinePrimalGradCLM (A : Matrix (Fin m) (Fin n) ℝ) (kd : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (-(1 + kd • (Aᵀ * A))⁻¹.toEuclideanLin.toContinuousLinearMap).prod 0

private def affineLinearSaddleCLM (A : Matrix (Fin m) (Fin n) ℝ) (kp ki kd : ℝ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  let M_inv := (1 + kd • (Aᵀ * A))⁻¹.toEuclideanLin.toContinuousLinearMap
  let LA := A.toEuclideanLin.toContinuousLinearMap
  let LAt := Aᵀ.toEuclideanLin.toContinuousLinearMap
  let p₁ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
  let p₂ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
  ((-M_inv).comp (LAt.comp p₂ + kp • (LAt.comp (LA.comp p₁)))).prod (ki • (LA.comp p₁))

private lemma affinePIDSaddleVectorField_eq_decomp (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (kp ki kd : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    affinePIDSaddleVectorField f A b kp ki kd z =
      affinePrimalGradCLM A kd (gradient f z.1) + affineLinearSaddleCLM A kp ki kd z +
        (kp • (1 + kd • (Aᵀ * A))⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin b), -(ki • b)) := by
  ext1
  · simp only [affinePIDSaddleVectorField_fst, affinePrimalGradCLM, affineLinearSaddleCLM,
      Prod.fst_add, ContinuousLinearMap.prod_apply, neg_apply, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      LinearMap.coe_toContinuousLinearMap', map_add, map_sub, map_smul, smul_sub, smul_neg,
      neg_add_rev, neg_sub]
    abel
  · simp only [affinePIDSaddleVectorField_snd, affinePrimalGradCLM, affineLinearSaddleCLM,
      Prod.snd_add, ContinuousLinearMap.prod_apply, zero_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      LinearMap.coe_toContinuousLinearMap', smul_sub, zero_add]
    abel

/-- If `0 ≤ L` and `gradient f` is globally `L`-Lipschitz, then
`affinePIDSaddleWeightedField P f A b kp ki kd` is globally Lipschitz. -/
theorem exists_lipschitzWith_affinePIDSaddleWeightedField
    (P : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) [Fact P.PosDef]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (kp ki kd : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ u v, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) :
    ∃ K : ℝ≥0, LipschitzWith K (affinePIDSaddleWeightedField P f A b kp ki kd) := by
  have hg_lip : LipschitzWith L.toNNReal (gradient f) := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL]; exact hf_lip u v
  have hp₁ := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m))).lipschitzWith
  obtain ⟨K₀, hsum⟩ : ∃ K₀ : ℝ≥0, LipschitzWith K₀
      (fun z ↦ (affinePrimalGradCLM A kd (gradient f z.1) + affineLinearSaddleCLM A kp ki kd z) +
        (kp • (1 + kd • (Aᵀ * A))⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin b), -(ki • b))) :=
    ⟨_, (((affinePrimalGradCLM A kd).lipschitzWith.comp (hg_lip.comp hp₁)).add
      (affineLinearSaddleCLM A kp ki kd).lipschitzWith).add (LipschitzWith.const _)⟩
  have heq : affinePIDSaddleVectorField f A b kp ki kd = _ :=
    funext fun z ↦ affinePIDSaddleVectorField_eq_decomp f A b kp ki kd z
  rw [← heq] at hsum
  exact ⟨_, (primalDualToWeighted P).toContinuousLinearMap.lipschitzWith.comp
    (hsum.comp (primalDualToWeighted P).symm.toContinuousLinearMap.lipschitzWith)⟩

private lemma conj_differentiableAt_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (V : E → E) (w : F) :
    DifferentiableAt ℝ (fun u ↦ e (V (e.symm u))) w ↔ DifferentiableAt ℝ V (e.symm w) := by
  refine ⟨fun hw ↦ ?_, fun hz ↦ ?_⟩
  · have h0 : DifferentiableAt ℝ (fun u ↦ e.symm (e (V (e.symm u)))) (e (e.symm w)) := by
      rw [e.apply_symm_apply]
      exact (e.symm.toContinuousLinearMap.differentiableAt (x := _)).comp w hw
    have h1 := h0.comp (e.symm w) (e.toContinuousLinearMap.differentiableAt (x := e.symm w))
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by simp)
  · have h1 := hz.comp w (e.symm.toContinuousLinearMap.differentiableAt (x := w))
    exact (e.toContinuousLinearMap.differentiableAt (x := _)).comp w h1

/-- For `0 ≤ kd`, `affinePIDSaddleWeightedField P f A b kp ki kd` is differentiable at `w` iff
`gradient f` is differentiable at `((primalDualToWeighted P).symm w).1`. -/
theorem differentiableAt_affinePIDSaddleWeightedField_iff
    (P : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) [Fact P.PosDef]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (kp ki : ℝ) {kd : ℝ} (hkd : 0 ≤ kd)
    (w : Matrix.WeightedEuclidean P) :
    DifferentiableAt ℝ (affinePIDSaddleWeightedField P f A b kp ki kd) w ↔
      DifferentiableAt ℝ (gradient f) ((primalDualToWeighted P).symm w).1 := by
  rw [affinePIDSaddleWeightedField_def, conj_differentiableAt_iff (primalDualToWeighted P) _ w]
  set z := (primalDualToWeighted P).symm w
  refine ⟨fun heuc ↦ ?_, fun hg ↦ ?_⟩
  · have hinj : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ (x, z.2)) z.1 :=
      differentiableAt_id.prodMk (differentiableAt_const z.2)
    have hc := heuc.comp z.1 hinj
    have hslice := differentiableAt_fst.comp z.1 hc
    let LM : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      -(1 + kd • (Aᵀ * A)).toEuclideanLin.toContinuousLinearMap
    have hLM : DifferentiableAt ℝ
        (fun x ↦ gradient f x +
          (Aᵀ.toEuclideanLin z.2 + kp • Aᵀ.toEuclideanLin (A.toEuclideanLin x - b))) z.1 := by
      refine ((LM.differentiableAt (x := _)).comp z.1 hslice).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ ?_)
      have hM := (pidMetric_affineEqConstrainedProblem_h f A b kd x).symm
      dsimp only [LM, Function.comp_apply]
      rw [neg_apply, LinearMap.coe_toContinuousLinearMap', affinePIDSaddleVectorField_fst,
        map_neg, neg_neg, hM, toEuclideanLin_pidMetric_inv_apply _ x _ hkd, add_assoc]
    let LA := A.toEuclideanLin.toContinuousLinearMap
    let LAt := Aᵀ.toEuclideanLin.toContinuousLinearMap
    have haff : DifferentiableAt ℝ
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          Aᵀ.toEuclideanLin z.2 + kp • Aᵀ.toEuclideanLin (A.toEuclideanLin x - b)) z.1 :=
      (differentiableAt_const _).add (((LAt.differentiableAt (x := _)).comp z.1
        ((LA.differentiableAt (x := z.1)).sub (differentiableAt_const b))).const_smul kp)
    exact (hLM.sub haff).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (add_sub_cancel_right _ _).symm)
  · have hp₁ := hg.comp z differentiableAt_fst
    have hsum := (((affinePrimalGradCLM A kd).differentiableAt (x := _)).comp z hp₁).add
      ((affineLinearSaddleCLM A kp ki kd).differentiableAt (x := z)) |>.add
      (differentiableAt_const
        (kp • (1 + kd • (Aᵀ * A))⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin b), -(ki • b)))
    exact hsum.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ affinePIDSaddleVectorField_eq_decomp f A b kp ki kd u)

/-- **Jacobian identification in $P$-weighted coordinates**: at any point `w` where `gradient f` is
differentiable at `x := ((primalDualToWeighted P).symm w).1`, `fderiv` of
`affinePIDSaddleWeightedField` equals `Matrix.toWeightedCLM P (scaledSaddleMatrix ...)`. -/
theorem fderiv_affinePIDSaddleWeightedField
    (P : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) [Fact P.PosDef]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (kp ki kd : ℝ) {w : Matrix.WeightedEuclidean P}
    (hg : DifferentiableAt ℝ (gradient f) ((primalDualToWeighted P).symm w).1) :
    let x := ((primalDualToWeighted P).symm w).1
    fderiv ℝ (affinePIDSaddleWeightedField P f A b kp ki kd) w =
      Matrix.toWeightedCLM P
        (scaledSaddleMatrix (1 + kd • (Aᵀ * A)) (hessianMatrix f x + kp • (Aᵀ * A)) A ki⁻¹) := by
  intro x
  set z := (primalDualToWeighted P).symm w
  have hp₁ := hg.hasFDerivAt.comp z hasFDerivAt_fst
  have heuc_fd : HasFDerivAt (affinePIDSaddleVectorField f A b kp ki kd)
      ((affinePrimalGradCLM A kd).comp ((fderiv ℝ (gradient f) x).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))) +
        affineLinearSaddleCLM A kp ki kd) z :=
    (((affinePrimalGradCLM A kd).hasFDerivAt.comp z hp₁).add
      (affineLinearSaddleCLM A kp ki kd).hasFDerivAt |>.add_const _).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ affinePIDSaddleVectorField_eq_decomp f A b kp ki kd u)
  have hc1 := heuc_fd.comp w (primalDualToWeighted P).symm.toContinuousLinearMap.hasFDerivAt
  have hw_fd : HasFDerivAt (affinePIDSaddleWeightedField P f A b kp ki kd) _ w :=
    (primalDualToWeighted P).toContinuousLinearMap.hasFDerivAt.comp w hc1
  rw [hw_fd.fderiv]
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [Matrix.weightedEuclidean_ext_iff, Matrix.ofWeightedEuclidean_toWeightedCLM]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ofWeightedEuclidean_primalDualToWeighted, scaledSaddleMatrix_def, inv_inv]
  set v := (primalDualToWeighted P).symm u
  have hv_eq : Matrix.ofWeightedEuclidean u = Sum.elim v.1.ofLp v.2.ofLp := by
    have h := congrArg Matrix.ofWeightedEuclidean ((primalDualToWeighted P).apply_symm_apply u)
    rw [ofWeightedEuclidean_primalDualToWeighted] at h; exact h.symm
  rw [hv_eq, Matrix.fromBlocks_mulVec]
  have hhess : (fderiv ℝ (gradient f) x v.1).ofLp = hessianMatrix f x *ᵥ v.1.ofLp := by
    simpa [Matrix.toLpLin_apply] using
      congrArg WithLp.ofLp (toEuclideanLin_hessianMatrix_apply f x v.1).symm
  ext (i | j)
  · simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, add_apply, Prod.fst_add,
      affinePrimalGradCLM, affineLinearSaddleCLM, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, neg_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', LinearMap.coe_toContinuousLinearMap', PiLp.neg_apply,
      WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.toLpLin_apply, hhess, Matrix.neg_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [Sum.elim_inr, affinePrimalGradCLM, affineLinearSaddleCLM, Matrix.toLpLin_apply,
      Matrix.smul_mulVec]

end HessianAndJacobian

/-! ### 4. Global Contraction Theorems and Counterexample for $m < n, k_p > 0$ -/

section GlobalContraction

variable {n m : ℕ}

private lemma rho_le_L_of_strongConvexOn [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ L : ℝ}
    (hf_sc : StrongConvexOn Set.univ ρ f) (hf_diff : Differentiable ℝ f)
    (hf_lip : ∀ u v, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) : ρ ≤ L := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) 1
  have he₀_norm : ‖e₀ - 0‖ = 1 := by
    rw [sub_zero, EuclideanSpace.norm_eq]
    have hsum : (∑ k : Fin n, ‖e₀.ofLp k‖ ^ 2) = 1 := by simp [e₀]
    rw [hsum, Real.sqrt_one]
  have hlow := TauCeti.mul_norm_le_norm_grad_sub_of_strongConvexOn hf_sc
    (fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff z).hasGradientAt) e₀ 0
  have hup := hf_lip e₀ 0
  rw [he₀_norm, mul_one] at hlow hup; exact hlow.trans hup

private lemma pushforward_traj_contraction {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃L[ℝ] F) {V : E → E} {K : ℝ≥0} {c : ℝ}
    (hK : LipschitzWith K (fun w ↦ e (V (e.symm w))))
    (hlog : ∀ w : F, DifferentiableAt ℝ (fun w ↦ e (V (e.symm w))) w →
      (fderiv ℝ (fun w ↦ e (V (e.symm w))) w).logNorm ≤ -c)
    {z₁ z₂ : ℝ → E} (hz₁_c : ContinuousOn z₁ (Ici 0)) (hz₂_c : ContinuousOn z₂ (Ici 0))
    (hz₁_d : ∀ t ≥ 0, HasDerivWithinAt z₁ (V (z₁ t)) (Ici t) t)
    (hz₂_d : ∀ t ≥ 0, HasDerivWithinAt z₂ (V (z₂ t)) (Ici t) t) {t : ℝ} (ht : 0 ≤ t) :
    ‖e (z₁ t - z₂ t)‖ ≤ Real.exp (-c * t) * ‖e (z₁ 0 - z₂ 0)‖ := by
  have hd₁ : ∀ s ≥ 0, HasDerivWithinAt (⇑e ∘ z₁)
      ((fun w ↦ e (V (e.symm w))) ((⇑e ∘ z₁) s)) (Ici s) s := fun s hs ↦ by
    simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using
      e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s (hz₁_d s hs)
  have hd₂ : ∀ s ≥ 0, HasDerivWithinAt (⇑e ∘ z₂)
      ((fun w ↦ e (V (e.symm w))) ((⇑e ∘ z₂) s)) (Ici s) s := fun s hs ↦ by
    simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using
      e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s (hz₂_d s hs)
  have htr := ODE.norm_sub_le_exp_mul_of_lipschitzWith_fderiv_logNorm_le
    (f := fun _ w ↦ e (V (e.symm w))) (K := fun _ ↦ K) (t₀ := 0) (c := c)
    (fun _ _ ↦ hK) (fun _ _ ↦ hlog)
    (e.continuous.comp_continuousOn hz₁_c) (e.continuous.comp_continuousOn hz₂_c) hd₁ hd₂ ht
  simpa only [Function.comp_apply, sub_zero, ← map_sub] using htr

private lemma affine_contraction_of_shift [NeZero n] [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : EuclideanSpace ℝ (Fin m)) {ρ L bMin aMin aMax kp ki kd : ℝ} (hbMin : 0 < bMin)
    (hL : 0 < L) (hf_sc : StrongConvexOn Set.univ ρ f) (hf_diff : Differentiable ℝ f)
    (hf_lip : ∀ u v, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) (haMin : 0 < aMin)
    (haMax : 0 < aMax) (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ)) (hkp : 0 ≤ kp) (hki : 0 < ki)
    (hkd : 0 ≤ kd) (hshift : (bMin - ρ) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ kp • (Aᵀ * A))
    (hP : (affinePIDLyapunovMatrix A
      (saddleAlpha (1 + kd * aMin) bMin (L + kp * aMax) aMax ki⁻¹) ki kd).PosDef) :
    (let α := saddleAlpha (1 + kd * aMin) bMin (L + kp * aMax) aMax ki⁻¹
     let c := saddleRate (1 + kd * aMin) (1 + kd * aMax) bMin (L + kp * aMax) aMin aMax ki⁻¹
     let P := affinePIDLyapunovMatrix A α ki kd
     let _ : Fact P.PosDef := ⟨hP⟩
     (∀ w, DifferentiableAt ℝ (affinePIDSaddleWeightedField P f A b kp ki kd) w →
        (fderiv ℝ (affinePIDSaddleWeightedField P f A b kp ki kd) w).logNorm ≤ -c) ∧
     (∀ z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
        ContinuousOn z₁ (Ici 0) → ContinuousOn z₂ (Ici 0) →
        (∀ t ≥ 0, HasDerivWithinAt z₁
          (affinePIDSaddleVectorField f A b kp ki kd (z₁ t)) (Ici t) t) →
        (∀ t ≥ 0, HasDerivWithinAt z₂
          (affinePIDSaddleVectorField f A b kp ki kd (z₂ t)) (Ici t) t) →
        ∀ t ≥ 0, ‖primalDualToWeighted P (z₁ t - z₂ t)‖ ≤
          Real.exp (-c * t) * ‖primalDualToWeighted P (z₁ 0 - z₂ 0)‖)) := by
  intro α c P
  let _ : Fact P.PosDef := ⟨hP⟩
  have hbMax_pos : 0 < L + kp * aMax := add_pos_of_pos_of_nonneg hL (mul_nonneg hkp haMax.le)
  have hAtA_up := transpose_mul_self_le_of_mul_transpose_le haMax.le hA_up
  have hlog : ∀ w, DifferentiableAt ℝ (affinePIDSaddleWeightedField P f A b kp ki kd) w →
      (fderiv ℝ (affinePIDSaddleWeightedField P f A b kp ki kd) w).logNorm ≤ -c := fun w hw ↦ by
    have hg := (differentiableAt_affinePIDSaddleWeightedField_iff P A b kp ki hkd w).mp hw
    obtain ⟨hH_low, hH_up⟩ := hessianMatrix_bounds hf_sc hf_diff hf_lip hg
    have hB_low : bMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        hessianMatrix f ((primalDualToWeighted P).symm w).1 + kp • (Aᵀ * A) := by
      have hsum := add_le_add hH_low hshift; rwa [← add_smul, add_sub_cancel] at hsum
    have hB_up : hessianMatrix f ((primalDualToWeighted P).symm w).1 + kp • (Aᵀ * A) ≤
        (L + kp * aMax) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [add_smul]
      exact add_le_add hH_up
        (by simpa only [smul_smul] using smul_le_smul_of_nonneg_left hAtA_up hkp)
    rw [fderiv_affinePIDSaddleWeightedField P A b kp ki kd hg, ← hP.weightedLogNorm_eq_logNorm]
    exact (weightedLogNorm_scaledSaddleMatrix_one_add_smul_le
      hkd hbMin hbMax_pos haMin haMax (inv_pos.mpr hki) hB_low hB_up hA_low hA_up).1
  obtain ⟨K, hK_lip⟩ := exists_lipschitzWith_affinePIDSaddleWeightedField P A b kp ki kd hL.le
    hf_lip
  exact ⟨hlog, fun z₁ z₂ hz₁_c hz₂_c hz₁_d hz₂_d t ht ↦
    pushforward_traj_contraction (primalDualToWeighted P) hK_lip hlog hz₁_c hz₂_c hz₁_d hz₂_d ht⟩

/-- Positive definiteness of `affinePIDLyapunovMatrix A α_sharp ki kd`. -/
theorem posDef_affinePIDLyapunovMatrix_sharp [NeZero n] [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {ρ L aMin aMax kp ki kd : ℝ} (hρ : 0 < ρ) (hf_sc : StrongConvexOn Set.univ ρ f)
    (hf_diff : Differentiable ℝ f) (hf_lip : ∀ u v, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (haMin : 0 < aMin) (haMax : 0 < aMax)
    (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ))
    (hkp : 0 ≤ kp) (hki : 0 < ki) (hkd : 0 ≤ kd) :
    (affinePIDLyapunovMatrix A (affinePIDAlphaSharp ρ L aMin aMax kp ki kd) ki kd).PosDef := by
  have hρL := rho_le_L_of_strongConvexOn hf_sc hf_diff hf_lip
  have hB_up : ρ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
      (L + kp * aMax) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.le_iff, ← sub_smul]; exact Matrix.PosSemidef.one.smul (by nlinarith)
  rw [affinePIDLyapunovMatrix_def, affinePIDAlphaSharp_def]
  exact posDef_saddleLyapunovMatrix_one_add_smul (B := ρ • (1 : Matrix (Fin n) (Fin n) ℝ))
    hkd hρ haMin haMax (inv_pos.mpr hki) le_rfl hB_up hA_low hA_up

/-- **Unconditional global contraction of the affine-constrained PID saddle-point flow**: `P_sharp`
is positive definite, `0 < c_sharp`, `(fderiv ℝ F w).logNorm ≤ -c_sharp` wherever `F` is
differentiable, and all continuous forward trajectories contract exponentially at rate `c_sharp`. -/
theorem affine_pid_contractivity [NeZero n] [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : EuclideanSpace ℝ (Fin m)) {ρ L aMin aMax kp ki kd : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hf_sc : StrongConvexOn Set.univ ρ f) (hf_diff : Differentiable ℝ f)
    (hf_lip : ∀ u v, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) (haMin : 0 < aMin)
    (haMax : 0 < aMax) (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ))
    (hkp : 0 ≤ kp) (hki : 0 < ki) (hkd : 0 ≤ kd) :
    (let α := affinePIDAlphaSharp ρ L aMin aMax kp ki kd
     let c := affinePIDRateSharp ρ L aMin aMax kp ki kd
     let P := affinePIDLyapunovMatrix A α ki kd
     ∃ hP : P.PosDef, 0 < c ∧
       (let _ : Fact P.PosDef := ⟨hP⟩
        (∀ w, DifferentiableAt ℝ (affinePIDSaddleWeightedField P f A b kp ki kd) w →
           (fderiv ℝ (affinePIDSaddleWeightedField P f A b kp ki kd) w).logNorm ≤ -c) ∧
        (∀ z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
           ContinuousOn z₁ (Ici 0) → ContinuousOn z₂ (Ici 0) →
           (∀ t ≥ 0, HasDerivWithinAt z₁
             (affinePIDSaddleVectorField f A b kp ki kd (z₁ t)) (Ici t) t) →
           (∀ t ≥ 0, HasDerivWithinAt z₂
             (affinePIDSaddleVectorField f A b kp ki kd (z₂ t)) (Ici t) t) →
           ∀ t ≥ 0, ‖primalDualToWeighted P (z₁ t - z₂ t)‖ ≤
             Real.exp (-c * t) * ‖primalDualToWeighted P (z₁ 0 - z₂ 0)‖))) := by
  intro α c P
  have hP := posDef_affinePIDLyapunovMatrix_sharp hρ hf_sc hf_diff hf_lip
    haMin haMax hA_low hA_up hkp hki hkd
  have hbMax_pos : 0 < L + kp * aMax := add_pos_of_pos_of_nonneg hL (mul_nonneg hkp haMax.le)
  have hc_pos : 0 < c := by
    dsimp only [c]; rw [affinePIDRateSharp_def]
    exact saddleRate_pos (by positivity) (by positivity) hρ hbMax_pos haMin haMax (inv_pos.mpr hki)
  have hshift : (ρ - ρ) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ kp • (Aᵀ * A) := by
    rw [sub_self, zero_smul, Matrix.le_iff, sub_zero]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self A).smul hkp
  exact ⟨hP, hc_pos, affine_contraction_of_shift b hρ hL hf_sc hf_diff hf_lip haMin haMax
    hA_low hA_up hkp hki hkd hshift hP⟩

/-- **Smooth ($C^2$) autonomous strong contraction corollary**: when `ContDiff ℝ 2 f`, the
$P$-weighted affine PID saddle-point vector field satisfies
`ODE.IsStronglyContractingAutonomousOn Set.univ c` globally. -/
theorem isStronglyContractingAutonomousOn_affinePIDSaddleWeightedField [NeZero n] [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : EuclideanSpace ℝ (Fin m)) {ρ L aMin aMax kp ki kd : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hf_c2 : ContDiff ℝ 2 f) (hf_sc : StrongConvexOn Set.univ ρ f)
    (hf_lip : ∀ u v, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) (haMin : 0 < aMin)
    (haMax : 0 < aMax) (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ))
    (hkp : 0 ≤ kp) (hki : 0 < ki) (hkd : 0 ≤ kd) :
    (let α := affinePIDAlphaSharp ρ L aMin aMax kp ki kd
     let c := affinePIDRateSharp ρ L aMin aMax kp ki kd
     let P := affinePIDLyapunovMatrix A α ki kd
     ∃ hP : P.PosDef,
       let _ : Fact P.PosDef := ⟨hP⟩
       ODE.IsStronglyContractingAutonomousOn Set.univ c
         (affinePIDSaddleWeightedField P f A b kp ki kd)) := by
  intro α c P
  have hf_diff : Differentiable ℝ f := hf_c2.differentiable (by decide)
  have hg_diff : Differentiable ℝ (gradient f) := by
    have hfd := (hf_c2.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 from le_rfl)).differentiable one_ne_zero
    exact fun x ↦
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.differentiableAt (x := _)).comp
        x (hfd x)
  obtain ⟨hP, hc_pos, hlog, -⟩ := affine_pid_contractivity b hρ hL hf_sc hf_diff hf_lip
    haMin haMax hA_low hA_up hkp hki hkd
  let _ : Fact P.PosDef := ⟨hP⟩
  exact ⟨hP, ODE.isStronglyContractingAutonomousOn_iff.mpr ⟨hc_pos, fun w _ ↦
    hlog w ((differentiableAt_affinePIDSaddleWeightedField_iff P A b kp ki hkd w).mpr (hg_diff _))⟩⟩

private lemma inv_mul_transpose_of_invertible (B : Matrix (Fin m) (Fin m) ℝ) [Invertible B] :
    (B * Bᵀ)⁻¹ = B⁻¹ᵀ * B⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have hBt : Bᵀ * B⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.inv_mul_of_invertible, Matrix.transpose_one]
  calc (B * Bᵀ) * (B⁻¹ᵀ * B⁻¹) = B * (Bᵀ * B⁻¹ᵀ) * B⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hBt, Matrix.mul_one, Matrix.mul_inv_of_invertible]

private lemma smul_one_le_transpose_mul_self_of_eq (hm : m = n)
    {A : Matrix (Fin m) (Fin n) ℝ} {aMin : ℝ} (haMin : 0 < aMin)
    (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ) :
    aMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Aᵀ * A := by
  subst hm
  have hAAt_pd := Matrix.posDef_of_smul_one_le haMin hA_low
  have hdetA : IsUnit A.det := by
    have h := (Matrix.isUnit_iff_isUnit_det _).mp hAAt_pd.isUnit
    rw [Matrix.det_mul, Matrix.det_transpose] at h; exact isUnit_of_mul_isUnit_left h
  let _ : Invertible A := ((Matrix.isUnit_iff_isUnit_det _).mpr hdetA).invertible
  have hdet1 : IsUnit (1 : Matrix (Fin m) (Fin m) ℝ).det := by simp
  have hinv_le : A⁻¹ᵀ * A⁻¹ ≤ aMin⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have h1 := (Matrix.PosDef.one.smul haMin).inv_le_inv hA_low
    let _ : Invertible aMin := invertibleOfNonzero haMin.ne'
    rwa [Matrix.inv_smul 1 aMin hdet1, invOf_eq_inv, inv_one,
      inv_mul_transpose_of_invertible A] at h1
  have hCtC_le : (Aᵀ * A)⁻¹ ≤ aMin⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have hDD : A⁻¹ᵀ * (A⁻¹ᵀ)ᵀ ≤ aMin⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      rwa [Matrix.transpose_transpose]
    have h := transpose_mul_self_le_of_mul_transpose_le (inv_pos.mpr haMin).le hDD
    rw [Matrix.transpose_transpose] at h
    have hinv_AtA : (Aᵀ * A)⁻¹ = A⁻¹ * A⁻¹ᵀ := Matrix.inv_eq_right_inv <| by
      calc (Aᵀ * A) * (A⁻¹ * A⁻¹ᵀ) = Aᵀ * (A * A⁻¹) * A⁻¹ᵀ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, ← Matrix.transpose_mul,
              Matrix.inv_mul_of_invertible, Matrix.transpose_one]
    rwa [hinv_AtA]
  have hAtA_pd : (Aᵀ * A).PosDef := by
    rw [Matrix.posDef_iff_posSemidef_and_mulVec_injective, Matrix.mulVec_injective_iff_isUnit,
      Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_transpose]
    exact ⟨by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A, hdetA.mul hdetA⟩
  have hinv2 := hAtA_pd.inv.inv_le_inv hCtC_le
  let _ : Invertible aMin⁻¹ := invertibleOfNonzero (inv_pos.mpr haMin).ne'
  rwa [Matrix.inv_smul 1 aMin⁻¹ hdet1, invOf_eq_inv, inv_inv, inv_one,
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAtA_pd.isUnit)] at hinv2

/-- Unconditional positive definiteness of `affinePIDLyapunovMatrix A α_paper ki kd`. -/
theorem posDef_affinePIDLyapunovMatrix_paper [NeZero n] [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {ρ L aMin aMax kp ki kd : ℝ} (hρ : 0 < ρ) (hf_sc : StrongConvexOn Set.univ ρ f)
    (hf_diff : Differentiable ℝ f) (hf_lip : ∀ u v, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (haMin : 0 < aMin) (haMax : 0 < aMax)
    (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ))
    (hkp : 0 ≤ kp) (hki : 0 < ki) (hkd : 0 ≤ kd) :
    (affinePIDLyapunovMatrix A (affinePIDAlphaPaper ρ L aMin aMax kp ki kd) ki kd).PosDef := by
  have hρL := rho_le_L_of_strongConvexOn hf_sc hf_diff hf_lip
  have haLe : aMin ≤ aMax := by
    have hnn := (Matrix.le_iff.mp (hA_low.trans hA_up)).diag_nonneg (i := (0 : Fin m))
    simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      sub_nonneg] using hnn
  have hbMin_pos : 0 < ρ + kp * aMin := add_pos_of_pos_of_nonneg hρ (mul_nonneg hkp haMin.le)
  have hB_up : (ρ + kp * aMin) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
      (L + kp * aMax) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.le_iff, ← sub_smul]; exact Matrix.PosSemidef.one.smul (by nlinarith)
  rw [affinePIDLyapunovMatrix_def, affinePIDAlphaPaper_def]
  exact posDef_saddleLyapunovMatrix_one_add_smul
    (B := (ρ + kp * aMin) • (1 : Matrix (Fin n) (Fin n) ℝ))
    hkd hbMin_pos haMin haMax (inv_pos.mpr hki) le_rfl hB_up hA_low hA_up

/-- **Exact paper-rate contraction theorem**: unconditionally, `P_paper` is positive definite and
`0 < c_paper`; moreover, whenever `kp = 0 ∨ m = n`, `(fderiv ℝ F_paper w).logNorm ≤ -c_paper`
wherever differentiable and all forward trajectories contract exponentially at rate `c_paper`. -/
theorem affine_pid_contractivity_paper [NeZero n] [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : EuclideanSpace ℝ (Fin m)) {ρ L aMin aMax kp ki kd : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hf_sc : StrongConvexOn Set.univ ρ f) (hf_diff : Differentiable ℝ f)
    (hf_lip : ∀ u v, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) (haMin : 0 < aMin)
    (haMax : 0 < aMax) (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ))
    (hkp : 0 ≤ kp) (hki : 0 < ki) (hkd : 0 ≤ kd) :
    (let α := affinePIDAlphaPaper ρ L aMin aMax kp ki kd
     let c := affinePIDRatePaper ρ L aMin aMax kp ki kd
     let P := affinePIDLyapunovMatrix A α ki kd
     ∃ hP : P.PosDef, 0 < c ∧
       (kp = 0 ∨ m = n →
         let _ : Fact P.PosDef := ⟨hP⟩
         (∀ w, DifferentiableAt ℝ (affinePIDSaddleWeightedField P f A b kp ki kd) w →
            (fderiv ℝ (affinePIDSaddleWeightedField P f A b kp ki kd) w).logNorm ≤ -c) ∧
         (∀ z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
            ContinuousOn z₁ (Ici 0) → ContinuousOn z₂ (Ici 0) →
            (∀ t ≥ 0, HasDerivWithinAt z₁
              (affinePIDSaddleVectorField f A b kp ki kd (z₁ t)) (Ici t) t) →
            (∀ t ≥ 0, HasDerivWithinAt z₂
              (affinePIDSaddleVectorField f A b kp ki kd (z₂ t)) (Ici t) t) →
            ∀ t ≥ 0, ‖primalDualToWeighted P (z₁ t - z₂ t)‖ ≤
              Real.exp (-c * t) * ‖primalDualToWeighted P (z₁ 0 - z₂ 0)‖))) := by
  intro α c P
  have hP := posDef_affinePIDLyapunovMatrix_paper hρ hf_sc hf_diff hf_lip
    haMin haMax hA_low hA_up hkp hki hkd
  have hbMin_pos : 0 < ρ + kp * aMin := add_pos_of_pos_of_nonneg hρ (mul_nonneg hkp haMin.le)
  have hbMax_pos : 0 < L + kp * aMax := add_pos_of_pos_of_nonneg hL (mul_nonneg hkp haMax.le)
  have hc_pos : 0 < c := by
    dsimp only [c]; rw [affinePIDRatePaper_def]
    exact saddleRate_pos (by positivity) (by positivity) hbMin_pos hbMax_pos haMin haMax
      (inv_pos.mpr hki)
  refine ⟨hP, hc_pos, fun hkpm ↦ ?_⟩
  have hshift : (ρ + kp * aMin - ρ) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ kp • (Aᵀ * A) := by
    rw [add_sub_cancel_left]
    rcases hkpm with rfl | hm_eq
    · simp
    · simpa only [smul_smul] using
        smul_le_smul_of_nonneg_left (smul_one_le_transpose_mul_self_of_eq hm_eq haMin hA_low) hkp
  exact affine_contraction_of_shift b hbMin_pos hL hf_sc hf_diff hf_lip haMin haMax
    hA_low hA_up hkp hki hkd hshift hP

/-- Smooth strongly convex quadratic objective $f(x) = x_0^2 + \frac{1}{2} x_1^2$ on
`EuclideanSpace ℝ (Fin 2)` for the $(n, m) = (2, 1)$ counterexample. -/
def counterexampleObjective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x.ofLp 0 ^ 2 + (1 / 2) * x.ofLp 1 ^ 2

/-- Definitional expansion of `Papers.arxiv_2604_09252.counterexampleObjective`. -/
lemma counterexampleObjective_def (x : EuclideanSpace ℝ (Fin 2)) :
    counterexampleObjective x = x.ofLp 0 ^ 2 + (1 / 2) * x.ofLp 1 ^ 2 := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2604_09252.counterexampleObjective`. -/
@[simp, grind =] lemma counterexampleObjective_apply (x : EuclideanSpace ℝ (Fin 2)) :
    counterexampleObjective x = x.ofLp 0 ^ 2 + (1 / 2) * x.ofLp 1 ^ 2 := by rfl

/-- Full-row-rank $1 \times 2$ constraint matrix $A = \begin{bmatrix} 1 & 0 \end{bmatrix}$. -/
def counterexampleMatrix : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j.val = 0 then (1 : ℝ) else 0

/-- Definitional expansion of `Papers.arxiv_2604_09252.counterexampleMatrix`. -/
lemma counterexampleMatrix_def :
    counterexampleMatrix = Matrix.of fun _ j ↦ if j.val = 0 then (1 : ℝ) else 0 := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2604_09252.counterexampleMatrix`. -/
@[simp, grind =] lemma counterexampleMatrix_apply (i : Fin 1) (j : Fin 2) :
    counterexampleMatrix i j = if j.val = 0 then (1 : ℝ) else 0 := by rfl

private lemma hasGradientAt_counterexampleObjective (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt counterexampleObjective (WithLp.toLp 2 ![2 * x.ofLp 0, x.ofLp 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let e₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let e₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  refine (((e₀.hasFDerivAt (x := x)).pow 2).add
    (((e₁.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ))).congr_fderiv ?_
  ext v; simp [e₀, e₁, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma gradient_counterexampleObjective (x : EuclideanSpace ℝ (Fin 2)) :
    gradient counterexampleObjective x = WithLp.toLp 2 ![2 * x.ofLp 0, x.ofLp 1] :=
  (hasGradientAt_counterexampleObjective x).gradient

/-- **Standing-assumption-compliant counterexample to `affinePIDRatePaper` for $m < n, k_p > 0$**:
on $(n, m) = (2, 1)$ with `counterexampleObjective` ($\rho = 1, L = 2$), `counterexampleMatrix`
($a_{\min} = a_{\max} = 1$), `b = 0`, and strictly positive gains $(k_p, k_i, k_d) = (18, 190, 1)$,
all standing assumptions hold and `P_paper` is positive definite with `c_paper = 19 / 8`, yet
`-c_paper < hP.weightedLogNorm S` at `0` and the exact trajectory `z(t) = ((0, exp (-t)), 0)`
violates contraction at rate `c_paper` at `t = 1`. -/
theorem affineRatePaper_counterexample :
    let α := affinePIDAlphaPaper 1 2 1 1 18 190 1
    let c := affinePIDRatePaper 1 2 1 1 18 190 1
    let P := affinePIDLyapunovMatrix counterexampleMatrix α 190 1
    let S := scaledSaddleMatrix (1 + (1 : ℝ) • (counterexampleMatrixᵀ * counterexampleMatrix))
      (hessianMatrix counterexampleObjective 0 +
        (18 : ℝ) • (counterexampleMatrixᵀ * counterexampleMatrix))
      counterexampleMatrix (190 : ℝ)⁻¹
    let xTraj : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![0, Real.exp (-t)]
    ((0 < (1 : ℝ) ∧ 0 < (2 : ℝ) ∧ StrongConvexOn Set.univ 1 counterexampleObjective ∧
        ContDiff ℝ ∞ counterexampleObjective ∧
        (∀ u v, ‖gradient counterexampleObjective u - gradient counterexampleObjective v‖ ≤
          2 * ‖u - v‖)) ∧
      (0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧
        (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ counterexampleMatrix * counterexampleMatrixᵀ ∧
        counterexampleMatrix * counterexampleMatrixᵀ ≤ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      (affineEqConstrainedProblem counterexampleObjective counterexampleMatrix 0).HasFeasiblePoint ∧
      ((0 : ℝ) < 18 ∧ (0 : ℝ) < 190 ∧ (0 : ℝ) < 1)) ∧
    ∃ hP : P.PosDef,
      c = 19 / 8 ∧ -c < hP.weightedLogNorm S ∧
      (affineEqConstrainedProblem counterexampleObjective counterexampleMatrix 0).IsPIDSPFTrajectory
        18 190 1 xTraj (fun _ ↦ 0) (fun t ↦ counterexampleMatrix.toEuclideanLin (xTraj t) - 0) ∧
      affinePIDSaddleVectorField counterexampleObjective counterexampleMatrix 0 18 190 1 0 = 0 ∧
      (let _ : Fact P.PosDef := ⟨hP⟩
       Real.exp (-c * 1) *
           ‖primalDualToWeighted P ((xTraj 0, (0 : EuclideanSpace ℝ (Fin 1))) - 0)‖ <
         ‖primalDualToWeighted P ((xTraj 1, (0 : EuclideanSpace ℝ (Fin 1))) - 0)‖) := by
  intro α c P S xTraj
  have hf_smooth : ContDiff ℝ ∞ counterexampleObjective := by
    let e₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let e₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have heq : counterexampleObjective = fun x ↦ (e₀ x) ^ 2 + (1 / 2 : ℝ) * (e₁ x) ^ 2 := by
      ext x; rfl
    exact heq ▸ (e₀.contDiff.pow 2).add (contDiff_const.mul (e₁.contDiff.pow 2))
  have hf_diff : Differentiable ℝ counterexampleObjective := hf_smooth.differentiable (by decide)
  have hf_sc : StrongConvexOn Set.univ 1 counterexampleObjective := by
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun x _ ↦ hasGradientAt_counterexampleObjective x)]
    intro x _ y _; rw [EuclideanSpace.norm_sq_eq]
    simp only [PiLp.inner_apply, PiLp.sub_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (y.ofLp 0 - x.ofLp 0), sq_nonneg (y.ofLp 1 - x.ofLp 1)]
  have hf_lip : ∀ u v, ‖gradient counterexampleObjective u -
      gradient counterexampleObjective v‖ ≤ 2 * ‖u - v‖ := fun u v ↦ by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, gradient_counterexampleObjective u, gradient_counterexampleObjective v,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (u.ofLp 0 - v.ofLp 0), sq_nonneg (u.ofLp 1 - v.ofLp 1)]
  have hAAt : counterexampleMatrix * counterexampleMatrixᵀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hA_low : (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤
      counterexampleMatrix * counterexampleMatrixᵀ := by simp [hAAt]
  have hA_up : counterexampleMatrix * counterexampleMatrixᵀ ≤
      (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [hAAt]
  have hfeas := (EqConstrainedProblem.hasFeasiblePoint_iff
    (affineEqConstrainedProblem counterexampleObjective counterexampleMatrix 0)).mpr ⟨0, by simp⟩
  have hP := posDef_affinePIDLyapunovMatrix_paper (kp := 18) (ki := 190) (kd := 1)
    zero_lt_one hf_sc hf_diff hf_lip
    zero_lt_one zero_lt_one hA_low hA_up (by norm_num) (by norm_num) zero_le_one
  have hc_val : c = 19 / 8 := by
    simp only [c, affinePIDRatePaper_apply, affinePIDAlphaPaper_apply]; norm_num
  have hM_diag : (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      counterexampleMatrixᵀ * counterexampleMatrix = Matrix.diagonal ![(2 : ℝ), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal]; norm_num
  have hMinv_diag : ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
      counterexampleMatrixᵀ * counterexampleMatrix)⁻¹ = Matrix.diagonal ![(2 : ℝ)⁻¹, 1] := by
    rw [hM_diag]; refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp
  let _ : Fact P.PosDef := ⟨hP⟩
  let v : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![0, 1] ![0]
  have hz0 : (![(0 : ℝ)] : Fin 1 → ℝ) = 0 := by ext k; fin_cases k; rfl
  have hPv : P *ᵥ v = v := by
    dsimp only [P, v]
    rw [affinePIDLyapunovMatrix_def, saddleLyapunovMatrix_def, one_smul,
      Matrix.fromBlocks_mulVec, hM_diag]
    ext (i | j) <;> [fin_cases i; fin_cases j] <;> simp [hz0, Matrix.mulVec, dotProduct]
  refine ⟨⟨⟨zero_lt_one, zero_lt_two, hf_sc, hf_smooth, hf_lip⟩,
    ⟨zero_lt_one, zero_lt_one, hA_low, hA_up⟩, hfeas, ⟨by norm_num, by norm_num, zero_lt_one⟩⟩,
    hP, hc_val, ?_, ?_, ?_, ?_⟩
  · let u : Matrix.WeightedEuclidean P := Matrix.toWeightedEuclidean v
    have hHess_e₁ : hessianMatrix counterexampleObjective 0 *ᵥ ![(0 : ℝ), 1] = ![(0 : ℝ), 1] := by
      let Lgrad := (Matrix.diagonal ![(2 : ℝ), 1]).toEuclideanLin.toContinuousLinearMap
      have hg_fd : HasFDerivAt (gradient counterexampleObjective) Lgrad 0 := by
        have heq : gradient counterexampleObjective = Lgrad := by
          ext x i; rw [gradient_counterexampleObjective]
          fin_cases i <;> simp [Lgrad, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
        exact heq ▸ Lgrad.hasFDerivAt
      ext i; fin_cases i <;>
        simp [hessianMatrix_apply, hg_fd.fderiv, Lgrad, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct]
    have hSv : S *ᵥ v = -v := by
      dsimp only [S, v]; rw [scaledSaddleMatrix_def, one_smul, hMinv_diag, Matrix.fromBlocks_mulVec]
      have hB : (hessianMatrix counterexampleObjective 0 +
          (18 : ℝ) • (counterexampleMatrixᵀ * counterexampleMatrix)) *ᵥ ![(0 : ℝ), 1] =
          ![(0 : ℝ), 1] := by
        rw [Matrix.add_mulVec, hHess_e₁]
        have h0 : ((18 : ℝ) • (counterexampleMatrixᵀ * counterexampleMatrix)) *ᵥ ![(0 : ℝ), 1] =
            0 := by ext i; fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rw [h0, add_zero]
      ext (i | j)
      · simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, hz0, Matrix.mulVec_zero,
          add_zero, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hB, Pi.neg_apply]
        fin_cases i <;> simp [Matrix.mulVec_diagonal]
      · fin_cases j; simp [hz0, Matrix.mulVec, dotProduct]
    have hu_sq : ‖u‖ ^ 2 = 1 := by
      rw [Matrix.norm_sq_weightedEuclidean_apply, Matrix.ofWeightedEuclidean_toWeightedEuclidean,
        hPv]; simp [v]
    have hu_in : ⟪u, Matrix.toWeightedCLM P S u⟫_ℝ = -1 := by
      rw [Matrix.inner_weightedEuclidean_apply, Matrix.ofWeightedEuclidean_toWeightedCLM,
        Matrix.ofWeightedEuclidean_toWeightedEuclidean, hSv, Matrix.mulVec_neg, hPv, dotProduct_neg]
      have hvv : v ⬝ᵥ v = 1 := by simp [v]
      linarith
    have hle := ContinuousLinearMap.inner_le_logNorm_mul_norm_sq (Matrix.toWeightedCLM P S) u
    rw [hu_in, hu_sq, mul_one, ← hP.weightedLogNorm_eq_logNorm] at hle
    rw [hc_val]; linarith
  · rw [isPIDSPFTrajectory_affineEqConstrainedProblem_iff _ 0 18 190 zero_le_one hf_diff]
    intro t
    have hAx : counterexampleMatrix.toEuclideanLin (xTraj t) - 0 = 0 := by
      ext j; fin_cases j; simp [xTraj, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hg_xt : gradient counterexampleObjective (xTraj t) = xTraj t := by
      ext i; fin_cases i <;> simp [xTraj, gradient_counterexampleObjective]
    have hMinv_xt : ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        counterexampleMatrixᵀ * counterexampleMatrix)⁻¹.toEuclideanLin (xTraj t) = xTraj t := by
      rw [hMinv_diag]
      ext i; fin_cases i <;> simp [xTraj, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    have hvf : affinePIDSaddleVectorField counterexampleObjective counterexampleMatrix 0 18 190 1
        (xTraj t, 0) = (-xTraj t, 0) := by ext1 <;> simp [hAx, hg_xt, hMinv_xt]
    rw [hvf]
    let ι₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (1 : Fin 2) 1)
    have hx_eq : xTraj = fun s ↦ ι₁ (Real.exp (-s)) := by ext s i; fin_cases i <;> simp [xTraj, ι₁]
    have hdx : HasDerivAt xTraj (-xTraj t) t := hx_eq ▸
      (ι₁.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).neg).exp).congr_deriv
        (by ext i; fin_cases i <;> simp [ι₁])
    exact (((hdx.hasFDerivAt.prodMk (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1))).hasFDerivAt
      ).hasDerivAt).congr_deriv (by ext1 <;> simp))
  · have hg0 : gradient counterexampleObjective 0 = 0 := by
      ext i; fin_cases i <;> simp [gradient_counterexampleObjective]
    ext1 <;> simp [hg0]
  · dsimp only
    have hnorm_t : ∀ t : ℝ,
        ‖primalDualToWeighted P ((xTraj t, (0 : EuclideanSpace ℝ (Fin 1))) - 0)‖ =
          Real.exp (-t) := fun t ↦ by
      have hvec : Matrix.ofWeightedEuclidean
          (primalDualToWeighted P ((xTraj t, (0 : EuclideanSpace ℝ (Fin 1))) - 0)) =
          Real.exp (-t) • v := by
        rw [ofWeightedEuclidean_primalDualToWeighted, sub_zero]
        ext (i | j) <;> [fin_cases i; fin_cases j] <;> simp [xTraj, v]
      have hsq : ‖primalDualToWeighted P ((xTraj t, (0 : EuclideanSpace ℝ (Fin 1))) - 0)‖ ^ 2 =
          (Real.exp (-t)) ^ 2 := by
        rw [Matrix.norm_sq_weightedEuclidean_apply, hvec, Matrix.mulVec_smul, hPv,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          show v ⬝ᵥ v = 1 by simp [v]]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hsq
    rw [hnorm_t 0, hnorm_t 1, neg_zero, Real.exp_zero, mul_one, hc_val, mul_one]
    exact Real.exp_lt_exp.mpr (by norm_num)

end GlobalContraction

/-! ### 5. Unique Equilibrium, Constrained Global Minimizer, Lyapunov Decay, and ISS -/

section EquilibriumAndOptimality

variable {n m : ℕ}

/-- For `ki ≠ 0` and `0 ≤ kd`, `z` is an equilibrium of `affinePIDSaddleVectorField f A b kp ki kd`
iff `(z.1, z.2)` is a stationary point of `affineEqConstrainedProblem f A b`. -/
theorem affinePIDSaddleVectorField_eq_zero_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (kp : ℝ) {ki kd : ℝ}
    (hki : ki ≠ 0) (hkd : 0 ≤ kd) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    affinePIDSaddleVectorField f A b kp ki kd z = 0 ↔
      (affineEqConstrainedProblem f A b).IsStationaryPoint z.1 z.2 := by
  rw [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, affinePIDSaddleVectorField_fst,
    affinePIDSaddleVectorField_snd, EqConstrainedProblem.isStationaryPoint_iff,
    affineEqConstrainedProblem_f, affineEqConstrainedProblem_h_apply,
    jacobian_affineEqConstrainedProblem_h, smul_eq_zero, or_iff_right hki, neg_eq_zero]
  refine and_congr_left fun hfeas ↦ ?_
  rw [hfeas, map_zero, smul_zero, add_zero, ← pidMetric_affineEqConstrainedProblem_h f A b kd z.1]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, map_zero]⟩
  have h1 := congrArg (pidMetric (affineEqConstrainedProblem f A b).h kd z.1).toEuclideanLin h0
  rwa [toEuclideanLin_pidMetric_inv_apply _ z.1 _ hkd, map_zero] at h1

/-- **Unique primal-dual equilibrium and unique global constrained minimizer**: `zStar` is the
unique equilibrium of `affinePIDSaddleVectorField` and unique stationary point of
`affineEqConstrainedProblem`, and `zStar.1` is the unique global minimizer of `f` on the affine
feasible set with quadratic growth $f(x^\star) + \frac{\rho}{2}\|x - x^\star\|^2 \le f(x)$. -/
theorem existsUnique_affine_equilibrium_and_constrained_min [NeZero n] [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : EuclideanSpace ℝ (Fin m)) {ρ L aMin aMax kp ki kd : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hf_sc : StrongConvexOn Set.univ ρ f) (hf_diff : Differentiable ℝ f)
    (hf_lip : ∀ u v, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) (haMin : 0 < aMin)
    (haMax : 0 < aMax) (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ))
    (hkp : 0 ≤ kp) (hki : 0 < ki) (hkd : 0 ≤ kd) :
    (∃! zStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
        affinePIDSaddleVectorField f A b kp ki kd zStar = 0) ∧
      ∃ zStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
        affinePIDSaddleVectorField f A b kp ki kd zStar = 0 ∧
        (affineEqConstrainedProblem f A b).IsStationaryPoint zStar.1 zStar.2 ∧
        (∀ x lam, (affineEqConstrainedProblem f A b).IsStationaryPoint x lam → (x, lam) = zStar) ∧
        zStar.1 ∈ (affineEqConstrainedProblem f A b).feasibleSet ∧
        IsMinOn f (affineEqConstrainedProblem f A b).feasibleSet zStar.1 ∧
        (∀ x ∈ (affineEqConstrainedProblem f A b).feasibleSet,
          f zStar.1 + (ρ / 2) * ‖x - zStar.1‖ ^ 2 ≤ f x) ∧
        (∀ x ∈ (affineEqConstrainedProblem f A b).feasibleSet, f x ≤ f zStar.1 → x = zStar.1) := by
  obtain ⟨hP, hc_pos, hlog, -⟩ := affine_pid_contractivity b hρ hL hf_sc hf_diff hf_lip
    haMin haMax hA_low hA_up hkp hki hkd
  set P := affinePIDLyapunovMatrix A (affinePIDAlphaSharp ρ L aMin aMax kp ki kd) ki kd
  let _ : Fact P.PosDef := ⟨hP⟩
  obtain ⟨K, hK_lip⟩ := exists_lipschitzWith_affinePIDSaddleWeightedField P A b kp ki kd hL.le
    hf_lip
  obtain ⟨wStar, hwStar_zero, hwStar_uniq, -⟩ :=
    ODE.existsUnique_equilibrium_of_lipschitzWith_fderiv_logNorm_le hK_lip hc_pos hlog
  let zStar := (primalDualToWeighted P).symm wStar
  have hzStar_zero : affinePIDSaddleVectorField f A b kp ki kd zStar = 0 := by
    have h1 := congrArg (primalDualToWeighted P).symm hwStar_zero
    rwa [affinePIDSaddleWeightedField_apply, ContinuousLinearEquiv.symm_apply_apply, map_zero] at h1
  have hzStar_uniq : ∀ z, affinePIDSaddleVectorField f A b kp ki kd z = 0 → z = zStar :=
    fun z hz ↦ by
      have hw : affinePIDSaddleWeightedField P f A b kp ki kd (primalDualToWeighted P z) = 0 := by
        rw [affinePIDSaddleWeightedField_apply, ContinuousLinearEquiv.symm_apply_apply, hz,
          map_zero]
      have heq := congrArg (primalDualToWeighted P).symm (hwStar_uniq (primalDualToWeighted P z) hw)
      rwa [ContinuousLinearEquiv.symm_apply_apply] at heq
  have hstat := (affinePIDSaddleVectorField_eq_zero_iff A b kp hki.ne' hkd zStar).mp hzStar_zero
  obtain ⟨hkkt, hfeas_eq⟩ := (EqConstrainedProblem.isStationaryPoint_iff _ zStar.1 zStar.2).mp hstat
  rw [affineEqConstrainedProblem_f, jacobian_affineEqConstrainedProblem_h] at hkkt
  rw [affineEqConstrainedProblem_h_apply] at hfeas_eq
  have hgrowth : ∀ x ∈ (affineEqConstrainedProblem f A b).feasibleSet,
      f zStar.1 + (ρ / 2) * ‖x - zStar.1‖ ^ 2 ≤ f x := fun x hx ↦ by
    rw [EqConstrainedProblem.mem_feasibleSet_iff, affineEqConstrainedProblem_h_apply] at hx
    have hAx : A.toEuclideanLin (x - zStar.1) = 0 := by
      rw [map_sub, sub_eq_zero.mp hx, sub_eq_zero.mp hfeas_eq, sub_self]
    have hgrad_orth : ⟪gradient f zStar.1, x - zStar.1⟫_ℝ = 0 := by
      rw [eq_neg_of_add_eq_zero_left hkkt, inner_neg_left, inner_toEuclideanLin_transpose, hAx,
        inner_zero_right, neg_zero]
    have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun u _ ↦ (hf_diff u).hasGradientAt)).mp hf_sc zStar.1 (mem_univ _) x (mem_univ _)
    rwa [hgrad_orth, add_zero] at htan
  refine ⟨⟨zStar, hzStar_zero, hzStar_uniq⟩, zStar, hzStar_zero, hstat,
    fun x lam hst ↦ hzStar_uniq (x, lam)
      ((affinePIDSaddleVectorField_eq_zero_iff A b kp hki.ne' hkd (x, lam)).mpr hst),
    by rwa [EqConstrainedProblem.mem_feasibleSet_iff, affineEqConstrainedProblem_h_apply],
    fun x hx ↦ ?_, hgrowth, fun x hx hfx ↦ ?_⟩
  · change f zStar.1 ≤ f x
    linarith [hgrowth x hx, mul_nonneg (half_pos hρ).le (sq_nonneg ‖x - zStar.1‖)]
  · have hsq0 : ‖x - zStar.1‖ ^ 2 = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right (by linarith [hgrowth x hx]) (half_pos hρ)) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- **Exponential decay of the quadratic Lyapunov energy**: along any continuous forward trajectory
`z` on `[0, ∞)` relative to equilibrium `zStar`,
`V(z(t)) ≤ exp (-2 * c_sharp * t) * V(z(0))` for all `t ≥ 0`. -/
theorem affinePIDLyapunovFunction_le_exp_mul [NeZero n] [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ρ L aMin aMax kp ki kd : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hf_sc : StrongConvexOn Set.univ ρ f) (hf_diff : Differentiable ℝ f)
    (hf_lip : ∀ u v, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) (haMin : 0 < aMin)
    (haMax : 0 < aMax) (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ)) (hkp : 0 ≤ kp) (hki : 0 < ki)
    (hkd : 0 ≤ kd) {zStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hzStar : affinePIDSaddleVectorField f A b kp ki kd zStar = 0)
    {z : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} (hz_cont : ContinuousOn z (Ici 0))
    (hz_deriv : ∀ t ≥ 0, HasDerivWithinAt z
      (affinePIDSaddleVectorField f A b kp ki kd (z t)) (Ici t) t) {t : ℝ} (ht : 0 ≤ t) :
    (let α := affinePIDAlphaSharp ρ L aMin aMax kp ki kd
     let c := affinePIDRateSharp ρ L aMin aMax kp ki kd
     affinePIDLyapunovFunction A α ki kd zStar (z t) ≤
       Real.exp (-2 * c * t) * affinePIDLyapunovFunction A α ki kd zStar (z 0)) := by
  intro α c
  obtain ⟨hP, -, -, htr⟩ := affine_pid_contractivity b hρ hL hf_sc hf_diff hf_lip
    haMin haMax hA_low hA_up hkp hki hkd
  let _ : Fact (affinePIDLyapunovMatrix A α ki kd).PosDef := ⟨hP⟩
  have hnorm := htr z (fun _ ↦ zStar) hz_cont continuousOn_const hz_deriv
    (fun s _ ↦ hzStar ▸ (hasDerivAt_const s zStar).hasDerivWithinAt) t ht
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hexp : (Real.exp (-c * t)) ^ 2 = Real.exp (-2 * c * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [affinePIDLyapunovFunction_eq_norm_sq, affinePIDLyapunovFunction_eq_norm_sq]
  dsimp only [α, c] at hexp ⊢; simpa only [mul_pow, hexp] using hsq

private lemma pushforward_iss {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {V : E → E} {zStar : E} {c W : ℝ}
    (hc : 0 < c) (hcon : ∀ u v : F, NormedSpace.normTangentPos (u - v)
      (e (V (e.symm u)) - e (V (e.symm v))) ≤ -c * ‖u - v‖)
    (hzStar : V zStar = 0) {z d : ℝ → E} (hz_c : ContinuousOn z (Ici 0))
    (hz_d : ∀ t ≥ 0, HasDerivWithinAt z (V (z t) + d t) (Ici t) t)
    (hd_b : ∀ t ≥ 0, ‖e (d t)‖ ≤ W) {t : ℝ} (ht : 0 ≤ t) :
    ‖e (z t - zStar)‖ ≤
      Real.exp (-c * t) * ‖e (z 0 - zStar)‖ + (W / c) * (1 - Real.exp (-c * t)) := by
  have hwStar : (fun w ↦ e (V (e.symm w))) (e zStar) = 0 := by
    dsimp only; rw [ContinuousLinearEquiv.symm_apply_apply, hzStar, map_zero]
  have hγ_d : ∀ s ≥ 0, HasDerivWithinAt (⇑e ∘ z)
      ((fun w ↦ e (V (e.symm w))) ((⇑e ∘ z) s) + e (d s)) (Ici s) s := fun s hs ↦ by
    simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, map_add,
      ContinuousLinearEquiv.symm_apply_apply] using
      e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s (hz_d s hs)
  have hiss := ODE.norm_sub_equilibrium_le_of_disturbance hc hcon hwStar
    (e.continuous.comp_continuousOn hz_c) hγ_d hd_b ht
  simpa only [Function.comp_apply, ← map_sub] using hiss

/-- **Input-to-state stability (ISS) under bounded additive disturbances**: if `zStar` is the
equilibrium and `z` solves $\dot{z}(t) = F(z(t)) + d(t)$ on `[0, ∞)` with
`‖primalDualToWeighted P (d t)‖ ≤ W`, then
`‖primalDualToWeighted P (z t - zStar)‖ ≤ exp (-c * t) * ‖primalDualToWeighted P (z 0 - zStar)‖ +
  (W / c) * (1 - exp (-c * t))` for all `t ≥ 0`. -/
theorem norm_primalDualToWeighted_sub_equilibrium_le_of_disturbance [NeZero n] [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ρ L aMin aMax kp ki kd : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hf_sc : StrongConvexOn Set.univ ρ f) (hf_diff : Differentiable ℝ f)
    (hf_lip : ∀ u v, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) (haMin : 0 < aMin)
    (haMax : 0 < aMax) (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ)) (hkp : 0 ≤ kp) (hki : 0 < ki)
    (hkd : 0 ≤ kd) {zStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hzStar : affinePIDSaddleVectorField f A b kp ki kd zStar = 0) :
    let α := affinePIDAlphaSharp ρ L aMin aMax kp ki kd
    let c := affinePIDRateSharp ρ L aMin aMax kp ki kd
    let P := affinePIDLyapunovMatrix A α ki kd
    ∃ hP : P.PosDef,
      let _ : Fact P.PosDef := ⟨hP⟩
      ∀ (z d : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (W : ℝ),
        ContinuousOn z (Ici 0) →
        (∀ t ≥ 0, HasDerivWithinAt z
          (affinePIDSaddleVectorField f A b kp ki kd (z t) + d t) (Ici t) t) →
        (∀ t ≥ 0, ‖primalDualToWeighted P (d t)‖ ≤ W) →
        ∀ t ≥ 0, ‖primalDualToWeighted P (z t - zStar)‖ ≤
          Real.exp (-c * t) * ‖primalDualToWeighted P (z 0 - zStar)‖ +
            (W / c) * (1 - Real.exp (-c * t)) := by
  intro α c P
  obtain ⟨hP, hc_pos, hlog, -⟩ := affine_pid_contractivity b hρ hL hf_sc hf_diff hf_lip
    haMin haMax hA_low hA_up hkp hki hkd
  let _ : Fact P.PosDef := ⟨hP⟩
  obtain ⟨K, hK_lip⟩ := exists_lipschitzWith_affinePIDSaddleWeightedField P A b kp ki kd hL.le
    hf_lip
  have hcon := ODE.normTangentPos_sub_le_of_lipschitzWith_fderiv_logNorm_le hK_lip hlog
  exact ⟨hP, fun z d W hz_c hz_d hd_b t ht ↦
    pushforward_iss (primalDualToWeighted P) hc_pos hcon hzStar hz_c hz_d hd_b ht⟩

end EquilibriumAndOptimality

end Papers.arxiv_2604_09252
