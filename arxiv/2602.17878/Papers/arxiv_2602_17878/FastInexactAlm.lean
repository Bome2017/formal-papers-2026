module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew X. Burns, Jiaming Liang, "Improved
   Analysis of Restarted Accelerated Gradient and Augmented Lagrangian Methods via Inexact
   Proximal Point Frameworks", arXiv:2602.17878v1, https://arxiv.org/abs/2602.17878. Original
   paper copyright (c) 2026 Matthew X. Burns, Jiaming Liang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17878.PerturbedDual
public import Papers.arxiv_2602_17878.FloraComplexity
public import Papers.arxiv_2602_17878.Acg

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Inexact Fast Augmented Lagrangian Method (I-FALM): Inner Complexity and FLOrA Embedding

Algorithmic specification, inner ACG complexity, dual
surrogate bounds, and outer FLOrA dichotomy
for I-FALM on real inner product and finite-dimensional Euclidean spaces, proved under standard
Lean axioms.

## Source correspondence

Read against `arXiv:2602.17878v1` (`cleaned_arxiv_2.19.26.tex`): Subsections 3.2, 5.3, and
Appendix E.2.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology Optimization Optimization.ProxMoreau
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_17878

/-! ### 1. Algorithm 4 definitions and inner subproblem regularity -/

section IfalmDefs

variable {F : Type*}

/-- Inner tolerance schedule `ε_k = (7 * ε₀ * α ^ k + σ * ρ * ε ^ 2) / 8` in Algorithm 4. -/
def ifalmTol (ε₀ α σ ρ ε : ℝ) (k : ℕ) : ℝ := (7 * ε₀ * α ^ k + σ * ρ * ε ^ 2) / 8

/-- Unapplied definitional formula for `ifalmTol`. -/
theorem ifalmTol_def (ε₀ α σ ρ ε : ℝ) :
    ifalmTol ε₀ α σ ρ ε = fun k ↦ (7 * ε₀ * α ^ k + σ * ρ * ε ^ 2) / 8 := by rfl

@[simp, grind =]
theorem ifalmTol_apply (ε₀ α σ ρ ε : ℝ) (k : ℕ) :
    ifalmTol ε₀ α σ ρ ε k = (7 * ε₀ * α ^ k + σ * ρ * ε ^ 2) / 8 := by rfl

/-- Positivity of `ifalmTol` under standard Algorithm 4 initialization assumptions. -/
theorem ifalmTol_pos {ε₀ α σ ρ ε : ℝ} (hε₀ : 0 ≤ ε₀) (hα : 0 ≤ α) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hε : 0 < ε) (k : ℕ) : 0 < ifalmTol ε₀ α σ ρ ε k := by
  rw [ifalmTol_apply]; positivity

/-- Strong convexity modulus `μ = γ_p + ε_k / (4 * D ^ 2)` of the inner subproblem. -/
def ifalmSubMu (γ_p ε_k D : ℝ) : ℝ := γ_p + ε_k / (4 * D ^ 2)

/-- Unapplied definitional formula for `ifalmSubMu`. -/
theorem ifalmSubMu_def (γ_p ε_k : ℝ) :
    ifalmSubMu γ_p ε_k = fun D ↦ γ_p + ε_k / (4 * D ^ 2) := by rfl

@[simp, grind =]
theorem ifalmSubMu_apply (γ_p ε_k D : ℝ) :
    ifalmSubMu γ_p ε_k D = γ_p + ε_k / (4 * D ^ 2) := by rfl

/-- Dual target `ifalmHatLam γ_d ρ lam_next = (1 + γ_d * ρ)⁻¹ • lam_next`
(`\eqref{def:lambda_hat}`). -/
def ifalmHatLam [AddCommGroup F] [Module ℝ F] (γ_d ρ : ℝ) (lam_next : F) : F :=
  (1 + γ_d * ρ)⁻¹ • lam_next

/-- Unapplied definitional formula for `ifalmHatLam`. -/
theorem ifalmHatLam_def [AddCommGroup F] [Module ℝ F] (γ_d ρ : ℝ) :
    ifalmHatLam γ_d ρ = fun lam_next : F ↦ (1 + γ_d * ρ)⁻¹ • lam_next := by rfl

@[simp, grind =]
theorem ifalmHatLam_apply [AddCommGroup F] [Module ℝ F] (γ_d ρ : ℝ) (lam_next : F) :
    ifalmHatLam γ_d ρ lam_next = (1 + γ_d * ρ)⁻¹ • lam_next := by rfl

/-- Auxiliary dual update `ν_{k + 1}` in Step 4 of Algorithm 4 (`\eqref{def:nu_k}`). -/
def ifalmNextNu [AddCommGroup F] [Module ℝ F] (γ_d ρ : ℝ) (k : ℕ)
    (nu_k tnu_k lam_next : F) : F :=
  (floraTau γ_d ρ (k + 1))⁻¹ • (floraTau γ_d ρ k • nu_k +
    (floraBStep γ_d ρ k * γ_d) • ifalmHatLam γ_d ρ lam_next -
    (floraBStep γ_d ρ k / ρ) • (tnu_k - ifalmHatLam γ_d ρ lam_next))

/-- Definitional formula for `ifalmNextNu`. -/
theorem ifalmNextNu_def [AddCommGroup F] [Module ℝ F] (γ_d ρ : ℝ) (k : ℕ)
    (nu_k tnu_k lam_next : F) : ifalmNextNu γ_d ρ k nu_k tnu_k lam_next =
      (floraTau γ_d ρ (k + 1))⁻¹ • (floraTau γ_d ρ k • nu_k +
        (floraBStep γ_d ρ k * γ_d) • ifalmHatLam γ_d ρ lam_next -
        (floraBStep γ_d ρ k / ρ) • (tnu_k - ifalmHatLam γ_d ρ lam_next)) := by rfl

end IfalmDefs

section IfalmSubproblem

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Regularized smooth inner subproblem objective in Step 2 (`\eqref{def:setup_alm_acc}`). -/
def ifalmSubSmooth (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x₀ x_k : E) (tnu_k : F)
    (ρ γ_p ε_k D : ℝ) (x : E) : ℝ :=
  perturbedAugSmoothObj f A b x₀ ρ γ_p tnu_k x + (ε_k / (8 * D ^ 2)) * ‖x - x_k‖ ^ 2

/-- Unapplied definitional formula for `ifalmSubSmooth`. -/
theorem ifalmSubSmooth_def (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x₀ x_k : E) (tnu_k : F)
    (ρ γ_p ε_k D : ℝ) : ifalmSubSmooth f A b x₀ x_k tnu_k ρ γ_p ε_k D = fun x ↦
      perturbedAugSmoothObj f A b x₀ ρ γ_p tnu_k x + (ε_k / (8 * D ^ 2)) * ‖x - x_k‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem ifalmSubSmooth_apply (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x₀ x_k : E) (tnu_k : F)
    (ρ γ_p ε_k D : ℝ) (x : E) : ifalmSubSmooth f A b x₀ x_k tnu_k ρ γ_p ε_k D x =
      perturbedAugSmoothObj f A b x₀ ρ γ_p tnu_k x + (ε_k / (8 * D ^ 2)) * ‖x - x_k‖ ^ 2 := by
  rfl

/-- Proximal-gradient stepsize `(2 * (L_f + ρ * ‖A‖ ^ 2) + ifalmSubMu γ_p ε_k D)⁻¹` in Step 2. -/
def ifalmStepSize (L_f ρ : ℝ) (A : E →L[ℝ] F) (γ_p ε_k D : ℝ) : ℝ≥0 :=
  Real.toNNReal (2 * (L_f + ρ * ‖A‖ ^ 2) + ifalmSubMu γ_p ε_k D)⁻¹

/-- Definitional formula for `ifalmStepSize`. -/
theorem ifalmStepSize_def (L_f ρ : ℝ) (A : E →L[ℝ] F) (γ_p ε_k D : ℝ) :
    ifalmStepSize L_f ρ A γ_p ε_k D =
      Real.toNNReal (2 * (L_f + ρ * ‖A‖ ^ 2) + ifalmSubMu γ_p ε_k D)⁻¹ := by rfl

/-- Dual quadratic surrogate `Γ_k^λ(ν)` in the FLOrA embedding (`\eqref{def:dual_Gamma_sc}`). -/
def ifalmDualGamma (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F) (x₀ : E)
    (γ_p γ_d ρ : ℝ) (x_next : E) (tnu_k lam_next : F) (ν : F) : EReal :=
  ((-(symPerturbedLagrangian f A b x₀ 0 γ_p γ_d x_next lam_next + (h x_next).toReal) +
    (2 * ρ)⁻¹ * ‖lam_next - tnu_k‖ ^ 2 + ⟪γ_d • lam_next, ν - lam_next⟫ +
    (1 + γ_d * ρ) / (2 * ρ) * ‖ν - lam_next‖ ^ 2 : ℝ) : EReal)

/-- Unapplied definitional formula for `ifalmDualGamma`. -/
theorem ifalmDualGamma_def (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F) (x₀ : E)
    (γ_p γ_d ρ : ℝ) (x_next : E) (tnu_k lam_next : F) :
    ifalmDualGamma f h A b x₀ γ_p γ_d ρ x_next tnu_k lam_next = fun ν : F ↦
      ((-(symPerturbedLagrangian f A b x₀ 0 γ_p γ_d x_next lam_next + (h x_next).toReal) +
        (2 * ρ)⁻¹ * ‖lam_next - tnu_k‖ ^ 2 + ⟪γ_d • lam_next, ν - lam_next⟫ +
        (1 + γ_d * ρ) / (2 * ρ) * ‖ν - lam_next‖ ^ 2 : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem ifalmDualGamma_apply (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F) (x₀ : E)
    (γ_p γ_d ρ : ℝ) (x_next : E) (tnu_k lam_next : F) (ν : F) :
    ifalmDualGamma f h A b x₀ γ_p γ_d ρ x_next tnu_k lam_next ν =
      ((-(symPerturbedLagrangian f A b x₀ 0 γ_p γ_d x_next lam_next + (h x_next).toReal) +
        (2 * ρ)⁻¹ * ‖lam_next - tnu_k‖ ^ 2 + ⟪γ_d • lam_next, ν - lam_next⟫ +
        (1 + γ_d * ρ) / (2 * ρ) * ‖ν - lam_next‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Strong convexity of `ifalmSubSmooth` on `Set.univ` with modulus `ifalmSubMu γ_p ε_k D`. -/
theorem strongConvexOn_ifalmSubSmooth {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {x₀ x_k : E}
    {tnu_k : F} {ρ γ_p ε_k D : ℝ} (hf_conv : ConvexOn ℝ univ f) (hρ : 0 ≤ ρ)
    (hγ_p : 0 ≤ γ_p) (_ : 0 ≤ ε_k) :
    StrongConvexOn univ (ifalmSubMu γ_p ε_k D) (ifalmSubSmooth f A b x₀ x_k tnu_k ρ γ_p ε_k D) := by
  have hbase := strongConvexOn_iff_convex.1
    (strongConvexOn_perturbedAugSmoothObj (A := A) (b := b) (x0 := x₀) hf_conv hρ hγ_p tnu_k)
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : E ↦
      ifalmSubSmooth f A b x₀ x_k tnu_k ρ γ_p ε_k D x - ifalmSubMu γ_p ε_k D / 2 * ‖x‖ ^ 2) =
      fun x ↦ (perturbedAugSmoothObj f A b x₀ ρ γ_p tnu_k x - γ_p / 2 * ‖x‖ ^ 2) +
        (-(ε_k / (4 * D ^ 2)) * ⟪x, x_k⟫ + (ε_k / (8 * D ^ 2)) * ‖x_k‖ ^ 2) := by
    ext x; rw [ifalmSubSmooth_apply, ifalmSubMu_apply, norm_sub_sq_real x x_k]; ring
  have hlin : ConvexOn ℝ univ
      (fun x : E ↦ -(ε_k / (4 * D ^ 2)) * ⟪x, x_k⟫ + (ε_k / (8 * D ^ 2)) * ‖x_k‖ ^ 2) :=
    ConvexOn.add_const (f := fun x : E ↦ -(ε_k / (4 * D ^ 2)) * ⟪x, x_k⟫)
      ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
        simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]; linarith⟩ _
  exact heq ▸ hbase.add hlin

private lemma ifalmStepSize_pos {L_f ρ γ_p ε_k D : ℝ} (hL_f : 0 ≤ L_f) (hρ : 0 ≤ ρ)
    (hγ_p : 0 < γ_p) (hε_k : 0 ≤ ε_k) (A : E →L[ℝ] F) :
    0 < ifalmStepSize L_f ρ A γ_p ε_k D := by
  rw [ifalmStepSize_def, Real.toNNReal_pos, inv_pos, ifalmSubMu_apply]; positivity

private lemma hasFDerivAt_quad_sub_const (c : ℝ) (x_k x : E) :
    HasFDerivAt (fun z : E ↦ c / 2 * ‖z - x_k‖ ^ 2) (innerSL ℝ (c • (x - x_k))) x := by
  refine (((hasStrictFDerivAt_norm_sq (x - x_k)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const x_k)).const_mul (c / 2)).congr_fderiv ?_
  ext v; simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, real_inner_smul_left]; ring

variable [CompleteSpace E] [CompleteSpace F]

/-- Gradient of the regularized smooth inner subproblem objective `ifalmSubSmooth`. -/
def ifalmSubGrad (grad_f : E → E) (A : E →L[ℝ] F) (b : F) (x₀ x_k : E) (tnu_k : F)
    (ρ γ_p ε_k D : ℝ) (x : E) : E :=
  grad_f x + γ_p • (x - x₀) + A.adjoint tnu_k + ρ • A.adjoint (A x - b) +
    (ε_k / (4 * D ^ 2)) • (x - x_k)

/-- Unapplied definitional formula for `ifalmSubGrad`. -/
theorem ifalmSubGrad_def (grad_f : E → E) (A : E →L[ℝ] F) (b : F) (x₀ x_k : E) (tnu_k : F)
    (ρ γ_p ε_k D : ℝ) : ifalmSubGrad grad_f A b x₀ x_k tnu_k ρ γ_p ε_k D = fun x ↦
      grad_f x + γ_p • (x - x₀) + A.adjoint tnu_k + ρ • A.adjoint (A x - b) +
        (ε_k / (4 * D ^ 2)) • (x - x_k) := by rfl

@[simp, grind =]
theorem ifalmSubGrad_apply (grad_f : E → E) (A : E →L[ℝ] F) (b : F) (x₀ x_k : E) (tnu_k : F)
    (ρ γ_p ε_k D : ℝ) (x : E) : ifalmSubGrad grad_f A b x₀ x_k tnu_k ρ γ_p ε_k D x =
      grad_f x + γ_p • (x - x₀) + A.adjoint tnu_k + ρ • A.adjoint (A x - b) +
        (ε_k / (4 * D ^ 2)) • (x - x_k) := by rfl

/-- Lipschitz gradient regularity of `ifalmSubSmooth` on real Hilbert spaces. -/
theorem hasLipschitzGrad_ifalmSubSmooth {L_f ρ γ_p ε_k D : ℝ} {f : E → ℝ} {grad_f : E → E}
    {A : E →L[ℝ] F} {b : F} {x₀ x_k : E} {tnu_k : F}
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hρ : 0 ≤ ρ) (hγ_p : 0 ≤ γ_p)
    (hε_k : 0 ≤ ε_k) : TauCeti.HasLipschitzGrad ((L_f + ρ * ‖A‖ ^ 2) + ifalmSubMu γ_p ε_k D)
      (ifalmSubSmooth f A b x₀ x_k tnu_k ρ γ_p ε_k D)
      (ifalmSubGrad grad_f A b x₀ x_k tnu_k ρ γ_p ε_k D) := by
  have hbase := hasLipschitzGrad_perturbedAugSmoothObj (A := A) (b := b) (x0 := x₀)
    hf_lip hρ hγ_p tnu_k
  set c := ε_k / (4 * D ^ 2)
  refine ⟨add_nonneg (add_nonneg hf_lip.nonneg (mul_nonneg hρ (sq_nonneg ‖A‖)))
      (by rw [ifalmSubMu_apply]; positivity), fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hfun : ifalmSubSmooth f A b x₀ x_k tnu_k ρ γ_p ε_k D =
        fun z ↦ perturbedAugSmoothObj f A b x₀ ρ γ_p tnu_k z + c / 2 * ‖z - x_k‖ ^ 2 := by
      ext z; rw [ifalmSubSmooth_apply]; dsimp only [c]; ring
    rw [hfun, ifalmSubGrad_apply, map_add]
    exact (hbase.hasFDerivAt x).add (hasFDerivAt_quad_sub_const c x_k x)
  · rw [ifalmSubGrad_apply, ifalmSubGrad_apply, show (grad_f x + γ_p • (x - x₀) + A.adjoint tnu_k +
          ρ • A.adjoint (A x - b) + c • (x - x_k)) - (grad_f y + γ_p • (y - x₀) +
          A.adjoint tnu_k + ρ • A.adjoint (A y - b) + c • (y - x_k)) = ((grad_f x + γ_p • (x - x₀)
          + A.adjoint tnu_k + ρ • A.adjoint (A x - b)) - (grad_f y + γ_p • (y - x₀) +
          A.adjoint tnu_k + ρ • A.adjoint (A y - b))) + c • (x - y) by module]
    calc ‖_‖ ≤ ‖(grad_f x + γ_p • (x - x₀) + A.adjoint tnu_k + ρ • A.adjoint (A x - b)) -
            (grad_f y + γ_p • (y - x₀) + A.adjoint tnu_k + ρ • A.adjoint (A y - b))‖ +
          ‖c • (x - y)‖ := norm_add_le _ _
      _ ≤ (L_f + ρ * ‖A‖ ^ 2 + γ_p) * ‖x - y‖ + c * ‖x - y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by dsimp only [c]; positivity)]
          exact add_le_add (hbase.lipschitz x y) le_rfl
      _ = ((L_f + ρ * ‖A‖ ^ 2) + ifalmSubMu γ_p ε_k D) * ‖x - y‖ := by
          rw [ifalmSubMu_apply]; dsimp only [c]; ring

/-- Single outer step relation of Algorithm 4 at iteration `k`. -/
def IsIfalmStep (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] F) (b : F) (x₀ : E)
    (L_f D ρ γ_p γ_d ε₀ α σ ε : ℝ) (k : ℕ) (tx_k x_next : E)
    (nu_k lam_k tnu_k nu_next lam_next : F) : Prop :=
  let η_k := ifalmStepSize L_f ρ A γ_p (ifalmTol ε₀ α σ ρ ε k) D
  let g_L := fun z : E ↦ grad_f z + γ_p • (z - x₀) + A.adjoint tnu_k + ρ • A.adjoint (A z - b)
  tnu_k = floraTildeX γ_d ρ k nu_k lam_k ∧
    ‖TauCeti.gradMapping g_L h η_k tx_k‖ ≤ ifalmTol ε₀ α σ ρ ε k / (2 * D) ∧
    x_next = TauCeti.proxGradStep g_L h η_k tx_k ∧
    lam_next = tnu_k + ρ • (A x_next - b) ∧ nu_next = ifalmNextNu γ_d ρ k nu_k tnu_k lam_next

/-- Definitional unfolding of `IsIfalmStep`. -/
theorem isIfalmStep_def (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] F) (b : F) (x₀ : E)
    (L_f D ρ γ_p γ_d ε₀ α σ ε : ℝ) (k : ℕ) (tx_k x_next : E)
    (nu_k lam_k tnu_k nu_next lam_next : F) :
    IsIfalmStep grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε k tx_k x_next nu_k lam_k tnu_k
        nu_next lam_next =
      (let η_k := ifalmStepSize L_f ρ A γ_p (ifalmTol ε₀ α σ ρ ε k) D
      let g_L := fun z : E ↦ grad_f z + γ_p • (z - x₀) + A.adjoint tnu_k + ρ • A.adjoint (A z - b)
      tnu_k = floraTildeX γ_d ρ k nu_k lam_k ∧
        ‖TauCeti.gradMapping g_L h η_k tx_k‖ ≤ ifalmTol ε₀ α σ ρ ε k / (2 * D) ∧
        x_next = TauCeti.proxGradStep g_L h η_k tx_k ∧
        lam_next = tnu_k + ρ • (A x_next - b) ∧
        nu_next = ifalmNextNu γ_d ρ k nu_k tnu_k lam_next) := by rfl

@[simp, grind =]
theorem isIfalmStep_iff {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {x₀ : E}
    {L_f D ρ γ_p γ_d ε₀ α σ ε : ℝ} {k : ℕ} {tx_k x_next : E}
    {nu_k lam_k tnu_k nu_next lam_next : F} :
    IsIfalmStep grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε k tx_k x_next nu_k lam_k tnu_k
        nu_next lam_next ↔
      tnu_k = floraTildeX γ_d ρ k nu_k lam_k ∧
        ‖TauCeti.gradMapping (fun z : E ↦
          grad_f z + γ_p • (z - x₀) + A.adjoint tnu_k + ρ • A.adjoint (A z - b))
          h (ifalmStepSize L_f ρ A γ_p (ifalmTol ε₀ α σ ρ ε k) D) tx_k‖ ≤
          ifalmTol ε₀ α σ ρ ε k / (2 * D) ∧
        x_next = TauCeti.proxGradStep (fun z : E ↦
          grad_f z + γ_p • (z - x₀) + A.adjoint tnu_k + ρ • A.adjoint (A z - b))
          h (ifalmStepSize L_f ρ A γ_p (ifalmTol ε₀ α σ ρ ε k) D) tx_k ∧
        lam_next = tnu_k + ρ • (A x_next - b) ∧
        nu_next = ifalmNextNu γ_d ρ k nu_k tnu_k lam_next := by rfl

/-- Finite `K`-step prefix of Algorithm 4. -/
def IsIfalmPrefix (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] F) (b : F) (x₀ : E)
    (L_f D ρ γ_p γ_d ε₀ α σ ε : ℝ) (x tx : ℕ → E) (nu lam tnu : ℕ → F) (K : ℕ) : Prop :=
  0 < ρ ∧ 0 < γ_d ∧ 0 < ε ∧ ε ≤ ε₀ ∧ 0 < σ ∧ σ < 1 ∧ 4 * σ * ρ * ε ≤ 1 ∧ 0 ≤ α ∧
    α < (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2 ∧ 1 ≤ D ∧ γ_p = ε / (2 * D) ∧ x 0 = x₀ ∧
    lam 0 = 0 ∧ nu 0 = 0 ∧ ∀ k < K, IsIfalmStep grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε k
      (tx k) (x (k + 1)) (nu k) (lam k) (tnu k) (nu (k + 1)) (lam (k + 1))

/-- Definitional unfolding of `IsIfalmPrefix`. -/
theorem isIfalmPrefix_def (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] F) (b : F) (x₀ : E)
    (L_f D ρ γ_p γ_d ε₀ α σ ε : ℝ) (x tx : ℕ → E) (nu lam tnu : ℕ → F) (K : ℕ) :
    IsIfalmPrefix grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε x tx nu lam tnu K =
      (0 < ρ ∧ 0 < γ_d ∧ 0 < ε ∧ ε ≤ ε₀ ∧ 0 < σ ∧ σ < 1 ∧ 4 * σ * ρ * ε ≤ 1 ∧ 0 ≤ α ∧
        α < (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2 ∧ 1 ≤ D ∧ γ_p = ε / (2 * D) ∧ x 0 = x₀ ∧
        lam 0 = 0 ∧ nu 0 = 0 ∧ ∀ k < K, IsIfalmStep grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε k
          (tx k) (x (k + 1)) (nu k) (lam k) (tnu k) (nu (k + 1)) (lam (k + 1))) := by rfl

@[simp, grind =]
theorem isIfalmPrefix_iff {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {x₀ : E}
    {L_f D ρ γ_p γ_d ε₀ α σ ε : ℝ} {x tx : ℕ → E} {nu lam tnu : ℕ → F} {K : ℕ} :
    IsIfalmPrefix grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε x tx nu lam tnu K ↔
      0 < ρ ∧ 0 < γ_d ∧ 0 < ε ∧ ε ≤ ε₀ ∧ 0 < σ ∧ σ < 1 ∧ 4 * σ * ρ * ε ≤ 1 ∧ 0 ≤ α ∧
        α < (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2 ∧ 1 ≤ D ∧ γ_p = ε / (2 * D) ∧ x 0 = x₀ ∧
        lam 0 = 0 ∧ nu 0 = 0 ∧ ∀ k < K, IsIfalmStep grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε k
          (tx k) (x (k + 1)) (nu k) (lam k) (tnu k) (nu (k + 1)) (lam (k + 1)) := by rfl

/-- Termination predicate in Step 4 of Algorithm 4. -/
def IsIfalmStop (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] F) (b : F) (x₀ : E)
    (L_f D ρ γ_p ε₀ α σ ε : ℝ) (k : ℕ) (tx_k x_next : E) (tnu_k : F) : Prop :=
  ‖TauCeti.gradMapping (fun z : E ↦
      grad_f z + γ_p • (z - x₀) + A.adjoint tnu_k + ρ • A.adjoint (A z - b))
    h (ifalmStepSize L_f ρ A γ_p (ifalmTol ε₀ α σ ρ ε k) D) tx_k‖ ≤ ε / 4 ∧ ‖A x_next - b‖ ≤ ε

/-- Definitional unfolding of `IsIfalmStop`. -/
theorem isIfalmStop_def (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] F) (b : F) (x₀ : E)
    (L_f D ρ γ_p ε₀ α σ ε : ℝ) (k : ℕ) (tx_k x_next : E) (tnu_k : F) :
    IsIfalmStop grad_f h A b x₀ L_f D ρ γ_p ε₀ α σ ε k tx_k x_next tnu_k =
      (‖TauCeti.gradMapping (fun z : E ↦
        grad_f z + γ_p • (z - x₀) + A.adjoint tnu_k + ρ • A.adjoint (A z - b))
        h (ifalmStepSize L_f ρ A γ_p (ifalmTol ε₀ α σ ρ ε k) D) tx_k‖ ≤ ε / 4 ∧
        ‖A x_next - b‖ ≤ ε) := by rfl

@[simp, grind =]
theorem isIfalmStop_iff {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {x₀ : E}
    {L_f D ρ γ_p ε₀ α σ ε : ℝ} {k : ℕ} {tx_k x_next : E} {tnu_k : F} :
    IsIfalmStop grad_f h A b x₀ L_f D ρ γ_p ε₀ α σ ε k tx_k x_next tnu_k ↔
      ‖TauCeti.gradMapping (fun z : E ↦
        grad_f z + γ_p • (z - x₀) + A.adjoint tnu_k + ρ • A.adjoint (A z - b))
        h (ifalmStepSize L_f ρ A γ_p (ifalmTol ε₀ α σ ρ ε k) D) tx_k‖ ≤ ε / 4 ∧
        ‖A x_next - b‖ ≤ ε := by rfl

private lemma exists_mem_subdifferential_symPerturbedLagrangian_of_norm_gradMapping_le
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {L_f D ρ γ_p γ_d ε_k δ : ℝ} {x₀ tx_k : E} {tnu_k : F}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hρ : 0 ≤ ρ) (hγ_p : 0 < γ_p)
    (hε_k : 0 ≤ ε_k) (hgrad : ‖TauCeti.gradMapping (fun z : E ↦
      grad_f z + γ_p • (z - x₀) + A.adjoint tnu_k + ρ • A.adjoint (A z - b))
      h (ifalmStepSize L_f ρ A γ_p ε_k D) tx_k‖ ≤ δ / 2) :
    let grad_Lpt := fun z : E ↦
      grad_f z + γ_p • (z - x₀) + A.adjoint tnu_k + ρ • A.adjoint (A z - b)
    let x_next := TauCeti.proxGradStep grad_Lpt h (ifalmStepSize L_f ρ A γ_p ε_k D) tx_k
    let lam_next := tnu_k + ρ • (A x_next - b)
    h x_next ≠ ⊤ ∧ ∃ v ∈ TauCeti.subdifferential (innerₗ E) (TauCeti.erealCompositeObj
      (fun z : E ↦ symPerturbedLagrangian f A b x₀ 0 γ_p γ_d z lam_next) h) x_next, ‖v‖ ≤ δ := by
  dsimp only
  set η := ifalmStepSize L_f ρ A γ_p ε_k D
  set grad_Lpt := fun z : E ↦
    grad_f z + γ_p • (z - x₀) + A.adjoint tnu_k + ρ • A.adjoint (A z - b)
  set x_next := TauCeti.proxGradStep grad_Lpt h η tx_k
  set lam_next := tnu_k + ρ • (A x_next - b)
  have hη : 0 < η := ifalmStepSize_pos hf_lip.nonneg hρ hγ_p hε_k A
  have hden : 0 < 2 * (L_f + ρ * ‖A‖ ^ 2) + ifalmSubMu γ_p ε_k D := by
    rw [ifalmSubMu_apply]; positivity [hf_lip.nonneg]
  have hηM : (η : ℝ) * ((L_f + γ_p) + ρ * ‖A‖ ^ 2) ≤ 1 := by
    dsimp only [η]; rw [ifalmStepSize_def, Real.coe_toNNReal _ (inv_nonneg.2 hden.le),
      inv_mul_le_iff₀ hden, mul_one, ifalmSubMu_apply]
    linarith [show 0 ≤ L_f + ρ * ‖A‖ ^ 2 by positivity [hf_lip.nonneg],
      show 0 ≤ ε_k / (4 * D ^ 2) by positivity]
  obtain ⟨w, hw, _, hw_norm⟩ := exists_mem_subdifferential_linearLagrangian_of_norm_gradMapping_le
    hh (convexOn_perturbedSmoothObj hf_conv hγ_p.le) (hasLipschitzGrad_perturbedSmoothObj hf_lip
    hγ_p.le) hρ hη hηM tnu_k (by simpa only [perturbedSmoothGrad_apply] using hgrad)
  have hx_eq : TauCeti.proxGradStep (fun z : E ↦ perturbedSmoothGrad grad_f x₀ γ_p z +
      A.adjoint tnu_k + ρ • A.adjoint (A z - b)) h η tx_k = x_next := by
    simp only [x_next, grad_Lpt, perturbedSmoothGrad_apply]
  rw [hx_eq] at hw hw_norm
  have hlag_conv : ConvexOn ℝ univ (fun z : E ↦
      linearLagrangian (perturbedSmoothObj f x₀ γ_p) A b z lam_next) := by
    simpa only [linearAugLagrangian_eq_linearLagrangian_add, zero_div, zero_mul, add_zero] using
      convexOn_linearAugLagrangian_univ (A := A) (b := b)
        (convexOn_perturbedSmoothObj hf_conv hγ_p.le) le_rfl lam_next
  have hpert_conv : ConvexOn ℝ univ
      (fun z : E ↦ symPerturbedLagrangian f A b x₀ 0 γ_p γ_d z lam_next) :=
    ⟨convex_univ, fun y _ z _ a c ha hc hac ↦ by
      have hb := hlag_conv.2 (mem_univ y) (mem_univ z) ha hc hac
      simp only [symPerturbedLagrangian_apply, smul_eq_mul] at hb ⊢
      calc linearLagrangian (perturbedSmoothObj f x₀ γ_p) A b (a • y + c • z) lam_next -
            γ_d / 2 * ‖lam_next - 0‖ ^ 2
          ≤ (a * linearLagrangian (perturbedSmoothObj f x₀ γ_p) A b y lam_next +
              c * linearLagrangian (perturbedSmoothObj f x₀ γ_p) A b z lam_next) -
              (a + c) * (γ_d / 2 * ‖lam_next - 0‖ ^ 2) := by
              rw [hac, one_mul]; exact sub_le_sub_right hb _
        _ = a * (linearLagrangian (perturbedSmoothObj f x₀ γ_p) A b y lam_next -
                γ_d / 2 * ‖lam_next - 0‖ ^ 2) +
              c * (linearLagrangian (perturbedSmoothObj f x₀ γ_p) A b z lam_next -
                γ_d / 2 * ‖lam_next - 0‖ ^ 2) := by ring⟩
  have hpert_deriv : ∀ z : E,
      HasFDerivAt (fun y : E ↦ symPerturbedLagrangian f A b x₀ 0 γ_p γ_d y lam_next)
        (innerSL ℝ (perturbedSmoothGrad grad_f x₀ γ_p z + A.adjoint lam_next)) z := fun z ↦ by
    simpa only [symPerturbedLagrangian_apply, perturbedAugSmoothObj_def,
      linearAugLagrangian_eq_linearLagrangian_add, zero_div, zero_mul, add_zero, zero_smul,
      perturbedSmoothGrad_apply] using ((hasLipschitzGrad_perturbedAugSmoothObj (A := A) (b := b)
      (x0 := x₀) hf_lip le_rfl hγ_p.le lam_next).hasFDerivAt z).sub_const
      (γ_d / 2 * ‖lam_next - 0‖ ^ 2)
  refine ⟨TauCeti.apply_proxGradStep_ne_top grad_Lpt hh.isProper hh.lowerSemicontinuous
      hh.convex_epigraph hη tx_k,
    w + perturbedSmoothGrad grad_f x₀ γ_p x_next + A.adjoint lam_next, ?_, hw_norm⟩
  rw [mem_subdifferential_erealCompositeObj_iff hh.isProper hh.convex_epigraph hpert_conv
    hpert_deriv]; convert hw using 1; abel

/-- If `IsIfalmStop` holds at an `IsIfalmStep` iterate, `(x_next, lam_next)` is an
`ε`-primal-dual solution (`IsEpsPrimalDualSol`). -/
theorem isEpsPrimalDualSol_of_isIfalmStop
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {x₀ : E}
    {L_f D ρ γ_p γ_d ε₀ α σ ε : ℝ} {k : ℕ} {tx_k x_next : E}
    {nu_k lam_k tnu_k nu_next lam_next : F} (hh : IsClosedProperConvex h)
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hD_pos : 0 < D) (hε : 0 < ε) (hx₀ : h x₀ ≠ ⊤)
    (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D) (hρ : 0 ≤ ρ) (hγ_p : γ_p = ε / (2 * D))
    (hε_k : 0 ≤ ifalmTol ε₀ α σ ρ ε k) (hstep : IsIfalmStep grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀
      α σ ε k tx_k x_next nu_k lam_k tnu_k nu_next lam_next)
    (hstop : IsIfalmStop grad_f h A b x₀ L_f D ρ γ_p ε₀ α σ ε k tx_k x_next tnu_k) :
    IsEpsPrimalDualSol grad_f h A b ε x_next lam_next := by
  obtain ⟨_, _, hx_eq, hlam_eq, _⟩ := isIfalmStep_iff.1 hstep
  obtain ⟨hgrad, hfeas⟩ := isIfalmStop_iff.1 hstop
  obtain ⟨_, v, hv_mem, hv_norm⟩ :=
    exists_mem_subdifferential_symPerturbedLagrangian_of_norm_gradMapping_le (γ_d := γ_d)
      (δ := ε / 2) hh hf_conv hf_lip hρ (by rw [hγ_p]; positivity) hε_k (hgrad.trans (by linarith))
  rw [← hx_eq] at hv_mem; rw [← hlam_eq] at hv_mem
  exact isEpsPrimalDualSol_of_perturbed hh hf_conv hf_lip hD_pos hε hx₀ hD hγ_p hv_mem hv_norm
    hfeas

end IfalmSubproblem

/-! ### 2. Inner ACG complexity (`\label{prop:alm_inner_complexity_sc}`, `\eqref{cmplx:inner_aalm}`)
-/

section IfalmInnerComplexity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Explicit inner ACG iteration bound sufficient for Step 2 of Algorithm 4. -/
def ifalmInnerBound (L_f ρ A_norm D γ_p ε_k : ℝ) : ℕ :=
  let L := L_f + ρ * A_norm ^ 2; let μ := ifalmSubMu γ_p ε_k D
  1 + ⌈Real.log (max 1 (8 * Real.sqrt 2 * (2 * L + μ) * D ^ 2 / ε_k)) /
    Real.log (1 + Real.sqrt (μ / (2 * L)) / 2)⌉₊

/-- Definitional formula for `ifalmInnerBound`. -/
theorem ifalmInnerBound_def (L_f ρ A_norm D γ_p ε_k : ℝ) :
    ifalmInnerBound L_f ρ A_norm D γ_p ε_k = let L := L_f + ρ * A_norm ^ 2
      let μ := ifalmSubMu γ_p ε_k D
      1 + ⌈Real.log (max 1 (8 * Real.sqrt 2 * (2 * L + μ) * D ^ 2 / ε_k)) /
        Real.log (1 + Real.sqrt (μ / (2 * L)) / 2)⌉₊ := by rfl

/-- `ifalmInnerBound` is always at least `1`. -/
theorem ifalmInnerBound_pos (L_f ρ A_norm D γ_p ε_k : ℝ) :
    1 ≤ ifalmInnerBound L_f ρ A_norm D γ_p ε_k := by
  rw [ifalmInnerBound_def]; exact Nat.le_add_right 1 _

/-- Any ACG iteration `j ≥ ifalmInnerBound ...` meets the Step 2 gradient-mapping criterion
`≤ ε_k / (2 * D)`. -/
theorem acgTildeX_norm_gradMapping_le_of_ifalmInnerBound [CompleteSpace E] [CompleteSpace F]
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {x₀ x_k : E}
    {tnu_k : F} {L_f D ρ γ_p ε_k : ℝ} {j : ℕ} (hh : IsClosedProperConvex h)
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hρ : 0 ≤ ρ)
    (hL : 0 < L_f + ρ * ‖A‖ ^ 2) (hγ_p : 0 < γ_p) (hD_pos : 0 < D) (hε_k : 0 < ε_k)
    (hx_k : h x_k ≠ ⊤) (hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D)
    (hj : ifalmInnerBound L_f ρ ‖A‖ D γ_p ε_k ≤ j) :
    let L := L_f + ρ * ‖A‖ ^ 2; let μ := ifalmSubMu γ_p ε_k D
    let g := ifalmSubSmooth f A b x₀ x_k tnu_k ρ γ_p ε_k D
    let grad_g := ifalmSubGrad grad_f A b x₀ x_k tnu_k ρ γ_p ε_k D
    let grad_Lpt := fun z : E ↦ grad_f z + γ_p • (z - x₀) + A.adjoint tnu_k +
      ρ • A.adjoint (A z - b)
    ‖TauCeti.gradMapping grad_Lpt h (ifalmStepSize L_f ρ A γ_p ε_k D)
      (acgTildeX g grad_g h L μ x_k (j - 1))‖ ≤ ε_k / (2 * D) := by
  dsimp only
  set L := L_f + ρ * ‖A‖ ^ 2; set μ := ifalmSubMu γ_p ε_k D
  set g := ifalmSubSmooth f A b x₀ x_k tnu_k ρ γ_p ε_k D
  set grad_g := ifalmSubGrad grad_f A b x₀ x_k tnu_k ρ γ_p ε_k D
  set η := ifalmStepSize L_f ρ A γ_p ε_k D
  have hμ_pos : 0 < μ := by dsimp only [μ]; rw [ifalmSubMu_apply]; positivity
  have hg_sc := strongConvexOn_ifalmSubSmooth (A := A) (b := b) (x₀ := x₀) (x_k := x_k)
    (tnu_k := tnu_k) (D := D) hf_conv hρ hγ_p.le hε_k.le
  have hg_lip := hasLipschitzGrad_ifalmSubSmooth (A := A) (b := b) (x₀ := x₀) (x_k := x_k)
    (tnu_k := tnu_k) (D := D) hf_lip hρ hγ_p.le hε_k.le
  obtain ⟨xStar, ⟨hxStar_top, hxStar_min⟩, _⟩ := (IsClosedProperStrongConvex.erealCompositeObj
    hμ_pos.le hg_sc hg_lip.continuous hh).existsUnique_isMin hμ_pos
  have hj1 : 1 ≤ j := (ifalmInnerBound_pos L_f ρ ‖A‖ D γ_p ε_k).trans hj
  have hgrad_acg := acg_gradMapping_norm_le hh hL hμ_pos.le hg_sc hg_lip hx_k hxStar_min hj1
  change ‖TauCeti.gradMapping grad_g h η (acgTildeX g grad_g h L μ x_k (j - 1))‖ ≤
    (2 * L + μ) * ‖xStar - x_k‖ / Real.sqrt (L * acgACum L μ j) at hgrad_acg
  set q := 1 + Real.sqrt (μ / (2 * L)) / 2
  have hq_gt : 1 < q := by
    dsimp only [q]; linarith [Real.sqrt_pos.2 (div_pos hμ_pos (by positivity : 0 < 2 * L))]
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt
  set M := max 1 (8 * Real.sqrt 2 * (2 * L + μ) * D ^ 2 / ε_k)
  have hceil : ⌈Real.log M / Real.log q⌉₊ ≤ j - 1 := by
    rw [ifalmInnerBound_def] at hj; change 1 + ⌈Real.log M / Real.log q⌉₊ ≤ j at hj; omega
  have hlog_pow : Real.log M ≤ Real.log (q ^ (j - 1)) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ (Real.log_pos hq_gt)).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hceil))
  have hpow_ge : M ≤ q ^ (j - 1) :=
    (Real.log_le_log_iff (zero_lt_one.trans_le (le_max_left _ _)) (pow_pos hq_pos _)).1 hlog_pow
  have hA_exp : (2 * L)⁻¹ * q ^ (2 * (j - 1)) ≤ acgACum L μ j := by
    rw [← Nat.sub_add_cancel hj1]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans
      (acgACum_ge_max hL hμ_pos.le (j - 1))
  have hsqrt_LA : 1 / Real.sqrt 2 * q ^ (j - 1) ≤ Real.sqrt (L * acgACum L μ j) := by
    have hsq : (2⁻¹ : ℝ) * (q ^ (j - 1)) ^ 2 ≤ L * acgACum L μ j := by
      calc (2⁻¹ : ℝ) * (q ^ (j - 1)) ^ 2
          = L * ((2 * L)⁻¹ * q ^ (2 * (j - 1))) := by
            rw [mul_comm 2 (j - 1), pow_mul]; field_simp [hL.ne']
        _ ≤ L * acgACum L μ j := mul_le_mul_of_nonneg_left hA_exp hL.le
    calc 1 / Real.sqrt 2 * q ^ (j - 1)
        = Real.sqrt ((2⁻¹ : ℝ) * (q ^ (j - 1)) ^ 2) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_inv, Real.sqrt_sq (pow_nonneg hq_pos.le _),
            one_div]
      _ ≤ Real.sqrt (L * acgACum L μ j) := Real.sqrt_le_sqrt hsq
  have hsqrt_pos : 0 < 1 / Real.sqrt 2 * q ^ (j - 1) := by positivity
  have hdiv_le : (2 * L + μ) * D / (1 / Real.sqrt 2 * q ^ (j - 1)) ≤ ε_k / (8 * D) := by
    rw [div_le_div_iff₀ hsqrt_pos (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hpow_ge)
      (by positivity : 0 ≤ 1 / Real.sqrt 2 * ε_k)
    have h2 : 1 / Real.sqrt 2 * ε_k * (8 * Real.sqrt 2 * (2 * L + μ) * D ^ 2 / ε_k) =
        (2 * L + μ) * D * (8 * D) := by field_simp [(Real.sqrt_pos.2 two_pos).ne', hε_k.ne']
    linarith
  have hgrad_sub : ‖TauCeti.gradMapping grad_g h η (acgTildeX g grad_g h L μ x_k (j - 1))‖ ≤
      ε_k / (8 * D) := hgrad_acg.trans ((div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
    (hD xStar x_k (TauCeti.erealCompositeObj_eq_top_iff.not.1 hxStar_top) hx_k) (by positivity))
    hsqrt_pos hsqrt_LA).trans hdiv_le)
  have hden_pos : 0 < 2 * L + μ := by positivity
  have hηγ : (η : ℝ) * (ε_k / (4 * D ^ 2)) ≤ 1 := by
    dsimp only [η]; rw [ifalmStepSize_def, Real.coe_toNNReal _ (inv_nonneg.2 hden_pos.le),
      inv_mul_le_iff₀ hden_pos, mul_one]
    linarith [show ε_k / (4 * D ^ 2) ≤ μ by dsimp only [μ]; rw [ifalmSubMu_apply]; linarith]
  have hgrad_eq : grad_g = fun z ↦
      (grad_f z + γ_p • (z - x₀) + A.adjoint tnu_k + ρ • A.adjoint (A z - b)) +
        (ε_k / (4 * D ^ 2)) • (z - x_k) := by ext z; simp only [grad_g, ifalmSubGrad_apply]
  rw [hgrad_eq] at hgrad_sub
  exact norm_gradMapping_le_div_two_mul_of_add_quad_le hh
    (ifalmStepSize_pos hf_lip.nonneg hρ hγ_p hε_k.le A) hD_pos (by positivity) hηγ le_rfl hD hx_k
    hgrad_sub

/-- Explicit `O~(1 + √D * (√L_f + √ρ * ‖A‖) / √ε)` upper bound on `ifalmInnerBound`
(`\eqref{cmplx:inner_aalm}`). -/
theorem ifalmInnerBound_le {L_f ρ A_norm D γ_p ε₀ α σ ε : ℝ} {k : ℕ}
    (hL_f : 0 ≤ L_f) (hρ : 0 < ρ) (hA : 0 ≤ A_norm) (hL : 0 < L_f + ρ * A_norm ^ 2)
    (hD : 0 < D) (hσ : 0 < σ) (hε : 0 < ε) (hε₀ : 0 ≤ ε₀) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hγ_p : γ_p = ε / (2 * D)) :
    let L := L_f + ρ * A_norm ^ 2
    let M_max := max 1 (64 * Real.sqrt 2 * (2 * L + ε / (2 * D) +
      (7 * ε₀ + σ * ρ * ε ^ 2) / (32 * D ^ 2)) * D ^ 2 / (σ * ρ * ε ^ 2))
    (ifalmInnerBound L_f ρ A_norm D γ_p (ifalmTol ε₀ α σ ρ ε k) : ℝ) ≤
      2 + (1 + 4 * Real.sqrt D * (Real.sqrt L_f + Real.sqrt ρ * A_norm) / Real.sqrt ε) *
        Real.log M_max := by
  dsimp only
  set L := L_f + ρ * A_norm ^ 2; set ε_k := ifalmTol ε₀ α σ ρ ε k
  set μ := ifalmSubMu γ_p ε_k D; set s := Real.sqrt (μ / (2 * L))
  set M_k := max 1 (8 * Real.sqrt 2 * (2 * L + μ) * D ^ 2 / ε_k)
  set M_max := max 1 (64 * Real.sqrt 2 * (2 * L + ε / (2 * D) +
    (7 * ε₀ + σ * ρ * ε ^ 2) / (32 * D ^ 2)) * D ^ 2 / (σ * ρ * ε ^ 2))
  have hε_k_lb : σ * ρ * ε ^ 2 / 8 ≤ ε_k := by
    rw [show ε_k = _ from ifalmTol_apply _ _ _ _ _ _]
    linarith [show 0 ≤ 7 * ε₀ * α ^ k by positivity]
  have hε_k_ub : ε_k ≤ (7 * ε₀ + σ * ρ * ε ^ 2) / 8 := by
    rw [show ε_k = _ from ifalmTol_apply _ _ _ _ _ _]; nlinarith [pow_le_one₀ (n := k) hα0 hα1]
  have hμ_lb : ε / (2 * D) ≤ μ := by
    dsimp only [μ]; rw [ifalmSubMu_apply, hγ_p]
    linarith [show 0 ≤ ε_k / (4 * D ^ 2) by positivity [lt_of_lt_of_le (by positivity) hε_k_lb]]
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ_lb
  have hμ_ub : μ ≤ ε / (2 * D) + (7 * ε₀ + σ * ρ * ε ^ 2) / (32 * D ^ 2) := by
    dsimp only [μ]; rw [ifalmSubMu_apply, hγ_p]
    have h1 := div_le_div_of_nonneg_right hε_k_ub (by positivity : 0 ≤ 4 * D ^ 2)
    have h1' : (7 * ε₀ + σ * ρ * ε ^ 2) / 8 / (4 * D ^ 2) =
        (7 * ε₀ + σ * ρ * ε ^ 2) / (32 * D ^ 2) := by ring
    linarith
  have hM_le : M_k ≤ M_max := max_le_max_left 1 <| by
    have : 2 * L + μ ≤ 2 * L + ε / (2 * D) + (7 * ε₀ + σ * ρ * ε ^ 2) / (32 * D ^ 2) := by
      linarith
    have hnum : 8 * Real.sqrt 2 * (2 * L + μ) * D ^ 2 ≤ 8 * Real.sqrt 2 * (2 * L + ε / (2 * D) +
        (7 * ε₀ + σ * ρ * ε ^ 2) / (32 * D ^ 2)) * D ^ 2 := by gcongr
    exact (div_le_div₀ (by positivity) hnum (by positivity : 0 < σ * ρ * ε ^ 2 / 8)
      hε_k_lb).trans_eq (by ring)
  have hlog_M_le := (Real.log_le_log_iff (zero_lt_one.trans_le (le_max_left _ _))
    ((zero_lt_one.trans_le (le_max_left _ _)).trans_le hM_le)).2 hM_le
  have hlog_M_nn : 0 ≤ Real.log M_k := Real.log_nonneg (le_max_left _ _)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (div_pos hμ_pos (by positivity))
  have hlog_q_lb : s / (2 + s) ≤ Real.log (1 + s / 2) := by
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + s / 2)⁻¹)
    rw [Real.log_inv] at hlog
    have hrw : 1 - (1 + s / 2)⁻¹ = s / (2 + s) := by
      field_simp [(by positivity : 1 + s / 2 ≠ 0)]; ring
    linarith
  have hinv_log_q : (Real.log (1 + s / 2))⁻¹ ≤ 1 + 2 / s :=
    (inv_anti₀ (by positivity) hlog_q_lb).trans_eq (by field_simp [hs_pos.ne']; ring)
  have hsqrt_L_le : Real.sqrt L ≤ Real.sqrt L_f + Real.sqrt ρ * A_norm := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hcross : 0 ≤ 2 * (Real.sqrt L_f * (Real.sqrt ρ * A_norm)) := by positivity
    calc L = Real.sqrt L_f ^ 2 + (Real.sqrt ρ) ^ 2 * A_norm ^ 2 := by
          rw [Real.sq_sqrt hL_f, Real.sq_sqrt hρ.le]
      _ ≤ (Real.sqrt L_f + Real.sqrt ρ * A_norm) ^ 2 := by linarith
  have h2_div_s :
      2 / s ≤ 4 * Real.sqrt D * (Real.sqrt L_f + Real.sqrt ρ * A_norm) / Real.sqrt ε := by
    have hs_inv : 2 / s = 2 * Real.sqrt 2 * Real.sqrt (L / μ) := by
      rw [show s = Real.sqrt (μ / (2 * L)) from rfl, div_eq_mul_inv, ← Real.sqrt_inv, inv_div,
        show 2 * L / μ = 2 * (L / μ) by ring, Real.sqrt_mul two_pos.le]; ring
    have hLμ_le : L / μ ≤ 2 * (D * L / ε) := by
      calc L / μ ≤ L / (ε / (2 * D)) := div_le_div_of_nonneg_left hL.le (by positivity) hμ_lb
        _ = 2 * (D * L / ε) := by field_simp [hD.ne', hε.ne']
    have hsqrt_Lμ :
        Real.sqrt (L / μ) ≤ Real.sqrt 2 * (Real.sqrt D * Real.sqrt L / Real.sqrt ε) := by
      calc Real.sqrt (L / μ) ≤ Real.sqrt (2 * (D * L / ε)) := Real.sqrt_le_sqrt hLμ_le
        _ = Real.sqrt 2 * (Real.sqrt D * Real.sqrt L / Real.sqrt ε) := by
          rw [Real.sqrt_mul two_pos.le, Real.sqrt_div (by positivity), Real.sqrt_mul hD.le]
    calc 2 / s = 2 * Real.sqrt 2 * Real.sqrt (L / μ) := hs_inv
      _ ≤ 2 * (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt D * Real.sqrt L / Real.sqrt ε) := by
          linarith [mul_le_mul_of_nonneg_left hsqrt_Lμ (by positivity : 0 ≤ 2 * Real.sqrt 2)]
      _ = 4 * Real.sqrt D * Real.sqrt L / Real.sqrt ε := by
          rw [Real.mul_self_sqrt two_pos.le]; ring
      _ ≤ 4 * Real.sqrt D * (Real.sqrt L_f + Real.sqrt ρ * A_norm) / Real.sqrt ε := by gcongr
  have hceil_lt := Nat.ceil_lt_add_one (div_nonneg hlog_M_nn (lt_of_lt_of_le (by positivity)
    hlog_q_lb).le)
  have hratio_le : Real.log M_k / Real.log (1 + s / 2) ≤ (1 + 4 * Real.sqrt D *
      (Real.sqrt L_f + Real.sqrt ρ * A_norm) / Real.sqrt ε) * Real.log M_max := by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul (hinv_log_q.trans (add_le_add le_rfl h2_div_s)) hlog_M_le hlog_M_nn
      (by positivity)
  rw [ifalmInnerBound_def]; dsimp only; push_cast; linarith

end IfalmInnerComplexity

/-! ### 3. Dual surrogate properties -/

section IfalmDualGamma

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Exact quadratic identity for `ifalmDualGamma` when `lam_next = tnu_k + ρ • (A x_next - b)`
(`\label{lem:gamma_bounds_dual_sc}`(a)). -/
theorem ifalmDualGamma_toReal_eq (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F) (x₀ : E)
    {γ_p γ_d ρ : ℝ} (hρ : ρ ≠ 0) (x_next : E) {tnu_k lam_next : F}
    (hlam : lam_next = tnu_k + ρ • (A x_next - b)) (ν : F) :
    (ifalmDualGamma f h A b x₀ γ_p γ_d ρ x_next tnu_k lam_next ν).toReal =
      -(symPerturbedLagrangian f A b x₀ 0 γ_p γ_d x_next ν + (h x_next).toReal) +
        (2 * ρ)⁻¹ * ‖ν - tnu_k‖ ^ 2 := by
  rw [ifalmDualGamma_apply, EReal.toReal_coe]
  have hAx : A x_next - b = ρ⁻¹ • (lam_next - tnu_k) := by
    rw [hlam, add_sub_cancel_left, inv_smul_smul₀ hρ]
  have hL_diff : symPerturbedLagrangian f A b x₀ 0 γ_p γ_d x_next ν -
      symPerturbedLagrangian f A b x₀ 0 γ_p γ_d x_next lam_next =
      ⟪ν - lam_next, A x_next - b⟫ - γ_d / 2 * (‖ν‖ ^ 2 - ‖lam_next‖ ^ 2) := by
    simp only [symPerturbedLagrangian_apply, linearLagrangian_def, sub_zero, inner_sub_left]; ring
  have hnorm1 : ‖ν‖ ^ 2 - ‖lam_next‖ ^ 2 = ‖ν - lam_next‖ ^ 2 + 2 * ⟪lam_next, ν - lam_next⟫ := by
    calc ‖ν‖ ^ 2 - ‖lam_next‖ ^ 2 = ‖lam_next + (ν - lam_next)‖ ^ 2 - ‖lam_next‖ ^ 2 := by
          congr 2; abel_nf
      _ = ‖ν - lam_next‖ ^ 2 + 2 * ⟪lam_next, ν - lam_next⟫ := by rw [norm_add_sq_real]; ring
  have hnorm2 : ‖ν - tnu_k‖ ^ 2 - ‖lam_next - tnu_k‖ ^ 2 =
      ‖ν - lam_next‖ ^ 2 + 2 * ⟪lam_next - tnu_k, ν - lam_next⟫ := by
    calc ‖ν - tnu_k‖ ^ 2 - ‖lam_next - tnu_k‖ ^ 2 =
          ‖(lam_next - tnu_k) + (ν - lam_next)‖ ^ 2 - ‖lam_next - tnu_k‖ ^ 2 := by
            congr 2; abel_nf
      _ = ‖ν - lam_next‖ ^ 2 + 2 * ⟪lam_next - tnu_k, ν - lam_next⟫ := by
          rw [norm_add_sq_real]; ring
  have hinner_Ax : ⟪ν - lam_next, A x_next - b⟫ = ρ⁻¹ * ⟪lam_next - tnu_k, ν - lam_next⟫ := by
    rw [hAx, real_inner_comm, real_inner_smul_left]
  have hcross : (2 * ρ)⁻¹ * (2 * ⟪lam_next - tnu_k, ν - lam_next⟫) =
      ρ⁻¹ * ⟪lam_next - tnu_k, ν - lam_next⟫ := by field_simp [hρ]
  rw [real_inner_smul_left, show (1 + γ_d * ρ) / (2 * ρ) = γ_d / 2 + (2 * ρ)⁻¹ by
    field_simp [hρ]; ring]
  have h1 : γ_d / 2 * (‖ν‖ ^ 2 - ‖lam_next‖ ^ 2) =
      γ_d / 2 * ‖ν - lam_next‖ ^ 2 + γ_d * ⟪lam_next, ν - lam_next⟫ := by rw [hnorm1]; ring
  have h2 : (2 * ρ)⁻¹ * (‖ν - tnu_k‖ ^ 2 - ‖lam_next - tnu_k‖ ^ 2) =
      (2 * ρ)⁻¹ * ‖ν - lam_next‖ ^ 2 + ρ⁻¹ * ⟪lam_next - tnu_k, ν - lam_next⟫ := by
    rw [hnorm2]; linear_combination hcross
  linarith

/-- Closed, proper, `(γ_d + ρ⁻¹)`-strong convexity of `ifalmDualGamma`. -/
theorem isClosedProperStrongConvex_ifalmDualGamma (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F)
    (b : F) (x₀ : E) {γ_p γ_d ρ : ℝ} (hγ_d : 0 ≤ γ_d) (hρ : 0 < ρ)
    (x_next : E) (tnu_k lam_next : F) :
    IsClosedProperStrongConvex (γ_d + ρ⁻¹)
      (ifalmDualGamma f h A b x₀ γ_p γ_d ρ x_next tnu_k lam_next) := by
  let g : F → ℝ := fun ν ↦
    -(symPerturbedLagrangian f A b x₀ 0 γ_p γ_d x_next lam_next + (h x_next).toReal) +
      (2 * ρ)⁻¹ * ‖lam_next - tnu_k‖ ^ 2 + ⟪γ_d • lam_next, ν - lam_next⟫ +
      (γ_d + ρ⁻¹) / 2 * ‖ν - lam_next‖ ^ 2
  have hg_eq : ifalmDualGamma f h A b x₀ γ_p γ_d ρ x_next tnu_k lam_next =
      fun ν ↦ (g ν : EReal) := by
    ext ν; rw [ifalmDualGamma_apply]; dsimp only [g]
    rw [show (1 + γ_d * ρ) / (2 * ρ) = (γ_d + ρ⁻¹) / 2 by field_simp [hρ.ne']; ring]
  have hg_sc : StrongConvexOn univ (γ_d + ρ⁻¹) g := by
    rw [strongConvexOn_iff_convex]
    set c₀ := -(symPerturbedLagrangian f A b x₀ 0 γ_p γ_d x_next lam_next + (h x_next).toReal) +
      (2 * ρ)⁻¹ * ‖lam_next - tnu_k‖ ^ 2 - ⟪γ_d • lam_next, lam_next⟫ +
      (γ_d + ρ⁻¹) / 2 * ‖lam_next‖ ^ 2
    have hrew : (fun ν : F ↦ g ν - (γ_d + ρ⁻¹) / 2 * ‖ν‖ ^ 2) =
        fun ν ↦ c₀ + (⟪γ_d • lam_next, ν⟫ - (γ_d + ρ⁻¹) * ⟪ν, lam_next⟫) := by
      ext ν; dsimp only [g, c₀]; rw [inner_sub_right, norm_sub_sq_real ν lam_next]; ring
    exact hrew ▸ (ConvexOn.add_const ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [smul_eq_mul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]; linarith⟩ c₀).congr fun _ _ ↦ add_comm _ _
  exact hg_eq ▸ IsClosedProperStrongConvex.of_strongConvexOn_continuous (by positivity) hg_sc
    (by dsimp only [g]; fun_prop)

/-- Lower-model inequality `Γ_k^λ(ν) ≤ -\td(ν) + (2 * ρ)⁻¹ * ‖ν - \tnu_k‖ ^ 2`
(`\label{lem:gamma_bounds_dual_sc}`(a)). -/
theorem ifalmDualGamma_le [FiniteDimensional ℝ E] {f : E → ℝ} {h : E → EReal}
    {A : E →L[ℝ] F} {b : F} {x₀ : E} {γ_p γ_d ρ : ℝ}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤}) (hρ : 0 < ρ) {x_next : E}
    {tnu_k lam_next : F} (hx_dom : h x_next ≠ ⊤) (hlam : lam_next = tnu_k + ρ • (A x_next - b))
    (ν : F) : ifalmDualGamma f h A b x₀ γ_p γ_d ρ x_next tnu_k lam_next ν ≤
      ((-perturbedDualObj f h A b x₀ 0 γ_p γ_d ν + (2 * ρ)⁻¹ * ‖ν - tnu_k‖ ^ 2 : ℝ) : EReal) := by
  have hd_le := perturbedDualObj_le_linearLagrangian_sub hh hf_cont hdom_bdd A b x₀ 0 γ_p γ_d ν
    hx_dom
  have hlag_eq : linearLagrangian (TauCeti.compositeObj (perturbedSmoothObj f x₀ γ_p) h) A b
      x_next ν - γ_d / 2 * ‖ν - 0‖ ^ 2 =
      symPerturbedLagrangian f A b x₀ 0 γ_p γ_d x_next ν + (h x_next).toReal := by
    simp only [linearLagrangian_def, TauCeti.compositeObj_def, symPerturbedLagrangian_apply]; ring
  have hid := ifalmDualGamma_toReal_eq f h A b x₀ (γ_p := γ_p) (γ_d := γ_d) hρ.ne' x_next hlam ν
  rw [ifalmDualGamma_apply, EReal.toReal_coe] at hid
  rw [ifalmDualGamma_apply, EReal.coe_le_coe_iff, hid]; linarith [hd_le, hlag_eq]

/-- Global minimality of `ifalmHatLam γ_d ρ lam_next` for `ifalmDualGamma`
(`\label{lem:gamma_bounds_dual_sc}`(b)). -/
theorem ifalmHatLam_isMin_ifalmDualGamma (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    (x₀ : E) {γ_p γ_d ρ : ℝ} (hγ_d : 0 ≤ γ_d) (hρ : 0 < ρ) (x_next : E) (tnu_k lam_next ν : F) :
    ifalmDualGamma f h A b x₀ γ_p γ_d ρ x_next tnu_k lam_next (ifalmHatLam γ_d ρ lam_next) ≤
      ifalmDualGamma f h A b x₀ γ_p γ_d ρ x_next tnu_k lam_next ν := by
  set hatLam := ifalmHatLam γ_d ρ lam_next
  have h1γρ : 0 < 1 + γ_d * ρ := by positivity
  have hdiff : hatLam - lam_next = (-(γ_d * ρ) / (1 + γ_d * ρ)) • lam_next := by
    rw [show hatLam = (1 + γ_d * ρ)⁻¹ • lam_next from ifalmHatLam_apply _ _ _]
    nth_rw 2 [← one_smul ℝ lam_next]; rw [← sub_smul]; congr 1; field_simp [h1γρ.ne']; ring
  have hnorm_sq : ‖ν - lam_next‖ ^ 2 - ‖hatLam - lam_next‖ ^ 2 =
      ‖ν - hatLam‖ ^ 2 + 2 * ⟪hatLam - lam_next, ν - hatLam⟫ := by
    calc ‖ν - lam_next‖ ^ 2 - ‖hatLam - lam_next‖ ^ 2
        = ‖(hatLam - lam_next) + (ν - hatLam)‖ ^ 2 - ‖hatLam - lam_next‖ ^ 2 := by
            congr 2; abel_nf
      _ = ‖ν - hatLam‖ ^ 2 + 2 * ⟪hatLam - lam_next, ν - hatLam⟫ := by rw [norm_add_sq_real]; ring
  have hcross : ⟪γ_d • lam_next, ν - hatLam⟫ +
      (1 + γ_d * ρ) / (2 * ρ) * (2 * ⟪hatLam - lam_next, ν - hatLam⟫) = 0 := by
    rw [hdiff, real_inner_smul_left, real_inner_smul_left]
    have hcoeff : γ_d + (1 + γ_d * ρ) / (2 * ρ) * (2 * (-(γ_d * ρ) / (1 + γ_d * ρ))) = 0 := by
      field_simp [hρ.ne', h1γρ.ne']; ring
    linear_combination ⟪lam_next, ν - hatLam⟫ * hcoeff
  have hlin : ⟪γ_d • lam_next, ν - lam_next⟫ - ⟪γ_d • lam_next, hatLam - lam_next⟫ =
      ⟪γ_d • lam_next, ν - hatLam⟫ := by
    rw [← inner_sub_right, show (ν - lam_next) - (hatLam - lam_next) = ν - hatLam by abel]
  have hquad_nn : 0 ≤ (1 + γ_d * ρ) / (2 * ρ) * ‖ν - hatLam‖ ^ 2 := by positivity
  rw [ifalmDualGamma_apply, ifalmDualGamma_apply, EReal.coe_le_coe_iff]
  have hval : -(symPerturbedLagrangian f A b x₀ 0 γ_p γ_d x_next lam_next + (h x_next).toReal) +
        (2 * ρ)⁻¹ * ‖lam_next - tnu_k‖ ^ 2 + ⟪γ_d • lam_next, ν - lam_next⟫ +
        (1 + γ_d * ρ) / (2 * ρ) * ‖ν - lam_next‖ ^ 2 -
      (-(symPerturbedLagrangian f A b x₀ 0 γ_p γ_d x_next lam_next + (h x_next).toReal) +
        (2 * ρ)⁻¹ * ‖lam_next - tnu_k‖ ^ 2 + ⟪γ_d • lam_next, hatLam - lam_next⟫ +
        (1 + γ_d * ρ) / (2 * ρ) * ‖hatLam - lam_next‖ ^ 2) =
      (1 + γ_d * ρ) / (2 * ρ) * ‖ν - hatLam‖ ^ 2 := by
    linear_combination hlin + ((1 + γ_d * ρ) / (2 * ρ)) * hnorm_sq + hcross
  linarith

/-- Exact minimum value of `ifalmDualGamma` at `ifalmHatLam γ_d ρ lam_next`
(`\label{lem:gamma_bounds_dual_sc}`(b), `\eqref{eqn:min_GammaL_value}`). -/
theorem ifalmDualGamma_at_ifalmHatLam (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    (x₀ : E) {γ_p γ_d ρ : ℝ} (hγ_d : 0 ≤ γ_d) (hρ : 0 < ρ)
    (x_next : E) (tnu_k lam_next : F) :
    (ifalmDualGamma f h A b x₀ γ_p γ_d ρ x_next tnu_k lam_next
        (ifalmHatLam γ_d ρ lam_next)).toReal =
      -(symPerturbedLagrangian f A b x₀ 0 γ_p γ_d x_next lam_next + (h x_next).toReal) +
        (2 * ρ)⁻¹ * ‖lam_next - tnu_k‖ ^ 2 -
        (γ_d ^ 2 * ρ / (2 * (1 + γ_d * ρ))) * ‖lam_next‖ ^ 2 := by
  have h1γρ : 0 < 1 + γ_d * ρ := by positivity
  have hdiff : ifalmHatLam γ_d ρ lam_next - lam_next =
      (-(γ_d * ρ) / (1 + γ_d * ρ)) • lam_next := by
    rw [ifalmHatLam_apply]; nth_rw 2 [← one_smul ℝ lam_next]; rw [← sub_smul]
    congr 1; field_simp [h1γρ.ne']; ring
  rw [ifalmDualGamma_apply, EReal.toReal_coe, hdiff, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hcoeff : γ_d * (-(γ_d * ρ) / (1 + γ_d * ρ)) +
      (1 + γ_d * ρ) / (2 * ρ) * (-(γ_d * ρ) / (1 + γ_d * ρ)) ^ 2 =
      -(γ_d ^ 2 * ρ / (2 * (1 + γ_d * ρ))) := by field_simp [hρ.ne', h1γρ.ne']; ring
  linear_combination ‖lam_next‖ ^ 2 * hcoeff

/-- Equivalence of `ifalmNextNu` with `floraNextX` (`\label{lem:gamma_bounds_dual_sc}`(c)). -/
theorem ifalmNextNu_eq_floraNextX (γ_d ρ : ℝ) (k : ℕ) (nu_k tnu_k lam_next : F) :
    ifalmNextNu γ_d ρ k nu_k tnu_k lam_next = floraNextX γ_d ρ k nu_k
      (ifalmHatLam γ_d ρ lam_next) (floraU ρ ⊤ tnu_k (ifalmHatLam γ_d ρ lam_next)) := by
  rw [ifalmNextNu_def, floraNextX_def, floraU_top, smul_smul, div_eq_mul_inv]

/-- Constant bound on `floraConstC γ_d ρ α` under `α ≤ (9 / 10) * (1 + √(ρ * γ_d))⁻¹ ^ 2`
(`\label{lem:gamma_bounds_dual_sc}`(d)). -/
theorem floraConstC_le_of_le_nine_tenths {γ_d ρ α : ℝ} (hγ_d : 0 ≤ γ_d) (hρ : 0 < ρ)
    (hα : 0 ≤ α) (hα_le : α ≤ (9 / 10) * (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2) :
    floraConstC γ_d ρ α ≤ ρ / (1 - Real.sqrt (9 / 10)) ^ 4 := by
  have h1s : 0 < 1 + Real.sqrt (ρ * γ_d) := by positivity
  have hα_lt : α < (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2 := by
    linarith [show (0 : ℝ) < (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2 by positivity]
  have hsqrt_le : Real.sqrt α * (1 + Real.sqrt (ρ * γ_d)) ≤ Real.sqrt (9 / 10) := by
    have hs := Real.sqrt_le_sqrt hα_le
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (inv_nonneg.2 h1s.le)] at hs
    exact (mul_le_mul_of_nonneg_right hs h1s.le).trans_eq (by field_simp [h1s.ne'])
  have hden : 0 < 1 - Real.sqrt (9 / 10) :=
    sub_pos.2 (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  exact (floraConstC_le hγ_d hρ hα hα_lt).trans (div_le_div_of_nonneg_left hρ.le
    (pow_pos hden 4) (pow_le_pow_left₀ hden.le (by linarith) 4))

end IfalmDualGamma

/-! ### 4. Outer FLOrA embedding vs. approximate KKT termination -/

section IfalmOuterDichotomy

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Inner-step dual error bound `\tL(x_{k+1}, λ_{k+1}) - \td(λ_{k+1}) ≤ ε_k`
(`\eqref{ineq:lag_error_bound}`). -/
theorem ifalm_lag_error_bound
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {x₀ : E}
    {L_f D ρ γ_p γ_d ε₀ α σ ε : ℝ} {k : ℕ} {tx_k x_next : E}
    {nu_k lam_k tnu_k nu_next lam_next : F} (hh : IsClosedProperConvex h)
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hdom_bdd : Bornology.IsBounded {z : E | h z ≠ ⊤})
    (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D) (hD_pos : 0 < D) (hρ : 0 ≤ ρ)
    (hγ_p : 0 < γ_p) (hε_k : 0 ≤ ifalmTol ε₀ α σ ρ ε k) (hstep : IsIfalmStep grad_f h A b x₀
      L_f D ρ γ_p γ_d ε₀ α σ ε k tx_k x_next nu_k lam_k tnu_k nu_next lam_next) :
    symPerturbedLagrangian f A b x₀ 0 γ_p γ_d x_next lam_next + (h x_next).toReal -
      perturbedDualObj f h A b x₀ 0 γ_p γ_d lam_next ≤ ifalmTol ε₀ α σ ρ ε k := by
  obtain ⟨_, hgrad, hx_eq, hlam_eq, _⟩ := isIfalmStep_iff.1 hstep
  set ε_k := ifalmTol ε₀ α σ ρ ε k
  obtain ⟨hx_dom, v, hv_mem, hv_norm⟩ :=
    exists_mem_subdifferential_symPerturbedLagrangian_of_norm_gradMapping_le (γ_d := γ_d)
      (δ := ε_k / D) hh hf_conv hf_lip hρ hγ_p hε_k (hgrad.trans_eq (by ring))
  rw [← hx_eq] at hx_dom hv_mem; rw [← hlam_eq] at hv_mem
  obtain ⟨u, hu_dom, hu_eq⟩ :=
    exists_isMinOn_perturbedDualObj hh hf_lip.continuous hdom_bdd A b x₀ 0 γ_p γ_d lam_next
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hv_mem
    (by simpa using hu_dom : TauCeti.erealCompositeObj
      (fun z : E ↦ symPerturbedLagrangian f A b x₀ 0 γ_p γ_d z lam_next) h u ≠ ⊤)
  have hu_val : symPerturbedLagrangian f A b x₀ 0 γ_p γ_d u lam_next + (h u).toReal =
      perturbedDualObj f h A b x₀ 0 γ_p γ_d lam_next := by
    rw [← hu_eq]; simp only [symPerturbedLagrangian_apply, linearLagrangian_def,
      TauCeti.compositeObj_def]; ring
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot x_next) hx_dom, EReal.toReal_coe,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot u) hu_dom, EReal.toReal_coe,
    TauCeti.compositeObj_def, TauCeti.compositeObj_def, innerₗ_apply_apply, real_inner_comm] at hsub
  have hcs : -⟪v, u - x_next⟫ ≤ (ε_k / D) * D := by
    calc -⟪v, u - x_next⟫ = ⟪v, x_next - u⟫ := by rw [← inner_neg_right, neg_sub]
      _ ≤ ‖v‖ * ‖x_next - u‖ := real_inner_le_norm _ _
      _ ≤ (ε_k / D) * D := mul_le_mul hv_norm (hD x_next u hx_dom hu_dom) (norm_nonneg _)
          (div_nonneg hε_k hD_pos.le)
  linarith [hu_val, div_mul_cancel₀ ε_k hD_pos.ne']

private lemma isFloraStep_of_ifalm_key
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {x₀ : E}
    {L_f D ρ γ_p γ_d ε₀ α σ ε : ℝ} {k : ℕ} {x tx : ℕ → E} {nu lam tnu : ℕ → F}
    (hh : IsClosedProperConvex h) (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hdom_bdd : Bornology.IsBounded {z : E | h z ≠ ⊤}) (hρ : 0 < ρ) (hγ_d : 0 ≤ γ_d)
    (hγ_p : 0 < γ_p) (hε_k : 0 ≤ ifalmTol ε₀ α σ ρ ε k) (hstep : IsIfalmStep grad_f h A b x₀
      L_f D ρ γ_p γ_d ε₀ α σ ε k (tx k) (x (k + 1)) (nu k) (lam k) (tnu k) (nu (k + 1))
      (lam (k + 1))) (hkey : -perturbedDualObj f h A b x₀ 0 γ_p γ_d (lam (k + 1)) +
      (2 * ρ)⁻¹ * ‖lam (k + 1) - tnu k‖ ^ 2 - (ifalmDualGamma f h A b x₀ γ_p γ_d ρ (x (k + 1))
      (tnu k) (lam (k + 1)) (ifalmHatLam γ_d ρ (lam (k + 1)))).toReal ≤
      σ / (2 * ρ) * ‖lam (k + 1) - tnu k‖ ^ 2 + ε₀ * α ^ k) :
    IsFloraStep (fun ν : F ↦ ((-perturbedDualObj f h A b x₀ 0 γ_p γ_d ν : ℝ) : EReal))
      γ_d σ ρ k (nu k) (lam k) (tnu k) (lam (k + 1)) (ifalmHatLam γ_d ρ (lam (k + 1)))
      (lam (k + 1)) (nu (k + 1)) (ifalmDualGamma f h A b x₀ γ_p γ_d ρ (x (k + 1)) (tnu k)
      (lam (k + 1))) ⊤ (ε₀ * α ^ k) := by
  obtain ⟨htnu, _, hx_eq, hlam_eq, hnu_eq⟩ := isIfalmStep_iff.1 hstep
  have hx_dom : h (x (k + 1)) ≠ ⊤ := hx_eq ▸ TauCeti.apply_proxGradStep_ne_top _ hh.isProper
    hh.lowerSemicontinuous hh.convex_epigraph
    (ifalmStepSize_pos hf_lip.nonneg hρ.le hγ_p hε_k A) (tx k)
  rw [isFloraStep_iff]
  refine ⟨htnu, by simp, EReal.coe_ne_top _, isClosedProperStrongConvex_ifalmDualGamma f h A b x₀
    hγ_d hρ (x (k + 1)) (tnu k) (lam (k + 1)), fun ν ↦ ?_, ⟨EReal.coe_ne_top _, fun ν ↦ ?_⟩,
    ?_, le_rfl, by rw [hnu_eq, ifalmNextNu_eq_floraNextX]⟩
  · simpa only [EReal.coe_add] using
      ifalmDualGamma_le (γ_p := γ_p) (γ_d := γ_d) hh hf_lip.continuous hdom_bdd hρ hx_dom hlam_eq ν
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero, zero_div, zero_mul, EReal.coe_zero, add_zero]
    exact ifalmHatLam_isMin_ifalmDualGamma f h A b x₀ hγ_d hρ (x (k + 1)) (tnu k) (lam (k + 1)) ν
  · simp only [floraHatU_top, smul_zero, norm_zero, sq, zero_mul, zero_add, EReal.toReal_coe]
    have hmul := mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ 2 * ρ)
    have h1 : 2 * ρ * (σ / (2 * ρ) * ‖lam (k + 1) - tnu k‖ ^ 2 + ε₀ * α ^ k) =
        σ * ‖lam (k + 1) - tnu k‖ ^ 2 + 2 * ρ * (ε₀ * α ^ k) := by field_simp [hρ.ne']
    linarith

/-- Main inductive FLOrA-embedding dichotomy for Algorithm 4 (`\label{prop:OR}`,
`\eqref{ineq:gamma_d_req}`, `\eqref{ineq:key}`): along any `K`-step `IsIfalmPrefix` with `γ_d`
satisfying `\eqref{ineq:gamma_d_req}`, for every `k < K` either the first `k + 1` steps embed into
FLOrA (`IsFloraPrefix`), or some iterate `(x (i + 1), lam (i + 1))` (`i ≤ k`) is already an
`ε`-primal-dual solution. -/
theorem isFloraPrefix_or_exists_isEpsPrimalDualSol_of_ifalmPrefix
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {L_f D ρ γ_p γ_d ε₀ α σ ε : ℝ} {x₀ : E} {x tx : ℕ → E} {nu lam tnu : ℕ → F} {K k : ℕ}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hdom_bdd : Bornology.IsBounded {z : E | h z ≠ ⊤})
    (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D) (hx₀ : h x₀ ≠ ⊤)
    (hpref : IsIfalmPrefix grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε x tx nu lam tnu K)
    (hγ_d_req : let tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
      γ_d ≤ min (Real.sqrt σ / (2 * Real.sqrt 3 * ρ)) (Real.sqrt σ * ε /
        (4 * Real.sqrt 3 * floraRadius γ_d σ ρ ε₀ α ‖(0 : F) - tildeLamStar‖))) (hk : k < K) :
    IsFloraPrefix (fun ν : F ↦ ((-perturbedDualObj f h A b x₀ 0 γ_p γ_d ν : ℝ) : EReal))
      γ_d σ ρ ε₀ α nu lam tnu lam (fun i ↦ ifalmHatLam γ_d ρ (lam i))
      (fun i ↦ ifalmDualGamma f h A b x₀ γ_p γ_d ρ (x (i + 1)) (tnu i) (lam (i + 1)))
      (fun _ ↦ (⊤ : ℝ≥0∞)) (k + 1) ∨
      ∃ i ≤ k, IsEpsPrimalDualSol grad_f h A b ε (x (i + 1)) (lam (i + 1)) := by
  dsimp only at hγ_d_req
  obtain ⟨hρ, hγ_d, hε, hεε₀, hσ0, hσ1, h4σρε, hα0, hα_lt, hD1, hγ_p,
    _, hlam0, hnu0, hsteps⟩ := isIfalmPrefix_iff.1 hpref
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hγ_p_pos : 0 < γ_p := by rw [hγ_p]; positivity
  have hε₀_pos : 0 < ε₀ := lt_of_lt_of_le hε hεε₀
  set Φ : F → EReal := fun ν ↦ ((-perturbedDualObj f h A b x₀ 0 γ_p γ_d ν : ℝ) : EReal)
  have hΦ_sc := isClosedProperStrongConvex_neg_perturbedDualObj hh hf_lip.continuous hdom_bdd A b x₀
    0 γ_p hγ_d.le
  set tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
  set R := floraRadius γ_d σ ρ ε₀ α ‖(0 : F) - tildeLamStar‖
  have hγ_d_sq_1 : 3 * γ_d ^ 2 * ρ / 2 ≤ σ / (8 * ρ) := by
    have hsq := pow_le_pow_left₀ hγ_d.le (hγ_d_req.trans (min_le_left _ _)) 2
    rw [div_pow, Real.sq_sqrt hσ0.le, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    exact (mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ 3 * ρ / 2)).trans_eq' (by ring)
      |>.trans_eq (by field_simp [hρ.ne']; ring)
  have hγ_d_coeff : γ_d ^ 2 * ρ / (2 * (1 + γ_d * ρ)) ≤ γ_d ^ 2 * ρ / 2 :=
    div_le_div_of_nonneg_left (by positivity) two_pos (by linarith [mul_pos hγ_d hρ])
  have hstep_of_key : ∀ i (hi : i < K),
      -perturbedDualObj f h A b x₀ 0 γ_p γ_d (lam (i + 1)) +
          (2 * ρ)⁻¹ * ‖lam (i + 1) - tnu i‖ ^ 2 - (ifalmDualGamma f h A b x₀ γ_p γ_d ρ
          (x (i + 1)) (tnu i) (lam (i + 1)) (ifalmHatLam γ_d ρ (lam (i + 1)))).toReal ≤
        σ / (2 * ρ) * ‖lam (i + 1) - tnu i‖ ^ 2 + ε₀ * α ^ i →
      IsFloraStep Φ γ_d σ ρ i (nu i) (lam i) (tnu i) (lam (i + 1))
        (ifalmHatLam γ_d ρ (lam (i + 1))) (lam (i + 1)) (nu (i + 1))
        (ifalmDualGamma f h A b x₀ γ_p γ_d ρ (x (i + 1)) (tnu i) (lam (i + 1)))
        ⊤ (ε₀ * α ^ i) := fun i hi hkey ↦ isFloraStep_of_ifalm_key hh hf_lip hdom_bdd hρ hγ_d.le
    hγ_p_pos (ifalmTol_pos hε₀_pos.le hα0 hσ0 hρ hε i).le (hsteps i hi) hkey
  have hLd_bound : ∀ i (hi : i < K), -perturbedDualObj f h A b x₀ 0 γ_p γ_d (lam (i + 1)) +
      (2 * ρ)⁻¹ * ‖lam (i + 1) - tnu i‖ ^ 2 - (ifalmDualGamma f h A b x₀ γ_p γ_d ρ (x (i + 1))
      (tnu i) (lam (i + 1)) (ifalmHatLam γ_d ρ (lam (i + 1)))).toReal ≤
      ifalmTol ε₀ α σ ρ ε i + γ_d ^ 2 * ρ / (2 * (1 + γ_d * ρ)) * ‖lam (i + 1)‖ ^ 2 := by
    intro i hi
    have hmin := ifalmDualGamma_at_ifalmHatLam f h A b x₀ (γ_p := γ_p) (γ_d := γ_d) hγ_d.le hρ
      (x (i + 1)) (tnu i) (lam (i + 1))
    have hlag := ifalm_lag_error_bound hh hf_conv hf_lip hdom_bdd hD hD_pos hρ.le hγ_p_pos
      (ifalmTol_pos hε₀_pos.le hα0 hσ0 hρ hε i).le (hsteps i hi)
    linarith
  induction k with
  | zero =>
    left; rw [isFloraPrefix_iff]
    refine ⟨hΦ_sc, hσ0.le, hσ1.le, hρ, hε₀_pos.le, hα0, hα_lt, EReal.coe_ne_top _,
      by rw [hlam0, hnu0], fun i hi ↦ ?_⟩
    rcases Nat.lt_one_iff.1 hi with rfl
    have htnu_zero : tnu 0 = 0 := by
      rw [(isIfalmStep_iff.1 (hsteps 0 hk)).1, floraTildeX_zero hρ, hnu0]
    have hcoeff0 : γ_d ^ 2 * ρ / (2 * (1 + γ_d * ρ)) ≤ σ / (2 * ρ) := by
      have h1 : γ_d ^ 2 * ρ / 2 ≤ σ / (8 * ρ) := by nlinarith
      have h2 : σ / (8 * ρ) ≤ σ / (2 * ρ) :=
        div_le_div_of_nonneg_left hσ0.le (by positivity) (by linarith)
      linarith [hγ_d_coeff, h1, h2]
    have hquad0 : γ_d ^ 2 * ρ / (2 * (1 + γ_d * ρ)) * ‖lam 1‖ ^ 2 ≤
        σ / (2 * ρ) * ‖lam 1 - tnu 0‖ ^ 2 := by
      rw [htnu_zero, sub_zero]; exact mul_le_mul_of_nonneg_right hcoeff0 (sq_nonneg _)
    have hσρε2 : σ * ρ * ε ^ 2 ≤ ε₀ / 4 := by
      calc σ * ρ * ε ^ 2 = (4 * σ * ρ * ε) * (ε / 4) := by ring
        _ ≤ 1 * (ε₀ / 4) := mul_le_mul h4σρε (by linarith) (by positivity) (by norm_num)
        _ = ε₀ / 4 := one_mul _
    have htol0 : ifalmTol ε₀ α σ ρ ε 0 ≤ ε₀ * α ^ 0 := by
      rw [ifalmTol_apply, pow_zero, mul_one, mul_one]; linarith
    exact hstep_of_key 0 hk (by linarith [hLd_bound 0 hk])
  | succ k ih =>
    rcases ih (Nat.lt_of_succ_lt hk) with hflora_prev | ⟨i, hi, hsol⟩
    · have hC_nn := floraConstC_nonneg hγ_d.le hρ hα0
      have hR_pos : 0 < R := zero_lt_one.trans_le <| by
        rw [show R = _ from floraRadius_def _ _ _ _ _ _]
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
          (le_add_of_nonneg_right (Real.sqrt_nonneg _))) (le_add_of_nonneg_left (by positivity))
      have hstar_min : ∀ w : F, Φ tildeLamStar ≤ Φ w := fun w ↦ by
        simp only [Φ, EReal.coe_le_coe_iff, neg_le_neg_iff]
        exact perturbedDualOpt_spec hh hf_lip.continuous hdom_bdd A b x₀ 0 γ_p hγ_d w
      have htnu_bound : ‖tnu (k + 1) - tildeLamStar‖ ≤ R := by
        rw [(isIfalmStep_iff.1 (hsteps (k + 1) hk)).1]
        simpa only [hnu0] using flora_norm_tildeX_sub_le_floraRadius_of_prefix hflora_prev hσ1
          (fun _ _ ↦ rfl) hstar_min le_rfl
      have htl_bound : ‖tildeLamStar‖ ≤ R := by
        calc ‖tildeLamStar‖ = ‖(0 : F) - tildeLamStar‖ := by rw [zero_sub, norm_neg]
          _ ≤ max (1 : ℝ) ‖(0 : F) - tildeLamStar‖ := le_max_right _ _
          _ ≤ max (1 : ℝ) ‖(0 : F) - tildeLamStar‖ *
              (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) :=
              le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
          _ ≤ R := by
              rw [show R = _ from floraRadius_def _ _ _ _ _ _]
              exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))
      have htri : ‖lam (k + 2)‖ ≤ ‖lam (k + 2) - tnu (k + 1)‖ + R + R := by
        calc ‖lam (k + 2)‖
            = ‖(lam (k + 2) - tnu (k + 1)) + (tnu (k + 1) - tildeLamStar) + tildeLamStar‖ := by
                congr 1; abel
          _ ≤ ‖lam (k + 2) - tnu (k + 1)‖ + ‖tnu (k + 1) - tildeLamStar‖ + ‖tildeLamStar‖ :=
                (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ ‖lam (k + 2) - tnu (k + 1)‖ + R + R := by linarith
      have hsq_lam : ‖lam (k + 2)‖ ^ 2 ≤ 3 * (‖lam (k + 2) - tnu (k + 1)‖ ^ 2 + 2 * R ^ 2) := by
        set a := ‖lam (k + 2) - tnu (k + 1)‖
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (a - R)]
      have hγ_d_sq_2 : 3 * γ_d ^ 2 * ρ * R ^ 2 ≤ σ * ρ * ε ^ 2 / 16 := by
        have hsq := pow_le_pow_left₀ hγ_d.le (hγ_d_req.trans (min_le_right _ _)) 2
        rw [div_pow, mul_pow, Real.sq_sqrt hσ0.le, mul_pow, mul_pow,
          Real.sq_sqrt (by norm_num)] at hsq
        exact (mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ 3 * ρ * R ^ 2)).trans_eq'
          (by ring) |>.trans_eq (by field_simp [hR_pos.ne']; ring)
      have hquad_next : γ_d ^ 2 * ρ / (2 * (1 + γ_d * ρ)) * ‖lam (k + 2)‖ ^ 2 ≤
          σ / (8 * ρ) * ‖lam (k + 2) - tnu (k + 1)‖ ^ 2 + σ * ρ * ε ^ 2 / 16 := by
        calc γ_d ^ 2 * ρ / (2 * (1 + γ_d * ρ)) * ‖lam (k + 2)‖ ^ 2
            ≤ (γ_d ^ 2 * ρ / 2) * (3 * (‖lam (k + 2) - tnu (k + 1)‖ ^ 2 + 2 * R ^ 2)) :=
              mul_le_mul hγ_d_coeff hsq_lam (sq_nonneg _) (by positivity)
          _ = (3 * γ_d ^ 2 * ρ / 2) * ‖lam (k + 2) - tnu (k + 1)‖ ^ 2 + 3 * γ_d ^ 2 * ρ * R ^ 2 :=
              by ring
          _ ≤ σ / (8 * ρ) * ‖lam (k + 2) - tnu (k + 1)‖ ^ 2 + σ * ρ * ε ^ 2 / 16 :=
              add_le_add (mul_le_mul_of_nonneg_right hγ_d_sq_1 (sq_nonneg _)) hγ_d_sq_2
      have hind_bound : -perturbedDualObj f h A b x₀ 0 γ_p γ_d (lam (k + 2)) +
          (2 * ρ)⁻¹ * ‖lam (k + 2) - tnu (k + 1)‖ ^ 2 - (ifalmDualGamma f h A b x₀ γ_p γ_d ρ
          (x (k + 2)) (tnu (k + 1)) (lam (k + 2)) (ifalmHatLam γ_d ρ (lam (k + 2)))).toReal ≤
          7 * ε₀ * α ^ (k + 1) / 8 + 3 * σ * ρ * ε ^ 2 / 16 +
          σ / (8 * ρ) * ‖lam (k + 2) - tnu (k + 1)‖ ^ 2 := by
        have hld := hLd_bound (k + 1) hk; rw [ifalmTol_apply] at hld; linarith
      have hextend : ∀ hkey : -perturbedDualObj f h A b x₀ 0 γ_p γ_d (lam (k + 2)) +
          (2 * ρ)⁻¹ * ‖lam (k + 2) - tnu (k + 1)‖ ^ 2 - (ifalmDualGamma f h A b x₀ γ_p γ_d ρ
          (x (k + 2)) (tnu (k + 1)) (lam (k + 2)) (ifalmHatLam γ_d ρ (lam (k + 2)))).toReal ≤
          σ / (2 * ρ) * ‖lam (k + 2) - tnu (k + 1)‖ ^ 2 + ε₀ * α ^ (k + 1),
          IsFloraPrefix Φ γ_d σ ρ ε₀ α nu lam tnu lam (fun i ↦ ifalmHatLam γ_d ρ (lam i))
            (fun i ↦ ifalmDualGamma f h A b x₀ γ_p γ_d ρ (x (i + 1)) (tnu i) (lam (i + 1)))
            (fun _ ↦ (⊤ : ℝ≥0∞)) (k + 2) := fun hkey ↦
        isFloraPrefix_iff.2 ⟨hΦ_sc, hσ0.le, hσ1.le, hρ, hε₀_pos.le, hα0, hα_lt, EReal.coe_ne_top _,
          by rw [hlam0, hnu0], fun j hj ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
            · exact hflora_prev.step hj'
            · exact hstep_of_key (k + 1) hk hkey⟩
      by_cases hfeas : ε ≤ ‖A (x (k + 2)) - b‖
      · left; refine hextend ?_
        have hnorm_lam : ‖lam (k + 2) - tnu (k + 1)‖ = ρ * ‖A (x (k + 2)) - b‖ := by
          rw [(isIfalmStep_iff.1 (hsteps (k + 1) hk)).2.2.2.1, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hρ.le]
        have hsq_feas : σ * ρ * ε ^ 2 ≤ σ / ρ * ‖lam (k + 2) - tnu (k + 1)‖ ^ 2 := by
          calc σ * ρ * ε ^ 2 ≤ σ * ρ * ‖A (x (k + 2)) - b‖ ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hfeas 2) (by positivity)
            _ = σ / ρ * (ρ * ‖A (x (k + 2)) - b‖) ^ 2 := by field_simp [hρ.ne']
            _ = σ / ρ * ‖lam (k + 2) - tnu (k + 1)‖ ^ 2 := by rw [hnorm_lam]
        have hcoeff : 3 / 16 * (σ / ρ) + σ / (8 * ρ) ≤ σ / (2 * ρ) := by
          have hnn : 0 ≤ σ / ρ := by positivity
          linarith [show σ / (8 * ρ) = 2 / 16 * (σ / ρ) by ring,
            show σ / (2 * ρ) = 8 / 16 * (σ / ρ) by ring]
        linarith [show 0 ≤ ε₀ * α ^ (k + 1) by positivity,
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖lam (k + 2) - tnu (k + 1)‖)]
      · by_cases hgrad : ε / 4 ≤ ‖TauCeti.gradMapping (fun z : E ↦ grad_f z + γ_p • (z - x₀) +
            A.adjoint (tnu (k + 1)) + ρ • A.adjoint (A z - b)) h
            (ifalmStepSize L_f ρ A γ_p (ifalmTol ε₀ α σ ρ ε (k + 1)) D) (tx (k + 1))‖
        · left; refine hextend ?_
          have htol_lb : D * ε / 2 ≤ ifalmTol ε₀ α σ ρ ε (k + 1) := by
            have hm := mul_le_mul_of_nonneg_right
              (hgrad.trans (isIfalmStep_iff.1 (hsteps (k + 1) hk)).2.1) (by positivity : 0 ≤ 2 * D)
            calc D * ε / 2 = (ε / 4) * (2 * D) := by ring
              _ ≤ ifalmTol ε₀ α σ ρ ε (k + 1) / (2 * D) * (2 * D) := hm
              _ = ifalmTol ε₀ α σ ρ ε (k + 1) := div_mul_cancel₀ _ (by positivity)
          have hσρε2 : σ * ρ * ε ^ 2 ≤ D * ε / 4 := by
            calc σ * ρ * ε ^ 2 = (4 * σ * ρ * ε) * (ε / 4) := by ring
              _ ≤ 1 * (D * ε / 4) := mul_le_mul h4σρε
                  (div_le_div_of_nonneg_right (le_mul_of_one_le_left hε.le hD1) (by norm_num))
                  (by positivity) (by norm_num)
              _ = D * ε / 4 := one_mul _
          rw [ifalmTol_apply] at htol_lb
          have hα_big : 3 * σ * ρ * ε ^ 2 / 16 ≤ 7 * ε₀ * α ^ (k + 1) / 80 := by linarith
          have hcoeff : σ / (8 * ρ) ≤ σ / (2 * ρ) :=
            div_le_div_of_nonneg_left hσ0.le (by positivity) (by linarith)
          linarith [show 0 ≤ ε₀ * α ^ (k + 1) by positivity,
            mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖lam (k + 2) - tnu (k + 1)‖)]
        · push Not at hfeas hgrad; right
          exact ⟨k + 1, le_rfl, isEpsPrimalDualSol_of_isIfalmStop hh hf_conv hf_lip hD_pos hε
            hx₀ hD hρ.le hγ_p (ifalmTol_pos hε₀_pos.le hα0 hσ0 hρ hε (k + 1)).le
            (hsteps (k + 1) hk) (isIfalmStop_iff.2 ⟨hgrad.le, hfeas.le⟩)⟩
    · exact Or.inr ⟨i, Nat.le_succ_of_le hi, hsol⟩

end IfalmOuterDichotomy

end Papers.arxiv_2602_17878

end
