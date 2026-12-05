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

public import Papers.arxiv_2602_17878.LoraFramework
public import Papers.arxiv_2602_17878.Acg

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Inexact Augmented Lagrangian Method (I-ALM): Algorithm, Inner Complexity, and LOrA Reduction

Formalization of Algorithm 3 (I-ALM), Proposition 4 (inner ACG complexity), Lemma 7 (dual lower
model), and Proposition 5 (per-step LOrA-or-termination dichotomy and LOrA prefix reduction),
proved under standard Lean axioms.

## Main declarations

- `almSmoothLip`, `almTol`, `almSubMu`, `almStepSize`, `almSubSmooth`, `almSubGrad`,
  `strongConvexOn_almSubSmooth`, `hasLipschitzGrad_almSubSmooth`, `IsAlmStep`, `IsAlmPrefix`,
  `IsAlmPrefix.x_dom`, `IsAlmStop`, `isEpsPrimalDualSol_of_isAlmStep_of_isAlmStop`.
- `almInnerBound`, `alm_inner_gradMapping_le`, `isAlmStep_of_acg_ge_almInnerBound`,
  `almInnerBound_le`.
- `almDualGamma`, `isClosedProperStrongConvex_almDualGamma`, `almDualGamma_le_neg_dual`,
  `alm_next_lam_isMin_dualGamma`.
- `alm_step_lora_or_stop`, `isLoraPrefix_of_isAlmPrefix_not_stop`, `exists_nontrivial_alm_witness`.

## Source correspondence

Read against `arXiv:2602.17878v1` (`cleaned_arxiv_2.19.26.tex`): Subsection 3.1, Subsection 5.2,
and Appendix E.1.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology Optimization Optimization.ProxMoreau
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_17878

/-! ### 1. Algorithm 3 setup, regularized subproblem, and step predicates -/

section AlmBasicDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Smooth augmented Lagrangian Lipschitz constant `M_ρ = L_f + ρ * ‖A‖ ^ 2`. -/
def almSmoothLip (L_f ρ : ℝ) (A : E →L[ℝ] F) : ℝ := L_f + ρ * ‖A‖ ^ 2

/-- Definitional formula for `almSmoothLip`. -/
theorem almSmoothLip_def (L_f ρ : ℝ) (A : E →L[ℝ] F) :
    almSmoothLip L_f ρ A = L_f + ρ * ‖A‖ ^ 2 := by rfl

/-- Inner tolerance sequence `ε_k = (ε₀ * α ^ k + σ * ρ * ε ^ 2) / 2` in Algorithm `\ref{alg:al}`.
-/
def almTol (ε₀ α ε σ ρ : ℝ) (k : ℕ) : ℝ := (ε₀ * α ^ k + σ * ρ * ε ^ 2) / 2

/-- Definitional formula for `almTol`. -/
theorem almTol_def (ε₀ α ε σ ρ : ℝ) (k : ℕ) :
    almTol ε₀ α ε σ ρ k = (ε₀ * α ^ k + σ * ρ * ε ^ 2) / 2 := by rfl

/-- Strict positivity of `almTol` when `0 ≤ ε₀`, `0 ≤ α`, `0 < σ`, `0 < ρ`, and `0 < ε`. -/
theorem almTol_pos {ε₀ α ε σ ρ : ℝ} (hε₀ : 0 ≤ ε₀) (hα : 0 ≤ α) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hε : 0 < ε) (k : ℕ) : 0 < almTol ε₀ α ε σ ρ k := by rw [almTol_def]; positivity

/-- Uniform lower bound `σ * ρ * ε ^ 2 / 2 ≤ almTol ε₀ α ε σ ρ k` when `0 ≤ ε₀` and `0 ≤ α`. -/
theorem half_mul_sigma_rho_eps_sq_le_almTol {ε₀ α ε σ ρ : ℝ} (hε₀ : 0 ≤ ε₀) (hα : 0 ≤ α)
    (k : ℕ) : σ * ρ * ε ^ 2 / 2 ≤ almTol ε₀ α ε σ ρ k := by
  rw [almTol_def]; linarith [mul_nonneg hε₀ (pow_nonneg hα k)]

/-- Regularization strong-convexity modulus `μ = ε_k / (4 * D ^ 2)`. -/
def almSubMu (ε_k D : ℝ) : ℝ := ε_k / (4 * D ^ 2)

/-- Definitional formula for `almSubMu`. -/
theorem almSubMu_def (ε_k D : ℝ) : almSubMu ε_k D = ε_k / (4 * D ^ 2) := by rfl

/-- Proximal stepsize `(2 * M_ρ + μ)⁻¹` in Step 1 of Algorithm `\ref{alg:al}`. -/
def almStepSize (L_f ρ : ℝ) (A : E →L[ℝ] F) (ε_k D : ℝ) : ℝ≥0 :=
  Real.toNNReal (2 * almSmoothLip L_f ρ A + almSubMu ε_k D)⁻¹

/-- Definitional formula for `almStepSize`. -/
theorem almStepSize_def (L_f ρ : ℝ) (A : E →L[ℝ] F) (ε_k D : ℝ) :
    almStepSize L_f ρ A ε_k D =
      Real.toNNReal (2 * almSmoothLip L_f ρ A + almSubMu ε_k D)⁻¹ := by rfl

/-- Positivity of `almStepSize` when `0 ≤ L_f`, `0 ≤ ρ`, `0 < ε_k`, and `0 < D`. -/
theorem almStepSize_pos {L_f ρ ε_k D : ℝ} (hL_f : 0 ≤ L_f) (hρ : 0 ≤ ρ) (hε_k : 0 < ε_k)
    (hD : 0 < D) (A : E →L[ℝ] F) : 0 < almStepSize L_f ρ A ε_k D := by
  rw [almStepSize_def, almSmoothLip_def, almSubMu_def]
  exact Real.toNNReal_pos.2 (inv_pos.2 (by positivity))

/-- Stepsize bounds `η_k * M_ρ ≤ 1` and `η_k * μ ≤ 1` when `0 ≤ L_f`, `0 ≤ ρ`, `0 < ε_k`, `0 < D`.
-/
theorem almStepSize_mul_le_one {L_f ρ ε_k D : ℝ} (hL_f : 0 ≤ L_f) (hρ : 0 ≤ ρ) (hε_k : 0 < ε_k)
    (hD : 0 < D) (A : E →L[ℝ] F) :
    (almStepSize L_f ρ A ε_k D : ℝ) * almSmoothLip L_f ρ A ≤ 1 ∧
      (almStepSize L_f ρ A ε_k D : ℝ) * almSubMu ε_k D ≤ 1 := by
  have hM : 0 ≤ almSmoothLip L_f ρ A := by rw [almSmoothLip_def]; positivity
  have hμ : 0 < almSubMu ε_k D := by rw [almSubMu_def]; positivity
  have hden : 0 < 2 * almSmoothLip L_f ρ A + almSubMu ε_k D := by linarith
  have hcoe : (almStepSize L_f ρ A ε_k D : ℝ) = (2 * almSmoothLip L_f ρ A + almSubMu ε_k D)⁻¹ := by
    rw [almStepSize_def, Real.coe_toNNReal _ (inv_nonneg.2 hden.le)]
  rw [hcoe, inv_mul_le_iff₀ hden, inv_mul_le_iff₀ hden]
  exact ⟨by linarith, by linarith⟩

/-- Regularized smooth inner objective `L_ρ(x, lam_k) + (ε_k / (8 * D ^ 2)) * ‖x - x_k‖ ^ 2`. -/
def almSubSmooth (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x_k : E) (lam_k : F)
    (ρ ε_k D : ℝ) (x : E) : ℝ :=
  linearAugLagrangian f A b ρ x lam_k + (ε_k / (8 * D ^ 2)) * ‖x - x_k‖ ^ 2

/-- Unapplied definitional formula for `almSubSmooth`. -/
theorem almSubSmooth_def (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x_k : E) (lam_k : F)
    (ρ ε_k D : ℝ) : almSubSmooth f A b x_k lam_k ρ ε_k D = fun x ↦
      linearAugLagrangian f A b ρ x lam_k + (ε_k / (8 * D ^ 2)) * ‖x - x_k‖ ^ 2 := by rfl

@[simp, grind =]
theorem almSubSmooth_apply (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x_k : E) (lam_k : F)
    (ρ ε_k D : ℝ) (x : E) : almSubSmooth f A b x_k lam_k ρ ε_k D x =
      linearAugLagrangian f A b ρ x lam_k + (ε_k / (8 * D ^ 2)) * ‖x - x_k‖ ^ 2 := by rfl

/-- Strong convexity of `almSubSmooth` on `Set.univ` with modulus `almSubMu ε_k D`. -/
theorem strongConvexOn_almSubSmooth {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {x_k : E} {lam_k : F}
    {ρ ε_k D : ℝ} (hf_conv : ConvexOn ℝ univ f) (hρ : 0 ≤ ρ) :
    StrongConvexOn univ (almSubMu ε_k D) (almSubSmooth f A b x_k lam_k ρ ε_k D) := by
  rw [strongConvexOn_iff_convex]
  have heq :
      (fun x : E ↦ almSubSmooth f A b x_k lam_k ρ ε_k D x - almSubMu ε_k D / 2 * ‖x‖ ^ 2) =
        fun x : E ↦ (linearAugLagrangian f A b ρ x lam_k + (-almSubMu ε_k D * ⟪x, x_k⟫)) +
          almSubMu ε_k D / 2 * ‖x_k‖ ^ 2 := by
    ext x; rw [almSubSmooth_apply, almSubMu_def, norm_sub_sq_real]; ring
  have hlin : ConvexOn ℝ univ (fun x : E ↦ -almSubMu ε_k D * ⟪x, x_k⟫) :=
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]; linarith⟩
  exact heq ▸ ((convexOn_linearAugLagrangian_univ (A := A) (b := b) hf_conv hρ lam_k).add
    hlin).add_const _

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
private lemma hasFDerivAt_half_mul_norm_sq_sub (c : ℝ) (x_k x : E) :
    HasFDerivAt (fun z : E ↦ c / 2 * ‖z - x_k‖ ^ 2) (innerSL ℝ (c • (x - x_k))) x := by
  refine (((hasStrictFDerivAt_norm_sq (x - x_k)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const x_k)).const_mul (c / 2)).congr_fderiv ?_
  ext v; simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, real_inner_smul_left]; ring

end AlmBasicDefs

section AlmSmoothAndSteps

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Gradient `grad_f x + A.adjoint lam_k + ρ • A.adjoint (A x - b) + μ • (x - x_k)` of
`almSubSmooth`. -/
def almSubGrad (grad_f : E → E) (A : E →L[ℝ] F) (b : F) (x_k : E) (lam_k : F)
    (ρ ε_k D : ℝ) (x : E) : E :=
  grad_f x + A.adjoint lam_k + ρ • A.adjoint (A x - b) + (ε_k / (4 * D ^ 2)) • (x - x_k)

/-- Unapplied definitional formula for `almSubGrad`. -/
theorem almSubGrad_def (grad_f : E → E) (A : E →L[ℝ] F) (b : F) (x_k : E) (lam_k : F)
    (ρ ε_k D : ℝ) : almSubGrad grad_f A b x_k lam_k ρ ε_k D = fun x ↦
      grad_f x + A.adjoint lam_k + ρ • A.adjoint (A x - b) +
        (ε_k / (4 * D ^ 2)) • (x - x_k) := by rfl

@[simp, grind =]
theorem almSubGrad_apply (grad_f : E → E) (A : E →L[ℝ] F) (b : F) (x_k : E) (lam_k : F)
    (ρ ε_k D : ℝ) (x : E) : almSubGrad grad_f A b x_k lam_k ρ ε_k D x =
      grad_f x + A.adjoint lam_k + ρ • A.adjoint (A x - b) +
        (ε_k / (4 * D ^ 2)) • (x - x_k) := by rfl

/-- Lipschitz gradient regularity of `almSubSmooth` with constant
`almSmoothLip L_f ρ A + almSubMu ε_k D`. -/
theorem hasLipschitzGrad_almSubSmooth {f : E → ℝ} {grad_f : E → E} {A : E →L[ℝ] F} {b : F}
    {x_k : E} {lam_k : F} {L_f ρ ε_k D : ℝ}
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hρ : 0 ≤ ρ) (hε_k : 0 ≤ ε_k) :
    TauCeti.HasLipschitzGrad (almSmoothLip L_f ρ A + almSubMu ε_k D)
      (almSubSmooth f A b x_k lam_k ρ ε_k D) (almSubGrad grad_f A b x_k lam_k ρ ε_k D) := by
  have hlag := hasLipschitzGrad_linearAugLagrangian (A := A) (b := b) hf_lip hρ lam_k
  have hμ_nn : 0 ≤ almSubMu ε_k D := by rw [almSubMu_def]; positivity
  refine ⟨add_nonneg hlag.nonneg hμ_nn, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum := (hlag.hasFDerivAt x).add (hasFDerivAt_half_mul_norm_sq_sub (almSubMu ε_k D) x_k x)
    have hfun : (fun z ↦ linearAugLagrangian f A b ρ z lam_k) +
        (fun z ↦ almSubMu ε_k D / 2 * ‖z - x_k‖ ^ 2) =
        almSubSmooth f A b x_k lam_k ρ ε_k D := by
      funext z; dsimp only [Pi.add_apply]; rw [almSubSmooth_apply, almSubMu_def]; ring
    rw [← hfun, almSubGrad_apply]
    exact hsum.congr_fderiv (by ext v; simp [almSubMu_def])
  · have hdiff :
        almSubGrad grad_f A b x_k lam_k ρ ε_k D x -
          almSubGrad grad_f A b x_k lam_k ρ ε_k D y =
        ((grad_f x + A.adjoint lam_k + ρ • A.adjoint (A x - b)) -
          (grad_f y + A.adjoint lam_k + ρ • A.adjoint (A y - b))) +
          almSubMu ε_k D • (x - y) := by simp only [almSubGrad_apply, almSubMu_def]; module
    rw [hdiff]
    calc ‖_ + _‖ ≤ ‖(grad_f x + A.adjoint lam_k + ρ • A.adjoint (A x - b)) -
            (grad_f y + A.adjoint lam_k + ρ • A.adjoint (A y - b))‖ +
            ‖almSubMu ε_k D • (x - y)‖ := norm_add_le _ _
      _ ≤ (L_f + ρ * ‖A‖ ^ 2) * ‖x - y‖ + almSubMu ε_k D * ‖x - y‖ := by
          rw [norm_smul, Real.norm_of_nonneg hμ_nn]; exact add_le_add (hlag.lipschitz x y) le_rfl
      _ = (almSmoothLip L_f ρ A + almSubMu ε_k D) * ‖x - y‖ := by rw [almSmoothLip_def]; ring

/-- Single outer step of I-ALM (Algorithm `\ref{alg:al}` Steps 1 and 2). -/
def IsAlmStep (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    (L_f ρ ε₀ α ε σ D : ℝ) (k : ℕ) (tx_k x_next : E) (lam_k lam_next : F) : Prop :=
  let ε_k := almTol ε₀ α ε σ ρ k
  let η_k := almStepSize L_f ρ A ε_k D
  let grad_Lρ := fun x : E ↦ grad_f x + A.adjoint lam_k + ρ • A.adjoint (A x - b)
  ‖TauCeti.gradMapping grad_Lρ h η_k tx_k‖ ≤ ε_k / (2 * D) ∧
    x_next = TauCeti.proxGradStep grad_Lρ h η_k tx_k ∧
    lam_next = lam_k + ρ • (A x_next - b)

/-- Definitional formula for `IsAlmStep`. -/
theorem isAlmStep_def (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    (L_f ρ ε₀ α ε σ D : ℝ) (k : ℕ) (tx_k x_next : E) (lam_k lam_next : F) :
    IsAlmStep grad_f h A b L_f ρ ε₀ α ε σ D k tx_k x_next lam_k lam_next =
      (‖TauCeti.gradMapping (fun x : E ↦ grad_f x + A.adjoint lam_k + ρ • A.adjoint (A x - b))
          h (almStepSize L_f ρ A (almTol ε₀ α ε σ ρ k) D) tx_k‖ ≤
          almTol ε₀ α ε σ ρ k / (2 * D) ∧
        x_next = TauCeti.proxGradStep
          (fun x : E ↦ grad_f x + A.adjoint lam_k + ρ • A.adjoint (A x - b)) h
          (almStepSize L_f ρ A (almTol ε₀ α ε σ ρ k) D) tx_k ∧
        lam_next = lam_k + ρ • (A x_next - b)) := by rfl

@[simp, grind =]
theorem isAlmStep_iff {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {L_f ρ ε₀ α ε σ D : ℝ} {k : ℕ} {tx_k x_next : E} {lam_k lam_next : F} :
    IsAlmStep grad_f h A b L_f ρ ε₀ α ε σ D k tx_k x_next lam_k lam_next ↔
      ‖TauCeti.gradMapping (fun x : E ↦ grad_f x + A.adjoint lam_k + ρ • A.adjoint (A x - b))
          h (almStepSize L_f ρ A (almTol ε₀ α ε σ ρ k) D) tx_k‖ ≤
          almTol ε₀ α ε σ ρ k / (2 * D) ∧
        x_next = TauCeti.proxGradStep
          (fun x : E ↦ grad_f x + A.adjoint lam_k + ρ • A.adjoint (A x - b)) h
          (almStepSize L_f ρ A (almTol ε₀ α ε σ ρ k) D) tx_k ∧
        lam_next = lam_k + ρ • (A x_next - b) := by rfl

/-- Finite `K`-step prefix of Algorithm `\ref{alg:al}`. -/
def IsAlmPrefix (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    (L_f ρ ε₀ α ε σ D : ℝ) (x tx : ℕ → E) (lam : ℕ → F) (K : ℕ) : Prop :=
  h (x 0) ≠ ⊤ ∧ lam 0 = 0 ∧
    ∀ k < K, IsAlmStep grad_f h A b L_f ρ ε₀ α ε σ D k (tx k) (x (k + 1)) (lam k) (lam (k + 1))

/-- Definitional formula for `IsAlmPrefix`. -/
theorem isAlmPrefix_def (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    (L_f ρ ε₀ α ε σ D : ℝ) (x tx : ℕ → E) (lam : ℕ → F) (K : ℕ) :
    IsAlmPrefix grad_f h A b L_f ρ ε₀ α ε σ D x tx lam K = (h (x 0) ≠ ⊤ ∧ lam 0 = 0 ∧ ∀ k < K,
      IsAlmStep grad_f h A b L_f ρ ε₀ α ε σ D k (tx k) (x (k + 1)) (lam k) (lam (k + 1))) := by rfl

@[simp, grind =]
theorem isAlmPrefix_iff {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {L_f ρ ε₀ α ε σ D : ℝ} {x tx : ℕ → E} {lam : ℕ → F} {K : ℕ} :
    IsAlmPrefix grad_f h A b L_f ρ ε₀ α ε σ D x tx lam K ↔ (h (x 0) ≠ ⊤ ∧ lam 0 = 0 ∧ ∀ k < K,
      IsAlmStep grad_f h A b L_f ρ ε₀ α ε σ D k (tx k) (x (k + 1)) (lam k) (lam (k + 1))) := by rfl

/-- Every primal iterate `x k` (`k ≤ K`) along an I-ALM prefix lies in `dom h`. -/
theorem IsAlmPrefix.x_dom {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {L_f ρ ε₀ α ε σ D : ℝ} {x tx : ℕ → E} {lam : ℕ → F} {K : ℕ}
    (hh : IsClosedProperConvex h) (hL_f : 0 ≤ L_f) (hρ : 0 < ρ) (hε₀ : 0 ≤ ε₀)
    (hα : 0 ≤ α) (hσ : 0 < σ) (hε : 0 < ε) (hD : 0 < D)
    (hpref : IsAlmPrefix grad_f h A b L_f ρ ε₀ α ε σ D x tx lam K) :
    ∀ k ≤ K, h (x k) ≠ ⊤ := by
  intro k hk; rcases k with _ | k
  · exact hpref.1
  · rw [(hpref.2.2 k hk).2.1]
    exact TauCeti.apply_proxGradStep_ne_top _ hh.isProper hh.lowerSemicontinuous hh.convex_epigraph
      (almStepSize_pos hL_f hρ.le (almTol_pos hε₀ hα hσ hρ hε k) hD A) (tx k)

/-- Stopping condition in Step 3 of Algorithm `\ref{alg:al}`. -/
def IsAlmStop (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    (L_f ρ ε ε_k D : ℝ) (tx_k x_next : E) (lam_k : F) : Prop :=
  ‖TauCeti.gradMapping (fun x : E ↦ grad_f x + A.adjoint lam_k + ρ • A.adjoint (A x - b))
      h (almStepSize L_f ρ A ε_k D) tx_k‖ ≤ ε / 2 ∧
    ‖A x_next - b‖ ≤ ε

/-- Definitional formula for `IsAlmStop`. -/
theorem isAlmStop_def (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    (L_f ρ ε ε_k D : ℝ) (tx_k x_next : E) (lam_k : F) :
    IsAlmStop grad_f h A b L_f ρ ε ε_k D tx_k x_next lam_k =
      (‖TauCeti.gradMapping (fun x : E ↦ grad_f x + A.adjoint lam_k + ρ • A.adjoint (A x - b))
          h (almStepSize L_f ρ A ε_k D) tx_k‖ ≤ ε / 2 ∧ ‖A x_next - b‖ ≤ ε) := by rfl

@[simp, grind =]
theorem isAlmStop_iff {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {L_f ρ ε ε_k D : ℝ} {tx_k x_next : E} {lam_k : F} :
    IsAlmStop grad_f h A b L_f ρ ε ε_k D tx_k x_next lam_k ↔
      ‖TauCeti.gradMapping (fun x : E ↦ grad_f x + A.adjoint lam_k + ρ • A.adjoint (A x - b))
          h (almStepSize L_f ρ A ε_k D) tx_k‖ ≤ ε / 2 ∧ ‖A x_next - b‖ ≤ ε := by rfl

/-- An I-ALM step satisfying the Step 3 stopping criterion yields an `ε`-primal-dual solution. -/
theorem isEpsPrimalDualSol_of_isAlmStep_of_isAlmStop {f : E → ℝ} {grad_f : E → E} {h : E → EReal}
    {A : E →L[ℝ] F} {b : F} {L_f ρ ε₀ α ε σ D : ℝ} {k : ℕ} {tx_k x_next : E} {lam_k lam_next : F}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hρ : 0 < ρ) (hD : 0 < D)
    (hε : 0 < ε) (hε₀ : 0 ≤ ε₀) (hα : 0 ≤ α) (hσ : 0 < σ)
    (hstep : IsAlmStep grad_f h A b L_f ρ ε₀ α ε σ D k tx_k x_next lam_k lam_next)
    (hstop : IsAlmStop grad_f h A b L_f ρ ε (almTol ε₀ α ε σ ρ k) D tx_k x_next lam_k) :
    IsEpsPrimalDualSol grad_f h A b ε x_next lam_next := by
  obtain ⟨_, hx_eq, hlam_eq⟩ := isAlmStep_iff.1 hstep
  obtain ⟨hgrad, hfeas⟩ := isAlmStop_iff.1 hstop
  have hε_k := almTol_pos hε₀ hα hσ hρ hε k
  have hη := almStepSize_pos hf_lip.nonneg hρ.le hε_k hD A
  have hηM := (almStepSize_mul_le_one hf_lip.nonneg hρ.le hε_k hD A).1
  rw [almSmoothLip_def] at hηM
  obtain ⟨w, hw_sub, _, hv_norm⟩ :=
    exists_mem_subdifferential_linearLagrangian_of_norm_gradMapping_le
      hh hf_conv hf_lip hρ.le hη hηM lam_k hgrad
  have hx_dom : h x_next ≠ ⊤ := hx_eq ▸
    TauCeti.apply_proxGradStep_ne_top _ hh.isProper hh.lowerSemicontinuous hh.convex_epigraph
      hη tx_k
  rw [← hx_eq] at hw_sub hv_norm; rw [← hlam_eq] at hv_norm
  exact isEpsPrimalDualSol_iff.2 ⟨hε, hx_dom, w, hw_sub, hv_norm, hfeas⟩

end AlmSmoothAndSteps

/-! ### 2. Inner ACG complexity -/

section AlmInnerComplexity

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hprod : 0 ≤ 2 * (Real.sqrt a * Real.sqrt b) := by positivity
  calc a + b = Real.sqrt a ^ 2 + Real.sqrt b ^ 2 := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by linarith

private lemma log_one_add_ge_div {u : ℝ} (hu : 0 < u) : u / (1 + u) ≤ Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have hle := Real.log_le_sub_one_of_pos (inv_pos.2 h1u)
  rw [Real.log_inv] at hle
  have hid : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [h1u.ne']; ring
  linarith

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Explicit inner ACG iteration bound for achieving `‖G^{η_k}_{L_ρ}(tx)‖ ≤ ε_k / (2 * D)`. -/
def almInnerBound (L_f ρ D : ℝ) (A : E →L[ℝ] F) (ε_k : ℝ) : ℕ :=
  let L := almSmoothLip L_f ρ A; let μ := almSubMu ε_k D; let s := Real.sqrt (μ / (2 * L))
  1 + Nat.ceil (((2 + s) / (2 * s)) * Real.log (2 * (8 * D ^ 2 * (2 * L + μ) / ε_k) ^ 2))

/-- Definitional formula for `almInnerBound`. -/
theorem almInnerBound_def (L_f ρ D : ℝ) (A : E →L[ℝ] F) (ε_k : ℝ) :
    almInnerBound L_f ρ D A ε_k =
      let L := almSmoothLip L_f ρ A; let μ := almSubMu ε_k D; let s := Real.sqrt (μ / (2 * L))
      1 + Nat.ceil
        (((2 + s) / (2 * s)) * Real.log (2 * (8 * D ^ 2 * (2 * L + μ) / ε_k) ^ 2)) := by rfl

section CompleteInner

variable [CompleteSpace E] [CompleteSpace F]

/-- Inner ACG termination guarantee: after
`j ≥ almInnerBound L_f ρ D A ε_k` ACG iterations, `acgTildeX g grad_g h L μ x_k (j - 1)` satisfies
`‖G^{η_k}_{L_ρ(·, lam_k)}(tx)‖ ≤ ε_k / (2 * D)`. -/
theorem alm_inner_gradMapping_le {f : E → ℝ} {grad_f : E → E} {h : E → EReal}
    {A : E →L[ℝ] F} {b : F} {L_f ρ D ε_k : ℝ} {x_k : E} {lam_k : F} {j : ℕ}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hρ : 0 ≤ ρ)
    (hM_pos : 0 < almSmoothLip L_f ρ A) (hD_pos : 0 < D)
    (hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D)
    (hε_k : 0 < ε_k) (hx_k : h x_k ≠ ⊤) (hj : almInnerBound L_f ρ D A ε_k ≤ j) :
    let L := almSmoothLip L_f ρ A; let μ := almSubMu ε_k D
    let g := almSubSmooth f A b x_k lam_k ρ ε_k D
    let grad_g := almSubGrad grad_f A b x_k lam_k ρ ε_k D
    let tx := acgTildeX g grad_g h L μ x_k (j - 1)
    ‖TauCeti.gradMapping (fun x : E ↦ grad_f x + A.adjoint lam_k + ρ • A.adjoint (A x - b))
        h (almStepSize L_f ρ A ε_k D) tx‖ ≤ ε_k / (2 * D) := by
  dsimp only
  set L := almSmoothLip L_f ρ A; set μ := almSubMu ε_k D; set s := Real.sqrt (μ / (2 * L))
  set R : ℝ := 8 * D ^ 2 * (2 * L + μ) / ε_k
  set g := almSubSmooth f A b x_k lam_k ρ ε_k D
  set grad_g := almSubGrad grad_f A b x_k lam_k ρ ε_k D
  have hμ_pos : 0 < μ := by dsimp only [μ]; rw [almSubMu_def]; positivity
  have hs_pos : 0 < s := Real.sqrt_pos.2 (div_pos hμ_pos (by positivity))
  have hR_pos : 0 < R := by positivity
  have hg_sc := strongConvexOn_almSubSmooth (f := f) (A := A) (b := b) (x_k := x_k)
    (lam_k := lam_k) (ρ := ρ) (ε_k := ε_k) (D := D) hf_conv hρ
  have hg_lip := hasLipschitzGrad_almSubSmooth (x_k := x_k) (lam_k := lam_k) (A := A) (b := b)
    (ε_k := ε_k) (D := D) hf_lip hρ hε_k.le
  have hψ_sc := IsClosedProperStrongConvex.erealCompositeObj hμ_pos.le hg_sc hg_lip.continuous hh
  obtain ⟨xStar, ⟨hxStar_top, hxStar_min⟩, _⟩ := hψ_sc.existsUnique_isMin hμ_pos
  have hxStar_dom : h xStar ≠ ⊤ := TauCeti.erealCompositeObj_eq_top_iff.not.1 hxStar_top
  have hj1 : 1 ≤ j := by
    rw [almInnerBound_def] at hj
    exact (Nat.le_add_right 1 _).trans hj
  set m := j - 1
  have hm_real : ((2 + s) / (2 * s)) * Real.log (2 * R ^ 2) ≤ (m : ℝ) := by
    rw [almInnerBound_def] at hj
    have hj' : 1 + ⌈(2 + s) / (2 * s) * Real.log (2 * R ^ 2)⌉₊ ≤ 1 + m := by
      dsimp only [L, μ, s, R] at hj ⊢; omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_of_add_le_add_left hj'))
  have hlog_u : s / (2 + s) ≤ Real.log (1 + s / 2) := by
    have h1 := log_one_add_ge_div (half_pos hs_pos)
    rwa [show (s / 2) / (1 + s / 2) = s / (2 + s) by
      field_simp [show (2 : ℝ) + s ≠ 0 by linarith]] at h1
  have hpow_ge : 2 * R ^ 2 ≤ (1 + s / 2) ^ (2 * m) := by
    refine (Real.log_le_log_iff (by positivity) (by positivity)).1 ?_
    have hmul := mul_le_mul_of_nonneg_right hm_real (by positivity : 0 ≤ 2 * (s / (2 + s)))
    have hlhs : ((2 + s) / (2 * s)) * Real.log (2 * R ^ 2) * (2 * (s / (2 + s))) =
        Real.log (2 * R ^ 2) := by field_simp [hs_pos.ne', show (2 : ℝ) + s ≠ 0 by linarith]
    have hrhs : (m : ℝ) * (2 * (s / (2 + s))) ≤ Real.log ((1 + s / 2) ^ (2 * m)) := by
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      calc (m : ℝ) * (2 * (s / (2 + s))) = (2 * (m : ℝ)) * (s / (2 + s)) := by ring
        _ ≤ (2 * (m : ℝ)) * Real.log (1 + s / 2) :=
            mul_le_mul_of_nonneg_left hlog_u (by positivity)
    exact hlhs.symm.trans_le (hmul.trans hrhs)
  have hL_ACum_ge : R ^ 2 ≤ L * acgACum L μ (m + 1) := by
    have hmax :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity : 0 ≤ (2 * L)⁻¹)).trans
        (acgACum_ge_max (μ := μ) hM_pos hμ_pos.le m)
    calc R ^ 2 = L * ((2 * L)⁻¹ * (2 * R ^ 2)) := by field_simp [hM_pos.ne']
      _ ≤ L * ((2 * L)⁻¹ * (1 + s / 2) ^ (2 * m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_ge (by positivity)) hM_pos.le
      _ ≤ L * acgACum L μ (m + 1) := mul_le_mul_of_nonneg_left hmax hM_pos.le
  have hsqrt_ge : R ≤ Real.sqrt (L * acgACum L μ (m + 1)) := by
    simpa only [Real.sqrt_sq hR_pos.le] using Real.sqrt_le_sqrt hL_ACum_ge
  have hgrad_eps :
      ‖TauCeti.gradMapping grad_g h (Real.toNNReal (2 * L + μ)⁻¹)
          (acgTildeX g grad_g h L μ x_k m)‖ ≤ ε_k / (8 * D) := by
    calc _ ≤ (2 * L + μ) * ‖xStar - x_k‖ / Real.sqrt (L * acgACum L μ (m + 1)) :=
            acg_gradMapping_norm_le hh hM_pos hμ_pos.le hg_sc hg_lip hx_k hxStar_min
              (Nat.succ_pos m)
      _ ≤ (2 * L + μ) * D / Real.sqrt (L * acgACum L μ (m + 1)) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hD xStar x_k hxStar_dom hx_k) (by positivity))
          (Real.sqrt_nonneg _)
      _ ≤ (2 * L + μ) * D / R := div_le_div_of_nonneg_left (by positivity) hR_pos hsqrt_ge
      _ = ε_k / (8 * D) := by
          dsimp only [R]; field_simp [hD_pos.ne', hε_k.ne', (by positivity : 0 < 2 * L + μ).ne']
  have hfun : (fun z : E ↦
      (grad_f z + A.adjoint lam_k + ρ • A.adjoint (A z - b)) + μ • (z - x_k)) = grad_g := by
    funext z; simp only [grad_g, almSubGrad_apply, μ, almSubMu_def]
  have hgrad_g' :
      ‖TauCeti.gradMapping
          (fun z : E ↦ (grad_f z + A.adjoint lam_k + ρ • A.adjoint (A z - b)) + μ • (z - x_k))
          h (almStepSize L_f ρ A ε_k D) (acgTildeX g grad_g h L μ x_k m)‖ ≤
        ε_k / (8 * D) := by
    rw [hfun, almStepSize_def]
    exact hgrad_eps
  exact norm_gradMapping_le_div_two_mul_of_add_quad_le hh
    (almStepSize_pos hf_lip.nonneg hρ hε_k hD_pos A) hD_pos hμ_pos.le
    (almStepSize_mul_le_one hf_lip.nonneg hρ hε_k hD_pos A).2 le_rfl hD hx_k hgrad_g'

/-- Running at least `almInnerBound L_f ρ D A (almTol ε₀ α ε σ ρ k)` iterations of ACG produces
an I-ALM step `(tx_k, x_next, lam_next)`. -/
theorem isAlmStep_of_acg_ge_almInnerBound {f : E → ℝ} {grad_f : E → E} {h : E → EReal}
    {A : E →L[ℝ] F} {b : F} {L_f ρ ε₀ α ε σ D : ℝ} {x_k : E} {lam_k : F} {k j : ℕ}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hρ : 0 < ρ)
    (hM_pos : 0 < almSmoothLip L_f ρ A) (hD_pos : 0 < D)
    (hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D)
    (hε : 0 < ε) (hε₀ : 0 ≤ ε₀) (hα : 0 ≤ α) (hσ : 0 < σ) (hx_k : h x_k ≠ ⊤)
    (hj : almInnerBound L_f ρ D A (almTol ε₀ α ε σ ρ k) ≤ j) :
    let ε_k := almTol ε₀ α ε σ ρ k; let η_k := almStepSize L_f ρ A ε_k D
    let L := almSmoothLip L_f ρ A; let μ := almSubMu ε_k D
    let tx_k := acgTildeX (almSubSmooth f A b x_k lam_k ρ ε_k D)
      (almSubGrad grad_f A b x_k lam_k ρ ε_k D) h L μ x_k (j - 1)
    let x_next := TauCeti.proxGradStep
      (fun x : E ↦ grad_f x + A.adjoint lam_k + ρ • A.adjoint (A x - b)) h η_k tx_k
    IsAlmStep grad_f h A b L_f ρ ε₀ α ε σ D k tx_k x_next lam_k (lam_k + ρ • (A x_next - b)) :=
  ⟨alm_inner_gradMapping_le hh hf_conv hf_lip hρ.le hM_pos hD_pos hD
    (almTol_pos hε₀ hα hσ hρ hε k) hx_k hj, rfl, rfl⟩

end CompleteInner

/-- Explicit `O~(1 + D * (√L_f + √ρ * ‖A‖) / (√(σ * ρ) * ε))` upper bound on `almInnerBound`
whenever `σ * ρ * ε ^ 2 / 2 ≤ ε_k` (`\label{prop:alm_inner_complexity}`,
`\eqref{cmplx:inner_alm}`). -/
theorem almInnerBound_le {L_f ρ ε σ D ε_k : ℝ} {A : E →L[ℝ] F}
    (hL_f : 0 ≤ L_f) (hρ : 0 < ρ) (hM_pos : 0 < almSmoothLip L_f ρ A) (hD_pos : 0 < D)
    (hσ : 0 < σ) (hε : 0 < ε) (hε_k : σ * ρ * ε ^ 2 / 2 ≤ ε_k) :
    (almInnerBound L_f ρ D A ε_k : ℝ) ≤
      2 + (1 / 2 + 4 * D * (Real.sqrt L_f + Real.sqrt ρ * ‖A‖) / (Real.sqrt (σ * ρ) * ε)) *
        Real.log (2 * (32 * D ^ 2 * almSmoothLip L_f ρ A / (σ * ρ * ε ^ 2) + 2) ^ 2) := by
  set L := almSmoothLip L_f ρ A; set μ := almSubMu ε_k D; set s := Real.sqrt (μ / (2 * L))
  set R : ℝ := 8 * D ^ 2 * (2 * L + μ) / ε_k
  set Rmax : ℝ := 32 * D ^ 2 * L / (σ * ρ * ε ^ 2) + 2
  have hεmin_pos : 0 < σ * ρ * ε ^ 2 / 2 := by positivity
  have hεk_pos : 0 < ε_k := lt_of_lt_of_le hεmin_pos hε_k
  have hs_pos : 0 < s :=
    Real.sqrt_pos.2 (div_pos (by dsimp only [μ]; rw [almSubMu_def]; positivity) (by positivity))
  have hR_eq : R = 16 * D ^ 2 * L / ε_k + 2 := by
    dsimp only [R, μ, almSubMu]; field_simp [hD_pos.ne', hεk_pos.ne']; ring
  have hR_ge2 : 2 ≤ R := by rw [hR_eq]; linarith [show 0 ≤ 16 * D ^ 2 * L / ε_k by positivity]
  have hR_le : R ≤ Rmax := by
    rw [hR_eq]
    have hinv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 16 * D ^ 2 * L) hεmin_pos hε_k
    have hid : 16 * D ^ 2 * L / (σ * ρ * ε ^ 2 / 2) = 32 * D ^ 2 * L / (σ * ρ * ε ^ 2) := by ring
    linarith
  have hlog_nn : 0 ≤ Real.log (2 * R ^ 2) := Real.log_nonneg (by nlinarith)
  have hlog_le : Real.log (2 * R ^ 2) ≤ Real.log (2 * Rmax ^ 2) :=
    Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hR_le 2) (by norm_num))
  have hsqrt_L : Real.sqrt L ≤ Real.sqrt L_f + Real.sqrt ρ * ‖A‖ := by
    calc Real.sqrt L = Real.sqrt (L_f + ρ * ‖A‖ ^ 2) := by dsimp only [L]; rw [almSmoothLip_def]
      _ ≤ Real.sqrt L_f + Real.sqrt (ρ * ‖A‖ ^ 2) := sqrt_add_le hL_f (by positivity)
      _ = Real.sqrt L_f + Real.sqrt ρ * ‖A‖ := by
          rw [Real.sqrt_mul hρ.le, Real.sqrt_sq (norm_nonneg A)]
  have hs_inv_le : s⁻¹ ≤ 4 * D * (Real.sqrt L_f + Real.sqrt ρ * ‖A‖) / (Real.sqrt (σ * ρ) * ε) := by
    have hs_inv_eq : s⁻¹ = Real.sqrt (8 * D ^ 2 * L / ε_k) := by
      dsimp only [s, μ, almSubMu]; rw [← Real.sqrt_inv]; congr 1
      field_simp [hD_pos.ne', hεk_pos.ne', hM_pos.ne']; norm_num
    have hrad_le : 8 * D ^ 2 * L / ε_k ≤ (4 * D / (Real.sqrt (σ * ρ) * ε)) ^ 2 * L := by
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * D ^ 2 * L) hεmin_pos hε_k
      have hsq : (4 * D / (Real.sqrt (σ * ρ) * ε)) ^ 2 * L =
          8 * D ^ 2 * L / (σ * ρ * ε ^ 2 / 2) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hσ hρ).le]; ring
      exact hdiv.trans_eq hsq.symm
    calc s⁻¹ = Real.sqrt (8 * D ^ 2 * L / ε_k) := hs_inv_eq
      _ ≤ Real.sqrt ((4 * D / (Real.sqrt (σ * ρ) * ε)) ^ 2 * L) := Real.sqrt_le_sqrt hrad_le
      _ = 4 * D * Real.sqrt L / (Real.sqrt (σ * ρ) * ε) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
      _ ≤ 4 * D * (Real.sqrt L_f + Real.sqrt ρ * ‖A‖) / (Real.sqrt (σ * ρ) * ε) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_L (by positivity))
            (by positivity)
  have hcoeff_le : (2 + s) / (2 * s) ≤
      1 / 2 + 4 * D * (Real.sqrt L_f + Real.sqrt ρ * ‖A‖) / (Real.sqrt (σ * ρ) * ε) := by
    have hcoeff_eq : (2 + s) / (2 * s) = 1 / 2 + s⁻¹ := by field_simp [hs_pos.ne']; ring
    linarith
  have hceil_lt := Nat.ceil_lt_add_one (mul_nonneg (by positivity) hlog_nn :
    0 ≤ ((2 + s) / (2 * s)) * Real.log (2 * R ^ 2))
  have hbound_nat : (almInnerBound L_f ρ D A ε_k : ℝ) ≤
      2 + ((2 + s) / (2 * s)) * Real.log (2 * R ^ 2) := by
    rw [almInnerBound_def, Nat.cast_add, Nat.cast_one]; linarith
  linarith [mul_le_mul hcoeff_le hlog_le hlog_nn (by positivity)]

end AlmInnerComplexity

/-! ### 3. Dual lower model properties -/

section AlmDualGamma

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Dual lower model `Γ^L_k(ν) = -L(x_next, ν) + (2 * ρ)⁻¹ * ‖ν - lam_k‖ ^ 2`. -/
def almDualGamma (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F) (x_next : E)
    (lam_k : F) (ρ : ℝ) (ν : F) : EReal :=
  ((-linearLagrangian (TauCeti.compositeObj f h) A b x_next ν +
    (2 * ρ)⁻¹ * ‖ν - lam_k‖ ^ 2 : ℝ) : EReal)

/-- Unapplied definitional formula for `almDualGamma`. -/
theorem almDualGamma_def (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F) (x_next : E)
    (lam_k : F) (ρ : ℝ) : almDualGamma f h A b x_next lam_k ρ = fun ν ↦
      ((-linearLagrangian (TauCeti.compositeObj f h) A b x_next ν +
        (2 * ρ)⁻¹ * ‖ν - lam_k‖ ^ 2 : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem almDualGamma_apply (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F) (x_next : E)
    (lam_k : F) (ρ : ℝ) (ν : F) : almDualGamma f h A b x_next lam_k ρ ν =
      ((-linearLagrangian (TauCeti.compositeObj f h) A b x_next ν +
        (2 * ρ)⁻¹ * ‖ν - lam_k‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Closedness, properness, and `ρ⁻¹`-strong convexity of `almDualGamma` when `0 < ρ`. -/
theorem isClosedProperStrongConvex_almDualGamma (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F)
    (b : F) (x_next : E) (lam_k : F) {ρ : ℝ} (hρ : 0 < ρ) :
    IsClosedProperStrongConvex ρ⁻¹ (almDualGamma f h A b x_next lam_k ρ) := by
  let ψ : F → ℝ := fun ν ↦
    -linearLagrangian (TauCeti.compositeObj f h) A b x_next ν + (2 * ρ)⁻¹ * ‖ν - lam_k‖ ^ 2
  have hsc : StrongConvexOn univ ρ⁻¹ ψ := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun ν : F ↦ ψ ν - ρ⁻¹ / 2 * ‖ν‖ ^ 2) = fun ν : F ↦
        (-⟪ν, A x_next - b⟫ - ρ⁻¹ * ⟪ν, lam_k⟫) +
          (-TauCeti.compositeObj f h x_next + ρ⁻¹ / 2 * ‖lam_k‖ ^ 2) := by
      ext ν; simp only [ψ, linearLagrangian_def, norm_sub_sq_real]
      rw [show (2 * ρ)⁻¹ = ρ⁻¹ / 2 by ring]; ring
    have hlin : ConvexOn ℝ univ (fun ν : F ↦ -⟪ν, A x_next - b⟫ - ρ⁻¹ * ⟪ν, lam_k⟫) :=
      ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
        simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]; linarith⟩
    exact heq ▸ hlin.add_const _
  exact IsClosedProperStrongConvex.of_strongConvexOn_continuous (inv_nonneg.2 hρ.le) hsc
    (by simp only [linearLagrangian_def]; fun_prop)

/-- Pointwise dual upper bound (`\label{lem:gamma_dual_props_alm}`(a),
`\eqref{ineq:gamma_dual_lb}`). -/
theorem almDualGamma_le_neg_dual [FiniteDimensional ℝ E] {f : E → ℝ} {h : E → EReal}
    {A : E →L[ℝ] F} {b : F} (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤}) {x_next : E} (hx_next : h x_next ≠ ⊤)
    (lam_k : F) (ρ : ℝ) (ν : F) :
    almDualGamma f h A b x_next lam_k ρ ν ≤
      ((-linearCompositeDualObj f h A b ν + (2 * ρ)⁻¹ * ‖ν - lam_k‖ ^ 2 : ℝ) : EReal) := by
  rw [almDualGamma_apply, EReal.coe_le_coe_iff]
  linarith [linearCompositeDualObj_le_linearLagrangian hh hf_cont hdom_bdd A b ν hx_next]

/-- Global optimality of `lam_next = lam_k + ρ • (A x_next - b)` for `almDualGamma` when `0 < ρ`
(`\label{lem:gamma_dual_props_alm}`(b), `\eqref{def:lambda_min}`). -/
theorem alm_next_lam_isMin_dualGamma (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    (x_next : E) (lam_k : F) {ρ : ℝ} (hρ : 0 < ρ) (ν : F) :
    let lam_next := lam_k + ρ • (A x_next - b)
    almDualGamma f h A b x_next lam_k ρ lam_next ≤ almDualGamma f h A b x_next lam_k ρ ν := by
  dsimp only; set lam_next := lam_k + ρ • (A x_next - b)
  rw [almDualGamma_apply, almDualGamma_apply, EReal.coe_le_coe_iff]
  have hsub_lam : lam_next - lam_k = ρ • (A x_next - b) := by simp only [lam_next]; abel
  have hnorm_diff : ‖ν - lam_k‖ ^ 2 - ‖lam_next - lam_k‖ ^ 2 =
      ‖ν - lam_next‖ ^ 2 + 2 * ρ * ⟪ν - lam_next, A x_next - b⟫ := by
    rw [show ν - lam_k = (ν - lam_next) + ρ • (A x_next - b) by rw [← hsub_lam]; abel,
      hsub_lam, norm_add_sq_real, real_inner_smul_right]; ring
  have hinner :
      linearLagrangian (TauCeti.compositeObj f h) A b x_next lam_next -
        linearLagrangian (TauCeti.compositeObj f h) A b x_next ν =
        -⟪ν - lam_next, A x_next - b⟫ := by
    simp only [linearLagrangian_def]
    rw [show TauCeti.compositeObj f h x_next + ⟪lam_next, A x_next - b⟫ -
        (TauCeti.compositeObj f h x_next + ⟪ν, A x_next - b⟫) =
        -(⟪ν, A x_next - b⟫ - ⟪lam_next, A x_next - b⟫) by ring, ← inner_sub_left]
  have hgap :
      (-linearLagrangian (TauCeti.compositeObj f h) A b x_next ν +
          (2 * ρ)⁻¹ * ‖ν - lam_k‖ ^ 2) -
        (-linearLagrangian (TauCeti.compositeObj f h) A b x_next lam_next +
          (2 * ρ)⁻¹ * ‖lam_next - lam_k‖ ^ 2) = (2 * ρ)⁻¹ * ‖ν - lam_next‖ ^ 2 := by
    calc _ = (linearLagrangian (TauCeti.compositeObj f h) A b x_next lam_next -
            linearLagrangian (TauCeti.compositeObj f h) A b x_next ν) +
            (2 * ρ)⁻¹ * (‖ν - lam_k‖ ^ 2 - ‖lam_next - lam_k‖ ^ 2) := by ring
      _ = -⟪ν - lam_next, A x_next - b⟫ +
            (2 * ρ)⁻¹ * (‖ν - lam_next‖ ^ 2 + 2 * ρ * ⟪ν - lam_next, A x_next - b⟫) := by
          rw [hinner, hnorm_diff]
      _ = (2 * ρ)⁻¹ * ‖ν - lam_next‖ ^ 2 := by field_simp [hρ.ne']; ring
  linarith [show 0 ≤ (2 * ρ)⁻¹ * ‖ν - lam_next‖ ^ 2 by positivity]

end AlmDualGamma

/-! ### 4. LOrA reduction and stopping dichotomy -/

section AlmLoraReduction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Single-step dichotomy (`\label{prop:alm_contrapositive}`, `\eqref{ineq:alm_flora_ineq}`):
every valid I-ALM step realizes either a LOrA step for `-d` OR an `ε`-primal-dual solution. -/
theorem alm_step_lora_or_stop [CompleteSpace F]
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {L_f ρ ε₀ α ε σ D : ℝ} {k : ℕ} {tx_k x_next : E} {lam_k lam_next : F}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hρ : 0 < ρ) (hD_pos : 0 < D)
    (hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (hε : 0 < ε) (hε₀ : 0 ≤ ε₀) (hα : 0 ≤ α) (hσ_pos : 0 < σ) (hσρ : 2 * σ * ρ ≤ D / ε)
    (hstep : IsAlmStep grad_f h A b L_f ρ ε₀ α ε σ D k tx_k x_next lam_k lam_next) :
    IsLoraStep (fun ν : F ↦ ((-linearCompositeDualObj f h A b ν : ℝ) : EReal))
        σ ρ lam_k lam_next lam_next (almDualGamma f h A b x_next lam_k ρ) ⊤ (ε₀ * α ^ k) ∨
      IsEpsPrimalDualSol grad_f h A b ε x_next lam_next := by
  obtain ⟨hgrad_k, hx_eq, hlam_eq⟩ := isAlmStep_iff.1 hstep
  set ε_k := almTol ε₀ α ε σ ρ k; set η_k := almStepSize L_f ρ A ε_k D
  have hε_k_pos : 0 < ε_k := almTol_pos hε₀ hα hσ_pos hρ hε k
  have hη : 0 < η_k := almStepSize_pos hf_lip.nonneg hρ.le hε_k_pos hD_pos A
  have hηM := (almStepSize_mul_le_one hf_lip.nonneg hρ.le hε_k_pos hD_pos A).1
  rw [almSmoothLip_def] at hηM
  have hx_dom : h x_next ≠ ⊤ := hx_eq ▸
    TauCeti.apply_proxGradStep_ne_top _ hh.isProper hh.lowerSemicontinuous hh.convex_epigraph
      hη tx_k
  have hgrad_half :
      ‖TauCeti.gradMapping
          (fun x : E ↦ grad_f x + A.adjoint lam_k + ρ • A.adjoint (A x - b)) h η_k tx_k‖ ≤
        (ε_k / D) / 2 := by simpa only [div_div, mul_comm D 2] using hgrad_k
  obtain ⟨w, _, hv_mem, hv_norm⟩ :=
    exists_mem_subdifferential_linearLagrangian_of_norm_gradMapping_le
      hh hf_conv hf_lip hρ.le hη hηM lam_k hgrad_half
  rw [← hx_eq, ← hlam_eq] at hv_mem hv_norm
  obtain ⟨⟨u, hu_dom, hu_eq⟩, _⟩ :=
    exists_isMinOn_linearCompositeDualObj hh hf_lip.continuous hdom_bdd A b lam_next
  have hsub_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hv_mem
    (by simpa using hu_dom)
  have hx_real :
      (TauCeti.erealCompositeObj (fun x : E ↦ linearLagrangian f A b x lam_next) h x_next).toReal =
        linearLagrangian (TauCeti.compositeObj f h) A b x_next lam_next := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot x_next) hx_dom, EReal.toReal_coe]
    simp [TauCeti.compositeObj_def, linearLagrangian_def]; ring
  have hu_real :
      (TauCeti.erealCompositeObj (fun x : E ↦ linearLagrangian f A b x lam_next) h u).toReal =
        linearCompositeDualObj f h A b lam_next := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot u) hu_dom, EReal.toReal_coe,
      ← hu_eq]
    simp [TauCeti.compositeObj_def, linearLagrangian_def]; ring
  rw [hx_real, hu_real, innerₗ_apply_apply] at hsub_ineq
  have hLd_gap :
      linearLagrangian (TauCeti.compositeObj f h) A b x_next lam_next -
          linearCompositeDualObj f h A b lam_next ≤ ε_k := by
    set v := w + grad_f x_next + A.adjoint lam_next
    have hcs : -⟪u - x_next, v⟫ ≤ ε_k := calc
      -⟪u - x_next, v⟫ = ⟪x_next - u, v⟫ := by rw [← inner_neg_left, neg_sub]
      _ ≤ ‖x_next - u‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ D * (ε_k / D) := mul_le_mul (hD x_next u hx_dom hu_dom) hv_norm (norm_nonneg _) hD_pos.le
      _ = ε_k := mul_div_cancel₀ _ hD_pos.ne'
    linarith
  have hinex_of (hle : ε_k ≤ σ / (2 * ρ) * ‖lam_next - lam_k‖ ^ 2 + ε₀ * α ^ k) :
      IsLoraStep (fun ν : F ↦ ((-linearCompositeDualObj f h A b ν : ℝ) : EReal))
        σ ρ lam_k lam_next lam_next (almDualGamma f h A b x_next lam_k ρ) ⊤ (ε₀ * α ^ k) := by
    rw [isLoraStep_iff]
    refine ⟨mul_nonneg hε₀ (pow_nonneg hα k), ENNReal.zero_lt_top, EReal.coe_ne_top _,
      isClosedProperStrongConvex_almDualGamma f h A b x_next lam_k hρ, ?_,
      ⟨EReal.coe_ne_top _, ?_⟩, ?_⟩
    · intro ν; rw [← EReal.coe_add]
      exact almDualGamma_le_neg_dual hh hf_lip.continuous hdom_bdd hx_dom lam_k ρ ν
    · intro ν; simp only [ENNReal.inv_top, ENNReal.toReal_zero, zero_div, zero_mul, EReal.coe_zero,
        add_zero]
      exact hlam_eq ▸ alm_next_lam_isMin_dualGamma f h A b x_next lam_k hρ ν
    · rw [loraHatU_top, smul_zero, norm_zero, zero_pow two_ne_zero, zero_add,
        almDualGamma_apply, EReal.toReal_coe, EReal.toReal_coe]
      have hLHS : 2 * ρ * (-linearCompositeDualObj f h A b lam_next +
            (2 * ρ)⁻¹ * ‖lam_next - lam_k‖ ^ 2 -
            (-linearLagrangian (TauCeti.compositeObj f h) A b x_next lam_next +
              (2 * ρ)⁻¹ * ‖lam_next - lam_k‖ ^ 2)) =
            2 * ρ * (linearLagrangian (TauCeti.compositeObj f h) A b x_next lam_next -
              linearCompositeDualObj f h A b lam_next) := by ring
      have hRHS : 2 * ρ * (σ / (2 * ρ) * ‖lam_next - lam_k‖ ^ 2 + ε₀ * α ^ k) =
          σ * ‖lam_next - lam_k‖ ^ 2 + 2 * ρ * (ε₀ * α ^ k) := by field_simp [hρ.ne']
      rw [hLHS, ← hRHS]; exact mul_le_mul_of_nonneg_left (hLd_gap.trans hle) (by positivity)
  have hε_eq : ε_k = ε₀ * α ^ k / 2 + σ * ρ * ε ^ 2 / 2 := by dsimp only [ε_k, almTol]; ring
  by_cases hfeas : ε ≤ ‖A x_next - b‖
  · refine Or.inl (hinex_of ?_)
    have hlam_norm : ‖lam_next - lam_k‖ ^ 2 = ρ ^ 2 * ‖A x_next - b‖ ^ 2 := by
      rw [show lam_next - lam_k = ρ • (A x_next - b) by rw [hlam_eq]; abel,
        norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
    have hlam_ge : σ * ρ * ε ^ 2 / 2 ≤ σ / (2 * ρ) * ‖lam_next - lam_k‖ ^ 2 := by
      rw [hlam_norm]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hfeas 2) hρ.le) hσ_pos.le
      have heq1 : σ * (ρ * ‖A x_next - b‖ ^ 2) / 2 =
          σ / (2 * ρ) * (ρ ^ 2 * ‖A x_next - b‖ ^ 2) := by field_simp [hρ.ne']
      linarith
    linarith [show 0 ≤ ε₀ * α ^ k / 2 by positivity]
  · push Not at hfeas
    by_cases hgrad :
        ε / 2 ≤ ‖TauCeti.gradMapping
          (fun x : E ↦ grad_f x + A.adjoint lam_k + ρ • A.adjoint (A x - b)) h η_k tx_k‖
    · refine Or.inl (hinex_of ?_)
      have hDe_le : D * ε ≤ ε_k := by
        linarith [(le_div_iff₀ (by positivity : 0 < 2 * D)).1 (hgrad.trans hgrad_k)]
      have hrem : σ * ρ * ε ^ 2 / 2 ≤ D * ε / 4 := by
        linarith [mul_le_mul_of_nonneg_right ((le_div_iff₀ hε).1 hσρ) hε.le]
      linarith [show 0 ≤ σ / (2 * ρ) * ‖lam_next - lam_k‖ ^ 2 by positivity]
    · push Not at hgrad
      exact Or.inr (isEpsPrimalDualSol_of_isAlmStep_of_isAlmStop hh hf_conv hf_lip hρ hD_pos
        hε hε₀ hα hσ_pos hstep ⟨hgrad.le, hfeas.le⟩)

/-- A non-terminating `K`-step I-ALM prefix realizes a `K`-step LOrA prefix for `-d`. -/
theorem isLoraPrefix_of_isAlmPrefix_not_stop [FiniteDimensional ℝ F]
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {L_f ρ ε₀ α ε σ D : ℝ} {x tx : ℕ → E} {lam : ℕ → F} {K : ℕ}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hρ : 0 < ρ) (hD_pos : 0 < D)
    (hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (hε : 0 < ε) (hε₀ : 0 ≤ ε₀) (hα : 0 ≤ α) (hσ_pos : 0 < σ) (hσ_lt : σ < 1)
    (hσρ : 2 * σ * ρ ≤ D / ε)
    (hpref : IsAlmPrefix grad_f h A b L_f ρ ε₀ α ε σ D x tx lam K)
    (hnot_stop : ∀ k < K, ¬ IsEpsPrimalDualSol grad_f h A b ε (x (k + 1)) (lam (k + 1))) :
    IsLoraPrefix (fun ν : F ↦ ((-linearCompositeDualObj f h A b ν : ℝ) : EReal))
      σ ρ lam lam (fun k ↦ almDualGamma f h A b (x (k + 1)) (lam k) ρ)
      (fun _ ↦ ⊤) (fun k ↦ ε₀ * α ^ k) K := by
  rw [isLoraPrefix_iff]
  have hΦ := isClosedProperConvex_coe
    (convexOn_neg_linearCompositeDualObj hh hf_lip.continuous hdom_bdd A b)
    (continuous_neg_linearCompositeDualObj hh hf_lip.continuous hdom_bdd A b)
  refine ⟨hΦ, hσ_pos.le, hσ_lt, hρ, EReal.coe_ne_top _, rfl, fun k hk ↦ ?_⟩
  exact (alm_step_lora_or_stop hh hf_conv hf_lip hρ hD_pos hD hdom_bdd hε hε₀ hα hσ_pos hσρ
    (hpref.2.2 k hk)).resolve_right (hnot_stop k hk)

end AlmLoraReduction

/-! ### 5. Non-vacuity witness -/

section AlmNonVacuity

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` verifying all I-ALM assumptions,
inner ACG termination, `IsAlmStep`, and the LOrA-or-stop dichotomy jointly. -/
theorem exists_nontrivial_alm_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    ∃ (f : E → ℝ) (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] E) (b : E)
      (L_f ρ ε₀ α ε σ D : ℝ) (x₀ lam₀ : E) (j : ℕ),
      IsClosedProperConvex h ∧ ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L_f f grad_f ∧
      Bornology.IsBounded {x : E | h x ≠ ⊤} ∧ HasLinearCompositeSlater h A b ∧
      (∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D) ∧
      0 < ρ ∧ 0 < D ∧ 0 < ε ∧ 0 ≤ ε₀ ∧ 0 ≤ α ∧ 0 < σ ∧ σ < 1 ∧ 2 * σ * ρ ≤ D / ε ∧
      0 < almSmoothLip L_f ρ A ∧ h x₀ ≠ ⊤ ∧ x₀ ≠ 0 ∧ 1 ≤ j ∧
      let ε_0 := almTol ε₀ α ε σ ρ 0; let η_0 := almStepSize L_f ρ A ε_0 D
      let tx₀ := acgTildeX (almSubSmooth f A b x₀ lam₀ ρ ε_0 D)
        (almSubGrad grad_f A b x₀ lam₀ ρ ε_0 D) h (almSmoothLip L_f ρ A) (almSubMu ε_0 D) x₀
        (j - 1)
      let x₁ := TauCeti.proxGradStep
        (fun x : E ↦ grad_f x + A.adjoint lam₀ + ρ • A.adjoint (A x - b)) h η_0 tx₀
      let lam₁ := lam₀ + ρ • (A x₁ - b)
      IsAlmStep grad_f h A b L_f ρ ε₀ α ε σ D 0 tx₀ x₁ lam₀ lam₁ ∧
        (IsLoraStep (fun ν : E ↦ ((-linearCompositeDualObj f h A b ν : ℝ) : EReal))
            σ ρ lam₀ lam₁ lam₁ (almDualGamma f h A b x₁ lam₀ ρ) ⊤ (ε₀ * α ^ 0) ∨
          IsEpsPrimalDualSol grad_f h A b ε x₁ lam₁) := by
  dsimp only; let E := EuclideanSpace ℝ (Fin 2)
  let h : E → EReal := fun x ↦ if ‖x‖ ≤ 1 then 0 else ⊤
  let f : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2; let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  obtain ⟨hh, hbdd, hsl, _, _⟩ := hasLinearCompositeSlater_zero_id (E := E)
  have hf_lip : TauCeti.HasLipschitzGrad 1 f id := TauCeti.hasLipschitzGrad_half_norm_sq
  have hf_conv : ConvexOn ℝ univ f := by
    have h0 : (fun x : E ↦ f x - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by ext x; dsimp only [f]; ring
    exact strongConvexOn_zero.1 ((strongConvexOn_iff_convex.2
      (h0 ▸ convexOn_const (0 : ℝ) convex_univ)).mono zero_le_one)
  have hdom_iff (x : E) : h x ≠ ⊤ ↔ ‖x‖ ≤ 1 := by dsimp only [h]; split_ifs with hx <;> simp [hx]
  have hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ (2 : ℝ) := fun x y hx hy ↦
    (norm_sub_le x y).trans (by linarith [(hdom_iff x).1 hx, (hdom_iff y).1 hy])
  let x₀ : E := WithLp.toLp 2 ![1, 0]
  have hx₀_norm : ‖x₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [x₀]
  have hx₀_dom : h x₀ ≠ ⊤ := (hdom_iff x₀).2 hx₀_norm.le
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx₀_norm
  have hM_pos : 0 < almSmoothLip 1 1 A := by rw [almSmoothLip_def]; positivity
  set j := almInnerBound 1 1 2 A (almTol (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 0)
  have hstep := isAlmStep_of_acg_ge_almInnerBound (b := (0 : E)) (x_k := x₀) (lam_k := (0 : E))
    (k := 0) (j := j) hh hf_conv hf_lip one_pos hM_pos (by norm_num) hD (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hx₀_dom le_rfl
  exact ⟨f, id, h, A, 0, 1, 1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 2, x₀, 0, j, hh, hf_conv, hf_lip,
    hbdd, hsl, hD, one_pos, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hM_pos, hx₀_dom, hx₀_ne, Nat.le_add_right 1 _, hstep,
    alm_step_lora_or_stop hh hf_conv hf_lip one_pos (by norm_num) hD hbdd (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hstep⟩

end AlmNonVacuity

end Papers.arxiv_2602_17878

end
