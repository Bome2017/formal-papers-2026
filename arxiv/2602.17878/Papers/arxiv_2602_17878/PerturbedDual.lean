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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2602_17878.Defs
public import Papers.arxiv_2602_17878.FloraFramework

import Mathlib.Topology.Order.IntermediateValue

/-!
# Symmetrically Perturbed Primal-Dual Objectives, Solution Transfer, and Parameter Existence

Primal-dual quadratic perturbations for linearly constrained convex smooth composite optimization
(LC-CSCO), subgradient solution transfer from perturbed to unperturbed Lagrangians, double
perturbation multiplier distance bounds, continuity of the perturbed dual maximizer, and
intermediate-value parameter existence for the Inexact Fast Augmented Lagrangian Method (I-FALM),
proved under standard Lean axioms.

## Main declarations

- **Perturbed smooth objective, Lagrangians, and dual objective (`Papers.arxiv_2602_17878`)**:
  `perturbedSmoothObj`, `perturbedSmoothGrad`, `strongConvexOn_perturbedSmoothObj`,
  `hasLipschitzGrad_perturbedSmoothObj`, `symPerturbedLagrangian`, `symPerturbedAugLagrangian`,
  `perturbedAugSmoothObj`, `strongConvexOn_perturbedAugSmoothObj`,
  `hasLipschitzGrad_perturbedAugSmoothObj`, `perturbedDualObj`, `exists_isMinOn_perturbedDualObj`,
  `perturbedDualObj_eq_sInf`.
- **Dual bounds, strong convexity of `-\tilde{d}`, and unique perturbed dual maximizer**:
  `linearCompositeDualObj_sub_quad_le_perturbedDualObj`,
  `perturbedDualObj_le_linearCompositeDualObj_add`,
  `isClosedProperStrongConvex_neg_perturbedDualObj`, `existsUnique_perturbedDualMax`,
  `perturbedDualOpt`, `perturbedDualOpt_spec`, `perturbedDualOpt_unique`,
  `half_gamma_d_norm_sub_sq_le_perturbedDualObj_sub`.
- **Perturbed subgradient transfer and double perturbation distance**:
  `exists_mem_subdifferential_linearLagrangian_of_perturbed`, `isEpsPrimalDualSol_of_perturbed`,
  `perturbedDualOpt_dist_sq_sub_le`, `perturbedDualOpt_dist_le`,
  `perturbedDualOpt_dist_le_of_div`, `max_one_perturbedDualOpt_dist_le`.
- **Continuity of `perturbedDualOpt` and I-FALM parameter existence**:
  `antitoneOn_norm_perturbedDualOpt_sub`, `norm_perturbedDualOpt_sub_perturbedDualOpt_le`,
  `continuousOn_perturbedDualOpt_gamma_d`, `exists_ifalm_params_of_lam0`, `exists_ifalm_params`.

## Source correspondence

Read against `arXiv:2602.17878v1` (`cleaned_arxiv_2.19.26.tex`):

- Subsection 3.2:
  `perturbedSmoothObj`, `perturbedSmoothGrad`, `symPerturbedLagrangian`,
  `symPerturbedAugLagrangian`, `perturbedAugSmoothObj`, `perturbedDualObj`,
  `linearCompositeDualObj_sub_quad_le_perturbedDualObj`, `perturbedDualOpt`,
  `exists_mem_subdifferential_linearLagrangian_of_perturbed`, `exists_ifalm_params`.
- Subsection 5.3 & Appendix E.2:
  `perturbedDualObj_le_linearCompositeDualObj_add`,
  `half_gamma_d_norm_sub_sq_le_perturbedDualObj_sub`, `perturbedDualOpt_dist_sq_sub_le`,
  `perturbedDualOpt_dist_le`, `max_one_perturbedDualOpt_dist_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology Optimization Optimization.ProxMoreau
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_17878

/-! ### 1. Perturbed smooth objective, Lagrangians, and dual objective -/

section SmoothPerturbBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- Quadratically perturbed smooth objective `f(x) + (γ_p / 2) * ‖x - x0‖ ^ 2`. -/
def perturbedSmoothObj (f : E → ℝ) (x0 : E) (γ_p : ℝ) (x : E) : ℝ :=
  f x + γ_p / 2 * ‖x - x0‖ ^ 2

/-- Unapplied definitional formula for `perturbedSmoothObj`. -/
theorem perturbedSmoothObj_def (f : E → ℝ) (x0 : E) (γ_p : ℝ) :
    perturbedSmoothObj f x0 γ_p = fun x ↦ f x + γ_p / 2 * ‖x - x0‖ ^ 2 := by rfl

@[simp, grind =]
theorem perturbedSmoothObj_apply (f : E → ℝ) (x0 : E) (γ_p : ℝ) (x : E) :
    perturbedSmoothObj f x0 γ_p x = f x + γ_p / 2 * ‖x - x0‖ ^ 2 := by rfl

/-- Continuity of `perturbedSmoothObj f x0 γ_p` whenever `f` is continuous. -/
theorem continuous_perturbedSmoothObj {f : E → ℝ} (hf_cont : Continuous f) (x0 : E) (γ_p : ℝ) :
    Continuous (perturbedSmoothObj f x0 γ_p) := by
  rw [perturbedSmoothObj_def]; fun_prop

end SmoothPerturbBasic

section SmoothGradBasic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Gradient `grad_f x + γ_p • (x - x0)` of `perturbedSmoothObj f x0 γ_p`. -/
def perturbedSmoothGrad (grad_f : E → E) (x0 : E) (γ_p : ℝ) (x : E) : E :=
  grad_f x + γ_p • (x - x0)

/-- Unapplied definitional formula for `perturbedSmoothGrad`. -/
theorem perturbedSmoothGrad_def (grad_f : E → E) (x0 : E) (γ_p : ℝ) :
    perturbedSmoothGrad grad_f x0 γ_p = fun x ↦ grad_f x + γ_p • (x - x0) := by rfl

@[simp, grind =]
theorem perturbedSmoothGrad_apply (grad_f : E → E) (x0 : E) (γ_p : ℝ) (x : E) :
    perturbedSmoothGrad grad_f x0 γ_p x = grad_f x + γ_p • (x - x0) := by rfl

end SmoothGradBasic

section PerturbedDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `γ_p`-strong convexity of `perturbedSmoothObj f x0 γ_p` on `Set.univ` when `f` is convex on
`Set.univ` and `0 ≤ γ_p`. -/
theorem strongConvexOn_perturbedSmoothObj {f : E → ℝ} {x0 : E} {γ_p : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hγ_p : 0 ≤ γ_p) :
    StrongConvexOn univ γ_p (perturbedSmoothObj f x0 γ_p) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : E ↦ perturbedSmoothObj f x0 γ_p x - γ_p / 2 * ‖x‖ ^ 2) =
      fun x ↦ (f x + (-γ_p * ⟪x, x0⟫)) + γ_p / 2 * ‖x0‖ ^ 2 := by
    ext x; rw [perturbedSmoothObj_apply, norm_sub_sq_real]; ring
  have hlin : ConvexOn ℝ univ (fun x : E ↦ -γ_p * ⟪x, x0⟫) :=
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]; linarith⟩
  have hpos : 0 ≤ γ_p / 2 * ‖x0‖ ^ 2 := by positivity
  exact heq ▸ (hf_conv.add hlin).add_const (γ_p / 2 * ‖x0‖ ^ 2)

/-- Convexity of `perturbedSmoothObj f x0 γ_p` on `Set.univ` when `f` is convex on `Set.univ` and
`0 ≤ γ_p`. -/
theorem convexOn_perturbedSmoothObj {f : E → ℝ} {x0 : E} {γ_p : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hγ_p : 0 ≤ γ_p) :
    ConvexOn ℝ univ (perturbedSmoothObj f x0 γ_p) :=
  strongConvexOn_zero.1 ((strongConvexOn_perturbedSmoothObj hf_conv hγ_p).mono hγ_p)

private lemma hasFDerivAt_quad_sub (γ_p : ℝ) (x0 x : E) :
    HasFDerivAt (fun z : E ↦ γ_p / 2 * ‖z - x0‖ ^ 2) (innerSL ℝ (γ_p • (x - x0))) x := by
  have hsq := ((hasStrictFDerivAt_norm_sq (x - x0)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const x0)).const_mul (γ_p / 2)
  refine hsq.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, real_inner_smul_left]
  ring

/-- `(L_f + γ_p)`-Lipschitz gradient regularity of `perturbedSmoothObj f x0 γ_p` when `f` has
`L_f`-Lipschitz gradient `grad_f` and `0 ≤ γ_p`. -/
theorem hasLipschitzGrad_perturbedSmoothObj {L_f γ_p : ℝ} {f : E → ℝ} {grad_f : E → E} {x0 : E}
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hγ_p : 0 ≤ γ_p) :
    TauCeti.HasLipschitzGrad (L_f + γ_p)
      (perturbedSmoothObj f x0 γ_p) (perturbedSmoothGrad grad_f x0 γ_p) := by
  refine ⟨add_nonneg hf_lip.nonneg hγ_p, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum := (hf_lip.hasFDerivAt x).add (hasFDerivAt_quad_sub γ_p x0 x)
    rwa [perturbedSmoothObj_def, perturbedSmoothGrad_apply, map_add]
  · rw [perturbedSmoothGrad_apply, perturbedSmoothGrad_apply,
      show (grad_f x + γ_p • (x - x0)) - (grad_f y + γ_p • (y - x0)) =
        (grad_f x - grad_f y) + γ_p • (x - y) by module]
    calc ‖(grad_f x - grad_f y) + γ_p • (x - y)‖
        ≤ ‖grad_f x - grad_f y‖ + ‖γ_p • (x - y)‖ := norm_add_le _ _
      _ ≤ L_f * ‖x - y‖ + γ_p * ‖x - y‖ := by
          rw [norm_smul, Real.norm_of_nonneg hγ_p]
          exact add_le_add (hf_lip.lipschitz x y) le_rfl
      _ = (L_f + γ_p) * ‖x - y‖ := by ring

/-- Smooth component `L^{γ_p}(x, lam) - (γ_d / 2) * ‖lam - lam0‖ ^ 2` of the symmetrically
perturbed Lagrangian `\tilde{\mathcal{L}}(x, \lambda)`. -/
def symPerturbedLagrangian (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F)
    (γ_p γ_d : ℝ) (x : E) (lam : F) : ℝ :=
  linearLagrangian (perturbedSmoothObj f x0 γ_p) A b x lam - γ_d / 2 * ‖lam - lam0‖ ^ 2

/-- Unapplied definitional formula for `symPerturbedLagrangian`. -/
theorem symPerturbedLagrangian_def (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F)
    (γ_p γ_d : ℝ) :
    symPerturbedLagrangian f A b x0 lam0 γ_p γ_d = fun x lam ↦
      linearLagrangian (perturbedSmoothObj f x0 γ_p) A b x lam -
        γ_d / 2 * ‖lam - lam0‖ ^ 2 := by rfl

@[simp, grind =]
theorem symPerturbedLagrangian_apply (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F)
    (γ_p γ_d : ℝ) (x : E) (lam : F) :
    symPerturbedLagrangian f A b x0 lam0 γ_p γ_d x lam =
      linearLagrangian (perturbedSmoothObj f x0 γ_p) A b x lam -
        γ_d / 2 * ‖lam - lam0‖ ^ 2 := by rfl

/-- Smooth component `L_ρ^{γ_p}(x, lam) - (γ_d / 2) * ‖lam - lam0‖ ^ 2` of the symmetrically
perturbed augmented Lagrangian `\tilde{\mathcal{L}}_ρ(x, \lambda)`. -/
def symPerturbedAugLagrangian (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F)
    (ρ γ_p γ_d : ℝ) (x : E) (lam : F) : ℝ :=
  linearAugLagrangian (perturbedSmoothObj f x0 γ_p) A b ρ x lam - γ_d / 2 * ‖lam - lam0‖ ^ 2

/-- Unapplied definitional formula for `symPerturbedAugLagrangian`. -/
theorem symPerturbedAugLagrangian_def (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F)
    (ρ γ_p γ_d : ℝ) :
    symPerturbedAugLagrangian f A b x0 lam0 ρ γ_p γ_d = fun x lam ↦
      linearAugLagrangian (perturbedSmoothObj f x0 γ_p) A b ρ x lam -
        γ_d / 2 * ‖lam - lam0‖ ^ 2 := by rfl

@[simp, grind =]
theorem symPerturbedAugLagrangian_apply (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F)
    (ρ γ_p γ_d : ℝ) (x : E) (lam : F) :
    symPerturbedAugLagrangian f A b x0 lam0 ρ γ_p γ_d x lam =
      linearAugLagrangian (perturbedSmoothObj f x0 γ_p) A b ρ x lam -
        γ_d / 2 * ‖lam - lam0‖ ^ 2 := by rfl

/-- Smooth primal part `\Psi_\lambda^{\gamma_p}(x) = L_ρ^{\gamma_p}(x, \lambda)` of the perturbed
augmented Lagrangian. -/
def perturbedAugSmoothObj (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x0 : E) (ρ γ_p : ℝ)
    (lam : F) (x : E) : ℝ :=
  linearAugLagrangian (perturbedSmoothObj f x0 γ_p) A b ρ x lam

/-- Unapplied definitional formula for `perturbedAugSmoothObj`. -/
theorem perturbedAugSmoothObj_def (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x0 : E) (ρ γ_p : ℝ)
    (lam : F) :
    perturbedAugSmoothObj f A b x0 ρ γ_p lam =
      fun x ↦ linearAugLagrangian (perturbedSmoothObj f x0 γ_p) A b ρ x lam := by rfl

@[simp, grind =]
theorem perturbedAugSmoothObj_apply (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x0 : E) (ρ γ_p : ℝ)
    (lam : F) (x : E) :
    perturbedAugSmoothObj f A b x0 ρ γ_p lam x =
      linearAugLagrangian (perturbedSmoothObj f x0 γ_p) A b ρ x lam := by rfl

/-- Relation `symPerturbedAugLagrangian ... x lam = perturbedAugSmoothObj ... lam x - ...`. -/
theorem symPerturbedAugLagrangian_eq_perturbedAugSmoothObj_sub
    (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F) (ρ γ_p γ_d : ℝ) (x : E) (lam : F) :
    symPerturbedAugLagrangian f A b x0 lam0 ρ γ_p γ_d x lam =
      perturbedAugSmoothObj f A b x0 ρ γ_p lam x - γ_d / 2 * ‖lam - lam0‖ ^ 2 := by rfl

/-- `γ_p`-strong convexity of `perturbedAugSmoothObj f A b x0 ρ γ_p lam` on `Set.univ` when `f` is
convex on `Set.univ`, `0 ≤ ρ`, and `0 ≤ γ_p`. -/
theorem strongConvexOn_perturbedAugSmoothObj {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {x0 : E}
    {ρ γ_p : ℝ} (hf_conv : ConvexOn ℝ univ f) (hρ : 0 ≤ ρ) (hγ_p : 0 ≤ γ_p) (lam : F) :
    StrongConvexOn univ γ_p (perturbedAugSmoothObj f A b x0 ρ γ_p lam) := by
  have hlag_conv := convexOn_linearAugLagrangian_univ (A := A) (b := b) hf_conv hρ lam
  have heq : perturbedAugSmoothObj f A b x0 ρ γ_p lam =
      perturbedSmoothObj (fun x : E ↦ linearAugLagrangian f A b ρ x lam) x0 γ_p := by
    ext x; simp only [perturbedAugSmoothObj_apply, perturbedSmoothObj_apply,
      linearAugLagrangian_def]; ring
  exact heq ▸ strongConvexOn_perturbedSmoothObj hlag_conv hγ_p

/-- Perturbed dual objective `\tilde{d}(lam) = d^{γ_p}(lam) - (γ_d / 2) * ‖lam - lam0‖ ^ 2`. -/
def perturbedDualObj (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F)
    (γ_p γ_d : ℝ) (lam : F) : ℝ :=
  linearCompositeDualObj (perturbedSmoothObj f x0 γ_p) h A b lam - γ_d / 2 * ‖lam - lam0‖ ^ 2

/-- Unapplied definitional formula for `perturbedDualObj`. -/
theorem perturbedDualObj_def (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    (x0 : E) (lam0 : F) (γ_p γ_d : ℝ) :
    perturbedDualObj f h A b x0 lam0 γ_p γ_d = fun lam ↦
      linearCompositeDualObj (perturbedSmoothObj f x0 γ_p) h A b lam -
        γ_d / 2 * ‖lam - lam0‖ ^ 2 := by rfl

@[simp, grind =]
theorem perturbedDualObj_apply (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    (x0 : E) (lam0 : F) (γ_p γ_d : ℝ) (lam : F) :
    perturbedDualObj f h A b x0 lam0 γ_p γ_d lam =
      linearCompositeDualObj (perturbedSmoothObj f x0 γ_p) h A b lam -
        γ_d / 2 * ‖lam - lam0‖ ^ 2 := by rfl

/-- Unique global maximizer `tildeLamStar` of `perturbedDualObj f h A b x0 lam0 γ_p γ_d` when one
exists (and `lam0` otherwise). -/
def perturbedDualOpt (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    (x0 : E) (lam0 : F) (γ_p γ_d : ℝ) : F := by
  classical
  exact if hmax : ∃ tildeLamStar : F, ∀ lam : F,
      perturbedDualObj f h A b x0 lam0 γ_p γ_d lam ≤
        perturbedDualObj f h A b x0 lam0 γ_p γ_d tildeLamStar
    then hmax.choose
    else lam0

/-- Definitional formula for `perturbedDualOpt`. -/
theorem perturbedDualOpt_def (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    (x0 : E) (lam0 : F) (γ_p γ_d : ℝ) :
    perturbedDualOpt f h A b x0 lam0 γ_p γ_d =
      @dite F (∃ tildeLamStar : F, ∀ lam : F,
          perturbedDualObj f h A b x0 lam0 γ_p γ_d lam ≤
            perturbedDualObj f h A b x0 lam0 γ_p γ_d tildeLamStar)
        (Classical.propDecidable _) (fun hmax ↦ hmax.choose) (fun _ ↦ lam0) := by rfl

end PerturbedDefs

section HilbertPerturbedSmooth

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- `(L_f + ρ * ‖A‖ ^ 2 + γ_p)`-Lipschitz gradient regularity of
`perturbedAugSmoothObj f A b x0 ρ γ_p lam` on real Hilbert spaces when `f` has `L_f`-Lipschitz
gradient `grad_f`, `0 ≤ ρ`, and `0 ≤ γ_p`. -/
theorem hasLipschitzGrad_perturbedAugSmoothObj {L_f ρ γ_p : ℝ} {f : E → ℝ} {grad_f : E → E}
    {A : E →L[ℝ] F} {b : F} {x0 : E}
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hρ : 0 ≤ ρ) (hγ_p : 0 ≤ γ_p) (lam : F) :
    TauCeti.HasLipschitzGrad (L_f + ρ * ‖A‖ ^ 2 + γ_p)
      (perturbedAugSmoothObj f A b x0 ρ γ_p lam)
      (fun x : E ↦ grad_f x + γ_p • (x - x0) + A.adjoint lam + ρ • A.adjoint (A x - b)) := by
  have hbase := hasLipschitzGrad_linearAugLagrangian (A := A) (b := b)
    (hasLipschitzGrad_perturbedSmoothObj (x0 := x0) hf_lip hγ_p) hρ lam
  simpa only [perturbedAugSmoothObj_def, perturbedSmoothGrad_apply,
    show L_f + γ_p + ρ * ‖A‖ ^ 2 = L_f + ρ * ‖A‖ ^ 2 + γ_p by ring] using hbase

end HilbertPerturbedSmooth

/-! ### 2. Perturbed vs. unperturbed dual bounds, strong convexity of `-\tilde{d}`, and unique
perturbed dual maximizer -/

section PerturbedDualBounds

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Pointwise attainment of `perturbedDualObj` by a primal minimizer `u ∈ dom h` when `dom h` is
bounded. -/
theorem exists_isMinOn_perturbedDualObj {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F) (γ_p γ_d : ℝ) (lam : F) :
    ∃ u : E, h u ≠ ⊤ ∧
      linearLagrangian (TauCeti.compositeObj (perturbedSmoothObj f x0 γ_p) h) A b u lam -
        γ_d / 2 * ‖lam - lam0‖ ^ 2 =
        perturbedDualObj f h A b x0 lam0 γ_p γ_d lam := by
  obtain ⟨⟨u, hu_dom, hu_eq⟩, _⟩ := exists_isMinOn_linearCompositeDualObj hh
    (continuous_perturbedSmoothObj hf_cont x0 γ_p) hdom_bdd A b lam
  exact ⟨u, hu_dom, by rw [perturbedDualObj_apply, hu_eq]⟩

/-- For every `x ∈ dom h`, `perturbedDualObj` bounds the composite symmetrically perturbed
Lagrangian from below when `dom h` is bounded. -/
theorem perturbedDualObj_le_linearLagrangian_sub {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F) (γ_p γ_d : ℝ) (lam : F)
    {x : E} (hx_dom : h x ≠ ⊤) :
    perturbedDualObj f h A b x0 lam0 γ_p γ_d lam ≤
      linearLagrangian (TauCeti.compositeObj (perturbedSmoothObj f x0 γ_p) h) A b x lam -
        γ_d / 2 * ‖lam - lam0‖ ^ 2 := by
  rw [perturbedDualObj_apply]
  exact sub_le_sub_right (linearCompositeDualObj_le_linearLagrangian hh
    (continuous_perturbedSmoothObj hf_cont x0 γ_p) hdom_bdd A b lam hx_dom) _

/-- Variational representation `\tilde{d}(lam) = inf_{u ∈ dom h} \tilde{\mathcal{L}}(u, lam)` over
bounded `dom h`, confirming that shifting by `- (γ_d / 2) * ‖lam - lam0‖ ^ 2` commutes with the
primal infimum. -/
theorem perturbedDualObj_eq_sInf {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F) (γ_p γ_d : ℝ) (lam : F) :
    perturbedDualObj f h A b x0 lam0 γ_p γ_d lam =
      sInf {r : ℝ | ∃ u : E, h u ≠ ⊤ ∧
        TauCeti.compositeObj (fun z ↦ symPerturbedLagrangian f A b x0 lam0 γ_p γ_d z lam) h u =
          r} := by
  obtain ⟨u, hu_dom, hu_eq⟩ :=
    exists_isMinOn_perturbedDualObj hh hf_cont hdom_bdd A b x0 lam0 γ_p γ_d lam
  have hcomp_eq (z : E) :
      TauCeti.compositeObj (fun w ↦ symPerturbedLagrangian f A b x0 lam0 γ_p γ_d w lam) h z =
        linearLagrangian (TauCeti.compositeObj (perturbedSmoothObj f x0 γ_p) h) A b z lam -
          γ_d / 2 * ‖lam - lam0‖ ^ 2 := by
    simp only [TauCeti.compositeObj_def, symPerturbedLagrangian_apply, linearLagrangian_def]; ring
  have hle_all {r : ℝ} : (∃ z : E, h z ≠ ⊤ ∧
      TauCeti.compositeObj (fun w ↦ symPerturbedLagrangian f A b x0 lam0 γ_p γ_d w lam) h z =
        r) → perturbedDualObj f h A b x0 lam0 γ_p γ_d lam ≤ r := by
    rintro ⟨z, hz_dom, rfl⟩
    exact (hcomp_eq z).symm ▸ perturbedDualObj_le_linearLagrangian_sub hh hf_cont hdom_bdd A b
      x0 lam0 γ_p γ_d lam hz_dom
  exact le_antisymm (le_csInf ⟨_, ⟨u, hu_dom, rfl⟩⟩ fun _ ↦ hle_all)
    (csInf_le ⟨_, fun _ ↦ hle_all⟩ ⟨u, hu_dom, (hcomp_eq u).trans hu_eq⟩)

/-- Lower bound `d(lam) - (γ_d / 2) * ‖lam - lam0‖ ^ 2 ≤ \tilde{d}(lam)` relating the unperturbed
and perturbed dual objectives when `0 ≤ γ_p`. -/
theorem linearCompositeDualObj_sub_quad_le_perturbedDualObj {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F) {γ_p : ℝ} (hγ_p : 0 ≤ γ_p) (γ_d : ℝ) (lam : F) :
    linearCompositeDualObj f h A b lam - γ_d / 2 * ‖lam - lam0‖ ^ 2 ≤
      perturbedDualObj f h A b x0 lam0 γ_p γ_d lam := by
  obtain ⟨⟨u, hu_dom, hu_eq⟩, _⟩ := exists_isMinOn_linearCompositeDualObj hh
    (continuous_perturbedSmoothObj hf_cont x0 γ_p) hdom_bdd A b lam
  have hd_le := linearCompositeDualObj_le_linearLagrangian hh hf_cont hdom_bdd A b lam hu_dom
  have hlag_split :
      linearLagrangian (TauCeti.compositeObj (perturbedSmoothObj f x0 γ_p) h) A b u lam =
        linearLagrangian (TauCeti.compositeObj f h) A b u lam + γ_p / 2 * ‖u - x0‖ ^ 2 := by
    simp only [linearLagrangian_def, TauCeti.compositeObj_def, perturbedSmoothObj_apply]; ring
  have hquad_nn : 0 ≤ γ_p / 2 * ‖u - x0‖ ^ 2 := by positivity
  rw [perturbedDualObj_apply, ← hu_eq, hlag_split]; linarith

/-- Upper bound `\tilde{d}(lam) ≤ d(lam) + (γ_p / 2) * D ^ 2 - (γ_d / 2) * ‖lam - lam0‖ ^ 2` when
`x0 ∈ dom h`, `dom h` has diameter bound `D`, and `0 ≤ γ_p`. -/
theorem perturbedDualObj_le_linearCompositeDualObj_add {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (A : E →L[ℝ] F) (b : F) {x0 : E} (lam0 : F) {γ_p D : ℝ} (hγ_p : 0 ≤ γ_p) (γ_d : ℝ)
    (hx0 : h x0 ≠ ⊤) (hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D) (lam : F) :
    perturbedDualObj f h A b x0 lam0 γ_p γ_d lam ≤
      linearCompositeDualObj f h A b lam + γ_p / 2 * D ^ 2 - γ_d / 2 * ‖lam - lam0‖ ^ 2 := by
  obtain ⟨⟨u, hu_dom, hu_eq⟩, _⟩ :=
    exists_isMinOn_linearCompositeDualObj hh hf_cont hdom_bdd A b lam
  have hpert_le := linearCompositeDualObj_le_linearLagrangian hh
    (continuous_perturbedSmoothObj hf_cont x0 γ_p) hdom_bdd A b lam hu_dom
  have hlag_split :
      linearLagrangian (TauCeti.compositeObj (perturbedSmoothObj f x0 γ_p) h) A b u lam =
        linearLagrangian (TauCeti.compositeObj f h) A b u lam + γ_p / 2 * ‖u - x0‖ ^ 2 := by
    simp only [linearLagrangian_def, TauCeti.compositeObj_def, perturbedSmoothObj_apply]; ring
  have hquad_le : γ_p / 2 * ‖u - x0‖ ^ 2 ≤ γ_p / 2 * D ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hD u x0 hu_dom hx0) 2)
      (by positivity)
  rw [perturbedDualObj_apply]; linarith

end PerturbedDualBounds

section PerturbedDualStrongConvex

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Closed, proper, `γ_d`-strong convexity of `lam ↦ (-perturbedDualObj ... lam : EReal)` when
`0 ≤ γ_d`. -/
theorem isClosedProperStrongConvex_neg_perturbedDualObj {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F) (γ_p : ℝ) {γ_d : ℝ} (hγ_d : 0 ≤ γ_d) :
    IsClosedProperStrongConvex γ_d
      (fun lam : F ↦ ((-perturbedDualObj f h A b x0 lam0 γ_p γ_d lam : ℝ) : EReal)) := by
  have hf_pert_cont := continuous_perturbedSmoothObj hf_cont x0 γ_p
  have hg_cpc := isClosedProperConvex_coe
    (convexOn_neg_linearCompositeDualObj hh hf_pert_cont hdom_bdd A b)
    (continuous_neg_linearCompositeDualObj hh hf_pert_cont hdom_bdd A b)
  have hsc := hg_cpc.isClosedProperStrongConvex_zero.add_quad hγ_d lam0
  have heq : (fun lam : F ↦
      ((-linearCompositeDualObj (perturbedSmoothObj f x0 γ_p) h A b lam : ℝ) : EReal) +
        ((γ_d / 2 * ‖lam - lam0‖ ^ 2 : ℝ) : EReal)) =
      fun lam : F ↦ ((-perturbedDualObj f h A b x0 lam0 γ_p γ_d lam : ℝ) : EReal) := by
    ext lam; rw [← EReal.coe_add, EReal.coe_eq_coe_iff, perturbedDualObj_apply]; ring
  simpa only [zero_add, heq] using hsc

/-- Existence and uniqueness of the global maximizer `tildeLamStar` of `perturbedDualObj` when
`0 < γ_d`. -/
theorem existsUnique_perturbedDualMax {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F) (γ_p : ℝ) {γ_d : ℝ} (hγ_d : 0 < γ_d) :
    ∃! tildeLamStar : F, ∀ lam : F,
      perturbedDualObj f h A b x0 lam0 γ_p γ_d lam ≤
        perturbedDualObj f h A b x0 lam0 γ_p γ_d tildeLamStar := by
  let Φ : F → EReal :=
    fun lam ↦ ((-perturbedDualObj f h A b x0 lam0 γ_p γ_d lam : ℝ) : EReal)
  have hiff (tl : F) : (Φ tl ≠ ⊤ ∧ ∀ lam : F, Φ tl ≤ Φ lam) ↔
      ∀ lam : F, perturbedDualObj f h A b x0 lam0 γ_p γ_d lam ≤
        perturbedDualObj f h A b x0 lam0 γ_p γ_d tl := by
    simp only [Φ, ne_eq, EReal.coe_ne_top, not_false_eq_true, true_and, EReal.coe_le_coe_iff,
      neg_le_neg_iff]
  obtain ⟨tl, htl, huniq⟩ :=
    (isClosedProperStrongConvex_neg_perturbedDualObj hh hf_cont hdom_bdd A b x0 lam0 γ_p
      hγ_d.le).existsUnique_isMin hγ_d
  exact ⟨tl, (hiff tl).1 htl, fun y hy ↦ huniq y ((hiff y).2 hy)⟩

/-- Global maximization property of `perturbedDualOpt` when `0 < γ_d`. -/
theorem perturbedDualOpt_spec {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F) (γ_p : ℝ) {γ_d : ℝ} (hγ_d : 0 < γ_d)
    (lam : F) :
    perturbedDualObj f h A b x0 lam0 γ_p γ_d lam ≤
      perturbedDualObj f h A b x0 lam0 γ_p γ_d
        (perturbedDualOpt f h A b x0 lam0 γ_p γ_d) := by
  classical
  have hex : ∃ tildeLamStar : F, ∀ z : F,
      perturbedDualObj f h A b x0 lam0 γ_p γ_d z ≤
        perturbedDualObj f h A b x0 lam0 γ_p γ_d tildeLamStar :=
    (existsUnique_perturbedDualMax hh hf_cont hdom_bdd A b x0 lam0 γ_p hγ_d).exists
  have hval : perturbedDualOpt f h A b x0 lam0 γ_p γ_d = hex.choose := by
    rw [perturbedDualOpt_def]
    exact dite_eq_left hex
  rw [hval]
  exact hex.choose_spec lam

/-- Uniqueness characterization of `perturbedDualOpt` when `0 < γ_d`. -/
theorem perturbedDualOpt_unique {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    {A : E →L[ℝ] F} {b : F} {x0 : E} {lam0 : F} {γ_p γ_d : ℝ} (hγ_d : 0 < γ_d)
    {tildeLamStar : F}
    (hmax : ∀ lam : F, perturbedDualObj f h A b x0 lam0 γ_p γ_d lam ≤
      perturbedDualObj f h A b x0 lam0 γ_p γ_d tildeLamStar) :
    tildeLamStar = perturbedDualOpt f h A b x0 lam0 γ_p γ_d :=
  (existsUnique_perturbedDualMax hh hf_cont hdom_bdd A b x0 lam0 γ_p hγ_d).unique hmax
    (perturbedDualOpt_spec hh hf_cont hdom_bdd A b x0 lam0 γ_p hγ_d)

/-- Strong-concavity quadratic growth bound around `perturbedDualOpt`:
`(γ_d / 2) * ‖lam - tildeLamStar‖ ^ 2 ≤ \tilde{d}(tildeLamStar) - \tilde{d}(lam)`. -/
theorem half_gamma_d_norm_sub_sq_le_perturbedDualObj_sub {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F) (γ_p : ℝ) {γ_d : ℝ} (hγ_d : 0 < γ_d)
    (lam : F) :
    γ_d / 2 * ‖lam - perturbedDualOpt f h A b x0 lam0 γ_p γ_d‖ ^ 2 ≤
      perturbedDualObj f h A b x0 lam0 γ_p γ_d
        (perturbedDualOpt f h A b x0 lam0 γ_p γ_d) -
        perturbedDualObj f h A b x0 lam0 γ_p γ_d lam := by
  let Φ : F → EReal :=
    fun z ↦ ((-perturbedDualObj f h A b x0 lam0 γ_p γ_d z : ℝ) : EReal)
  set tl := perturbedDualOpt f h A b x0 lam0 γ_p γ_d
  have hΦ_sc := isClosedProperStrongConvex_neg_perturbedDualObj hh hf_cont hdom_bdd A b x0 lam0
    γ_p hγ_d.le
  have h0_mem : (0 : F) ∈ TauCeti.subdifferential (innerₗ F) Φ tl := by
    rw [TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ F)
      hΦ_sc.isClosedProperConvex.isProper tl]
    intro z
    show ((-perturbedDualObj f h A b x0 lam0 γ_p γ_d tl : ℝ) : EReal) ≤
      ((-perturbedDualObj f h A b x0 lam0 γ_p γ_d z : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff, neg_le_neg_iff]
    exact perturbedDualOpt_spec hh hf_cont hdom_bdd A b x0 lam0 γ_p hγ_d z
  have hineq := hΦ_sc.subgradient_ineq h0_mem (x := lam) (EReal.coe_ne_top _)
  change ((-perturbedDualObj f h A b x0 lam0 γ_p γ_d tl : ℝ) : EReal).toReal +
      ⟪(0 : F), lam - tl⟫ + γ_d / 2 * ‖lam - tl‖ ^ 2 ≤
      ((-perturbedDualObj f h A b x0 lam0 γ_p γ_d lam : ℝ) : EReal).toReal at hineq
  simp only [EReal.toReal_coe, inner_zero_left, add_zero] at hineq
  linarith

end PerturbedDualStrongConvex

/-! ### 3. Perturbation solution transfer -/

section PerturbationSolution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Perturbation solution lemma: if `γ_p = ε / (2 * D)` (`0 < ε`, `0 < D`), `x0 ∈ dom h`, `dom h`
has diameter bound `D`, and `v ∈ ∂(\tilde{\mathcal{L}}(·, lam) + h)(x)` satisfies `‖v‖ ≤ ε / 2`,
then `x ∈ dom h` and `v' = v - γ_p • (x - x0)` belongs to `∂(L(·, lam) + h)(x)`, satisfies
`v' - grad_f x - A.adjoint lam ∈ ∂h(x)`, and obeys `‖v'‖ ≤ ε`. -/
theorem exists_mem_subdifferential_linearLagrangian_of_perturbed
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {L_f D ε γ_p γ_d : ℝ} {x0 x v : E} {lam0 lam : F}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hD_pos : 0 < D) (hε : 0 < ε) (hx0 : h x0 ≠ ⊤)
    (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D)
    (hγ_p : γ_p = ε / (2 * D))
    (hv : v ∈ TauCeti.subdifferential (innerₗ E)
      (TauCeti.erealCompositeObj
        (fun z : E ↦ symPerturbedLagrangian f A b x0 lam0 γ_p γ_d z lam) h) x)
    (hv_norm : ‖v‖ ≤ ε / 2) :
    h x ≠ ⊤ ∧
      ∃ v' ∈ TauCeti.subdifferential (innerₗ E)
          (TauCeti.erealCompositeObj (fun z : E ↦ linearLagrangian f A b z lam) h) x,
        v' - grad_f x - A.adjoint lam ∈ TauCeti.subdifferential (innerₗ E) h x ∧ ‖v'‖ ≤ ε := by
  have hγ_p_nn : 0 ≤ γ_p := by rw [hγ_p]; positivity
  have hx_dom : h x ≠ ⊤ := fun htop ↦
    TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hv
      (TauCeti.erealCompositeObj_eq_top_iff.2 htop)
  have hpert_conv : ConvexOn ℝ univ
      (fun z : E ↦ symPerturbedLagrangian f A b x0 lam0 γ_p γ_d z lam) := by
    have hbase : ConvexOn ℝ univ
        (fun z : E ↦ linearLagrangian (perturbedSmoothObj f x0 γ_p) A b z lam) := by
      simpa only [linearAugLagrangian_eq_linearLagrangian_add, zero_div, zero_mul, add_zero] using
        convexOn_linearAugLagrangian_univ (A := A) (b := b)
          (convexOn_perturbedSmoothObj hf_conv hγ_p_nn) le_rfl lam
    exact ⟨convex_univ, fun y _ z _ a c ha hc hac ↦ by
      have hb := hbase.2 (mem_univ y) (mem_univ z) ha hc hac
      simp only [symPerturbedLagrangian_apply, smul_eq_mul] at hb ⊢
      calc linearLagrangian (perturbedSmoothObj f x0 γ_p) A b (a • y + c • z) lam -
            γ_d / 2 * ‖lam - lam0‖ ^ 2
          ≤ a * linearLagrangian (perturbedSmoothObj f x0 γ_p) A b y lam +
              c * linearLagrangian (perturbedSmoothObj f x0 γ_p) A b z lam -
              (a + c) * (γ_d / 2 * ‖lam - lam0‖ ^ 2) := by
            rw [hac, one_mul]; exact sub_le_sub_right hb _
        _ = a * (linearLagrangian (perturbedSmoothObj f x0 γ_p) A b y lam -
              γ_d / 2 * ‖lam - lam0‖ ^ 2) +
            c * (linearLagrangian (perturbedSmoothObj f x0 γ_p) A b z lam -
              γ_d / 2 * ‖lam - lam0‖ ^ 2) := by ring⟩
  have hpert_deriv : ∀ z : E,
      HasFDerivAt (fun y : E ↦ symPerturbedLagrangian f A b x0 lam0 γ_p γ_d y lam)
        (innerSL ℝ (grad_f z + γ_p • (z - x0) + A.adjoint lam)) z := fun z ↦ by
    have hbase : HasFDerivAt
        (fun y : E ↦ linearLagrangian (perturbedSmoothObj f x0 γ_p) A b y lam)
        (innerSL ℝ (grad_f z + γ_p • (z - x0) + A.adjoint lam)) z := by
      simpa only [perturbedAugSmoothObj_def, linearAugLagrangian_eq_linearLagrangian_add,
        zero_div, zero_mul, add_zero, zero_smul] using
        (hasLipschitzGrad_perturbedAugSmoothObj (A := A) (b := b) (x0 := x0) hf_lip le_rfl
          hγ_p_nn lam).hasFDerivAt z
    simpa only [symPerturbedLagrangian_apply] using
      hbase.sub_const (γ_d / 2 * ‖lam - lam0‖ ^ 2)
  have hw_pert := (mem_subdifferential_erealCompositeObj_iff hh.isProper hh.convex_epigraph
    hpert_conv hpert_deriv x v).1 hv
  set v' : E := v - γ_p • (x - x0)
  have hw : v' - grad_f x - A.adjoint lam ∈ TauCeti.subdifferential (innerₗ E) h x := by
    convert hw_pert using 1; dsimp only [v']; abel
  have hlag_conv : ConvexOn ℝ univ (fun z : E ↦ linearLagrangian f A b z lam) := by
    simpa only [linearAugLagrangian_eq_linearLagrangian_add, zero_div, zero_mul, add_zero] using
      convexOn_linearAugLagrangian_univ (A := A) (b := b) hf_conv le_rfl lam
  have hlag_deriv : ∀ z : E,
      HasFDerivAt (fun y : E ↦ linearLagrangian f A b y lam)
        (innerSL ℝ (grad_f z + A.adjoint lam)) z := fun z ↦ by
    simpa only [linearAugLagrangian_eq_linearLagrangian_add, zero_div, zero_mul, add_zero,
      zero_smul] using
      (hasLipschitzGrad_linearAugLagrangian (A := A) (b := b) hf_lip le_rfl lam).hasFDerivAt z
  have hv'_mem : v' ∈ TauCeti.subdifferential (innerₗ E)
      (TauCeti.erealCompositeObj (fun z : E ↦ linearLagrangian f A b z lam) h) x := by
    rwa [mem_subdifferential_erealCompositeObj_iff hh.isProper hh.convex_epigraph hlag_conv
      hlag_deriv, sub_add_eq_sub_sub]
  have hv'_norm : ‖v'‖ ≤ ε := by
    calc ‖v'‖ ≤ ‖v‖ + ‖γ_p • (x - x0)‖ := norm_sub_le _ _
      _ = ‖v‖ + γ_p * ‖x - x0‖ := by rw [norm_smul, Real.norm_of_nonneg hγ_p_nn]
      _ ≤ ε / 2 + (ε / (2 * D)) * D :=
          add_le_add hv_norm (hγ_p ▸ mul_le_mul_of_nonneg_left (hD x x0 hx_dom hx0)
            (by positivity))
      _ = ε := by field_simp [hD_pos.ne']; ring
  exact ⟨hx_dom, v', hv'_mem, hw, hv'_norm⟩

/-- Corollary of `exists_mem_subdifferential_linearLagrangian_of_perturbed`: if additionally
`‖A x - b‖ ≤ ε`, then `(x, lam)` is an `ε`-primal-dual solution (`IsEpsPrimalDualSol`). -/
theorem isEpsPrimalDualSol_of_perturbed
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {L_f D ε γ_p γ_d : ℝ} {x0 x v : E} {lam0 lam : F}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hD_pos : 0 < D) (hε : 0 < ε) (hx0 : h x0 ≠ ⊤)
    (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D)
    (hγ_p : γ_p = ε / (2 * D))
    (hv : v ∈ TauCeti.subdifferential (innerₗ E)
      (TauCeti.erealCompositeObj
        (fun z : E ↦ symPerturbedLagrangian f A b x0 lam0 γ_p γ_d z lam) h) x)
    (hv_norm : ‖v‖ ≤ ε / 2) (hfeas : ‖A x - b‖ ≤ ε) :
    IsEpsPrimalDualSol grad_f h A b ε x lam := by
  obtain ⟨hx_dom, v', _, hw, hv'_norm⟩ :=
    exists_mem_subdifferential_linearLagrangian_of_perturbed hh hf_conv hf_lip hD_pos hε hx0 hD
      hγ_p hv hv_norm
  refine isEpsPrimalDualSol_iff.2 ⟨hε, hx_dom, v' - grad_f x - A.adjoint lam, hw, ?_, hfeas⟩
  rwa [show v' - grad_f x - A.adjoint lam + grad_f x + A.adjoint lam = v' by abel]

end PerturbationSolution

/-! ### 4. Double perturbation distance bounds -/

section DoublePerturbationDistance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- General quadratic inequality `dtL ^ 2 - dtL * dL - (γ_p / (2 * γ_d)) * D ^ 2 ≤ 0` relating
`dtL = ‖tildeLamStar - lam0‖` to `dL = ‖lam0 - lamStar‖` for any unperturbed dual maximizer
`lamStar`. -/
theorem perturbedDualOpt_dist_sq_sub_le {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    {A : E →L[ℝ] F} {b : F} {x0 : E} {lam0 lamStar : F} {γ_p γ_d D : ℝ}
    (hlamStar : ∀ lam : F,
      linearCompositeDualObj f h A b lam ≤ linearCompositeDualObj f h A b lamStar)
    (hγ_p : 0 ≤ γ_p) (hγ_d : 0 < γ_d) (hx0 : h x0 ≠ ⊤)
    (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D) :
    let dtL := ‖perturbedDualOpt f h A b x0 lam0 γ_p γ_d - lam0‖
    let dL := ‖lam0 - lamStar‖
    dtL ^ 2 - dtL * dL - γ_p / (2 * γ_d) * D ^ 2 ≤ 0 := by
  dsimp only
  set tl := perturbedDualOpt f h A b x0 lam0 γ_p γ_d
  set dtL := ‖tl - lam0‖
  set dL := ‖lam0 - lamStar‖
  have hlb_growth := half_gamma_d_norm_sub_sq_le_perturbedDualObj_sub hh hf_cont hdom_bdd A b
    x0 lam0 γ_p hγ_d lamStar
  have hnorm_expand : ‖lamStar - tl‖ ^ 2 =
      dL ^ 2 - 2 * ⟪lamStar - lam0, tl - lam0⟫ + dtL ^ 2 := by
    rw [show lamStar - tl = (lamStar - lam0) - (tl - lam0) by abel, norm_sub_sq_real,
      norm_sub_rev lamStar lam0]
  have hcs : ⟪lamStar - lam0, tl - lam0⟫ ≤ dL * dtL :=
    (real_inner_le_norm _ _).trans_eq (by rw [norm_sub_rev lamStar lam0])
  have hdiff_lb :
      γ_d / 2 * dL ^ 2 - γ_d * dL * dtL + γ_d / 2 * dtL ^ 2 ≤
        perturbedDualObj f h A b x0 lam0 γ_p γ_d tl -
          perturbedDualObj f h A b x0 lam0 γ_p γ_d lamStar := by
    rw [hnorm_expand] at hlb_growth; nlinarith
  have hub_star := linearCompositeDualObj_sub_quad_le_perturbedDualObj hh hf_cont hdom_bdd A b
    x0 lam0 hγ_p γ_d lamStar
  have hub_tl := perturbedDualObj_le_linearCompositeDualObj_add hh hf_cont hdom_bdd A b lam0
    hγ_p γ_d hx0 hD tl
  have hd_tl_le := hlamStar tl
  rw [norm_sub_rev lamStar lam0] at hub_star
  have hcomb : γ_d * dtL ^ 2 - γ_d * dtL * dL - γ_p / 2 * D ^ 2 ≤ 0 := by linarith
  have hmul : γ_d * (dtL ^ 2 - dtL * dL - γ_p / (2 * γ_d) * D ^ 2) =
      γ_d * dtL ^ 2 - γ_d * dtL * dL - γ_p / 2 * D ^ 2 := by field_simp [hγ_d.ne']
  nlinarith

/-- Double perturbation distance bound: when `γ_p = ε / (2 * D)`, `0 < γ_d`, and
`dtL * γ_d = C0 * ε` (`0 < C0`, `0 < ε`, `0 < D`), the perturbed dual distance satisfies
`dtL ≤ dL + D / (4 * C0)` uniformly in `ε`. -/
theorem perturbedDualOpt_dist_le {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    {A : E →L[ℝ] F} {b : F} {x0 : E} {lam0 lamStar : F} {ε D C0 γ_p γ_d : ℝ}
    (hlamStar : ∀ lam : F,
      linearCompositeDualObj f h A b lam ≤ linearCompositeDualObj f h A b lamStar)
    (hε : 0 < ε) (hD_pos : 0 < D) (hC0 : 0 < C0)
    (hx0 : h x0 ≠ ⊤) (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D)
    (hγ_p : γ_p = ε / (2 * D)) (hγ_d : 0 < γ_d)
    (hprod : ‖perturbedDualOpt f h A b x0 lam0 γ_p γ_d - lam0‖ * γ_d = C0 * ε) :
    ‖perturbedDualOpt f h A b x0 lam0 γ_p γ_d - lam0‖ ≤
      ‖lam0 - lamStar‖ + D / (4 * C0) := by
  set dtL := ‖perturbedDualOpt f h A b x0 lam0 γ_p γ_d - lam0‖
  have hγ_p_nn : 0 ≤ γ_p := by rw [hγ_p]; positivity
  have hquad := perturbedDualOpt_dist_sq_sub_le hh hf_cont hdom_bdd (lam0 := lam0) hlamStar
    hγ_p_nn hγ_d hx0 hD
  dsimp only at hquad
  have hdtL_pos : 0 < dtL := pos_of_mul_pos_left (hprod ▸ mul_pos hC0 hε) hγ_d.le
  have hratio : γ_p / (2 * γ_d) * D ^ 2 = dtL * (D / (4 * C0)) := by
    rw [hγ_p, div_mul_eq_mul_div, div_eq_iff (by positivity : (2 : ℝ) * γ_d ≠ 0)]
    calc ε / (2 * D) * D ^ 2 = (C0 * ε) * (D / (2 * C0)) := by
          field_simp [hD_pos.ne', hC0.ne']
      _ = (dtL * γ_d) * (D / (2 * C0)) := by rw [← hprod]
      _ = dtL * (D / (4 * C0)) * (2 * γ_d) := by field_simp [hC0.ne']; ring
  rw [hratio] at hquad
  nlinarith

/-- Division-form wrapper for `perturbedDualOpt_dist_le` under `0 < dtL` and
`γ_d = C0 * ε / dtL`. -/
theorem perturbedDualOpt_dist_le_of_div {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    {A : E →L[ℝ] F} {b : F} {x0 : E} {lam0 lamStar : F} {ε D C0 γ_p γ_d : ℝ}
    (hlamStar : ∀ lam : F,
      linearCompositeDualObj f h A b lam ≤ linearCompositeDualObj f h A b lamStar)
    (hε : 0 < ε) (hD_pos : 0 < D) (hC0 : 0 < C0)
    (hx0 : h x0 ≠ ⊤) (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D)
    (hγ_p : γ_p = ε / (2 * D))
    (hdtL : 0 < ‖perturbedDualOpt f h A b x0 lam0 γ_p γ_d - lam0‖)
    (hγ_d : γ_d = C0 * ε / ‖perturbedDualOpt f h A b x0 lam0 γ_p γ_d - lam0‖) :
    ‖perturbedDualOpt f h A b x0 lam0 γ_p γ_d - lam0‖ ≤
      ‖lam0 - lamStar‖ + D / (4 * C0) := by
  set dtL := ‖perturbedDualOpt f h A b x0 lam0 γ_p γ_d - lam0‖
  have hγ_d_pos : 0 < γ_d := by rw [hγ_d]; positivity
  have hprod : dtL * γ_d = C0 * ε :=
    (congrArg (dtL * ·) hγ_d).trans (mul_div_cancel₀ _ hdtL.ne')
  exact perturbedDualOpt_dist_le hh hf_cont hdom_bdd hlamStar hε hD_pos hC0 hx0 hD hγ_p
    hγ_d_pos hprod

/-- Companion bound for `\hat{R}_{\tilde{\Lambda}} = max 1 dtL`: if `γ_p = ε / (2 * D)`,
`0 < γ_d`, and `C0 * ε ≤ max 1 dtL * γ_d`, then `max 1 dtL ≤ max 1 dL + D / (4 * C0)`. -/
theorem max_one_perturbedDualOpt_dist_le {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    {A : E →L[ℝ] F} {b : F} {x0 : E} {lam0 lamStar : F} {ε D C0 γ_p γ_d : ℝ}
    (hlamStar : ∀ lam : F,
      linearCompositeDualObj f h A b lam ≤ linearCompositeDualObj f h A b lamStar)
    (hε : 0 < ε) (hD_pos : 0 < D) (hC0 : 0 < C0)
    (hx0 : h x0 ≠ ⊤) (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D)
    (hγ_p : γ_p = ε / (2 * D)) (hγ_d : 0 < γ_d)
    (hprod_le : C0 * ε ≤ max 1 ‖perturbedDualOpt f h A b x0 lam0 γ_p γ_d - lam0‖ * γ_d) :
    max 1 ‖perturbedDualOpt f h A b x0 lam0 γ_p γ_d - lam0‖ ≤
      max 1 ‖lam0 - lamStar‖ + D / (4 * C0) := by
  set dtL := ‖perturbedDualOpt f h A b x0 lam0 γ_p γ_d - lam0‖
  set dL := ‖lam0 - lamStar‖
  by_cases hle1 : dtL ≤ 1
  · rw [max_eq_left hle1]
    have hpos : 0 < D / (4 * C0) := by positivity
    linarith [le_max_left (1 : ℝ) dL]
  · push Not at hle1
    rw [max_eq_right hle1.le] at hprod_le ⊢
    have hγ_p_nn : 0 ≤ γ_p := by rw [hγ_p]; positivity
    have hquad := perturbedDualOpt_dist_sq_sub_le hh hf_cont hdom_bdd (lam0 := lam0) hlamStar
      hγ_p_nn hγ_d hx0 hD
    dsimp only at hquad
    have hterm_le : γ_p / (2 * γ_d) * D ^ 2 ≤ dtL * (D / (4 * C0)) := by
      rw [hγ_p, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * γ_d)]
      have h1 : ε / (2 * D) * D ^ 2 = (C0 * ε) * (D / (2 * C0)) := by
        field_simp [hD_pos.ne', hC0.ne']
      have h2 : dtL * (D / (4 * C0)) * (2 * γ_d) = (dtL * γ_d) * (D / (2 * C0)) := by
        field_simp [hC0.ne']; ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right hprod_le (by positivity)
    have hdtL_pos : 0 < dtL := lt_trans zero_lt_one hle1
    have hdtL_le : dtL ≤ dL + D / (4 * C0) := by nlinarith
    linarith [le_max_right (1 : ℝ) dL]

end DoublePerturbationDistance

/-! ### 5. Continuity of `perturbedDualOpt` and I-FALM parameter existence -/

section ContinuityAndParamExistence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma two_gamma_d_perturbedDualOpt_ineq {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F) (γ_p : ℝ)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    let l₁ := perturbedDualOpt f h A b x0 lam0 γ_p γ₁
    let l₂ := perturbedDualOpt f h A b x0 lam0 γ_p γ₂
    (γ₁ + γ₂) / 2 * ‖l₁ - l₂‖ ^ 2 ≤
      (γ₁ - γ₂) / 2 * (‖l₂ - lam0‖ ^ 2 - ‖l₁ - lam0‖ ^ 2) := by
  dsimp only
  set l₁ := perturbedDualOpt f h A b x0 lam0 γ_p γ₁
  set l₂ := perturbedDualOpt f h A b x0 lam0 γ_p γ₂
  have h1 := half_gamma_d_norm_sub_sq_le_perturbedDualObj_sub hh hf_cont hdom_bdd A b x0 lam0
    γ_p hγ₁ l₂
  have h2 := half_gamma_d_norm_sub_sq_le_perturbedDualObj_sub hh hf_cont hdom_bdd A b x0 lam0
    γ_p hγ₂ l₁
  rw [norm_sub_rev l₂ l₁] at h1
  simp only [perturbedDualObj_apply] at h1 h2
  linarith

/-- Antitonicity of `γ_d ↦ ‖perturbedDualOpt f h A b x0 lam0 γ_p γ_d - lam0‖` on `(0, ∞)`. -/
theorem antitoneOn_norm_perturbedDualOpt_sub {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F) (γ_p : ℝ) :
    AntitoneOn (fun γ_d : ℝ ↦ ‖perturbedDualOpt f h A b x0 lam0 γ_p γ_d - lam0‖) (Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hineq := two_gamma_d_perturbedDualOpt_ineq hh hf_cont hdom_bdd A b x0 lam0 γ_p hγ₁ hγ₂
    dsimp only at hineq
    set l₁ := perturbedDualOpt f h A b x0 lam0 γ_p γ₁
    set l₂ := perturbedDualOpt f h A b x0 lam0 γ_p γ₂
    have hnn : 0 ≤ (γ₁ + γ₂) / 2 * ‖l₁ - l₂‖ ^ 2 := by
      have hpos : 0 < γ₁ + γ₂ := add_pos hγ₁ hγ₂
      positivity
    have hsq_le : ‖l₂ - lam0‖ ^ 2 ≤ ‖l₁ - lam0‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (l₁ - lam0), norm_nonneg (l₂ - lam0)]

/-- Local Lipschitz sensitivity bound for `γ_d ↦ perturbedDualOpt f h A b x0 lam0 γ_p γ_d` on
`(0, ∞)`. -/
theorem norm_perturbedDualOpt_sub_perturbedDualOpt_le {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F) (γ_p : ℝ)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    let l₁ := perturbedDualOpt f h A b x0 lam0 γ_p γ₁
    let l₂ := perturbedDualOpt f h A b x0 lam0 γ_p γ₂
    ‖l₁ - l₂‖ ≤ |γ₁ - γ₂| / (γ₁ + γ₂) * (‖l₁ - lam0‖ + ‖l₂ - lam0‖) := by
  dsimp only
  set l₁ := perturbedDualOpt f h A b x0 lam0 γ_p γ₁
  set l₂ := perturbedDualOpt f h A b x0 lam0 γ_p γ₂
  have hsum_pos : 0 < γ₁ + γ₂ := add_pos hγ₁ hγ₂
  rcases eq_or_lt_of_le (norm_nonneg (l₁ - l₂)) with h0 | hpos
  · rw [← h0]; positivity
  · have hineq := two_gamma_d_perturbedDualOpt_ineq hh hf_cont hdom_bdd A b x0 lam0 γ_p hγ₁ hγ₂
    dsimp only at hineq
    have htri : |‖l₂ - lam0‖ - ‖l₁ - lam0‖| ≤ ‖l₁ - l₂‖ := by
      have h := abs_norm_sub_norm_le (l₂ - lam0) (l₁ - lam0)
      rwa [show (l₂ - lam0) - (l₁ - lam0) = -(l₁ - l₂) by abel, norm_neg] at h
    have hsum_nn : 0 ≤ ‖l₁ - lam0‖ + ‖l₂ - lam0‖ := by positivity
    have hsq_diff : |‖l₂ - lam0‖ ^ 2 - ‖l₁ - lam0‖ ^ 2| ≤
        ‖l₁ - l₂‖ * (‖l₁ - lam0‖ + ‖l₂ - lam0‖) := by
      calc |‖l₂ - lam0‖ ^ 2 - ‖l₁ - lam0‖ ^ 2|
          = |‖l₂ - lam0‖ - ‖l₁ - lam0‖| * (‖l₁ - lam0‖ + ‖l₂ - lam0‖) := by
              rw [show ‖l₂ - lam0‖ ^ 2 - ‖l₁ - lam0‖ ^ 2 =
                (‖l₂ - lam0‖ - ‖l₁ - lam0‖) * (‖l₁ - lam0‖ + ‖l₂ - lam0‖) by ring,
                abs_mul, abs_of_nonneg hsum_nn]
        _ ≤ ‖l₁ - l₂‖ * (‖l₁ - lam0‖ + ‖l₂ - lam0‖) :=
            mul_le_mul_of_nonneg_right htri hsum_nn
    have hprod_le : (γ₁ + γ₂) * ‖l₁ - l₂‖ ^ 2 ≤
        |γ₁ - γ₂| * (‖l₁ - l₂‖ * (‖l₁ - lam0‖ + ‖l₂ - lam0‖)) := by
      have habs : (γ₁ - γ₂) * (‖l₂ - lam0‖ ^ 2 - ‖l₁ - lam0‖ ^ 2) ≤
          |γ₁ - γ₂| * (‖l₁ - l₂‖ * (‖l₁ - lam0‖ + ‖l₂ - lam0‖)) := by
        calc (γ₁ - γ₂) * (‖l₂ - lam0‖ ^ 2 - ‖l₁ - lam0‖ ^ 2)
            ≤ |(γ₁ - γ₂) * (‖l₂ - lam0‖ ^ 2 - ‖l₁ - lam0‖ ^ 2)| := le_abs_self _
          _ = |γ₁ - γ₂| * |‖l₂ - lam0‖ ^ 2 - ‖l₁ - lam0‖ ^ 2| := abs_mul _ _
          _ ≤ |γ₁ - γ₂| * (‖l₁ - l₂‖ * (‖l₁ - lam0‖ + ‖l₂ - lam0‖)) :=
              mul_le_mul_of_nonneg_left hsq_diff (abs_nonneg _)
      linarith
    have hcancel : (γ₁ + γ₂) * ‖l₁ - l₂‖ ≤ |γ₁ - γ₂| * (‖l₁ - lam0‖ + ‖l₂ - lam0‖) := by
      nlinarith
    rwa [div_mul_eq_mul_div, le_div_iff₀ hsum_pos, mul_comm]

/-- Continuity of `γ_d ↦ perturbedDualOpt f h A b x0 lam0 γ_p γ_d` on `(0, ∞)`. -/
theorem continuousOn_perturbedDualOpt_gamma_d {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (A : E →L[ℝ] F) (b : F) (x0 : E) (lam0 : F) (γ_p : ℝ) :
    ContinuousOn (fun γ_d : ℝ ↦ perturbedDualOpt f h A b x0 lam0 γ_p γ_d) (Ioi 0) := by
  intro γ₀ hγ₀
  change 0 < γ₀ at hγ₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  set l₀ := perturbedDualOpt f h A b x0 lam0 γ_p γ₀
  set l_half := perturbedDualOpt f h A b x0 lam0 γ_p (γ₀ / 2)
  set K := ‖l_half - lam0‖ + ‖l₀ - lam0‖ + 1
  have hK_pos : 0 < K := by positivity
  let δ := min (γ₀ / 2) (γ₀ * ε / K)
  refine ⟨δ, lt_min (by positivity) (by positivity), fun γ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  have hδ1 : δ ≤ γ₀ / 2 := min_le_left _ _
  have hδ2 : δ ≤ γ₀ * ε / K := min_le_right _ _
  have hγ_ge : γ₀ / 2 ≤ γ := by linarith [(abs_lt.1 hdist).1]
  have hγ_pos : 0 < γ := by linarith
  have hhalf_mem : γ₀ / 2 ∈ Ioi (0 : ℝ) := div_pos hγ₀ two_pos
  have hant := antitoneOn_norm_perturbedDualOpt_sub hh hf_cont hdom_bdd A b x0 lam0 γ_p
    hhalf_mem hγ_pos hγ_ge
  have hlip := norm_perturbedDualOpt_sub_perturbedDualOpt_le hh hf_cont hdom_bdd A b x0 lam0 γ_p
    hγ_pos hγ₀
  dsimp only at hant hlip
  set l := perturbedDualOpt f h A b x0 lam0 γ_p γ
  have hsum_le_K : ‖l - lam0‖ + ‖l₀ - lam0‖ ≤ K := by dsimp only [K]; linarith
  have hden_gt : γ₀ < γ + γ₀ := by linarith
  rw [dist_eq_norm]
  calc ‖l - l₀‖ ≤ |γ - γ₀| / (γ + γ₀) * (‖l - lam0‖ + ‖l₀ - lam0‖) := hlip
    _ ≤ |γ - γ₀| / γ₀ * K := by
        refine mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) hγ₀ hden_gt.le) hsum_le_K
          (by positivity) (by positivity)
    _ < (γ₀ * ε / K) / γ₀ * K := by
        have habs_lt : |γ - γ₀| < γ₀ * ε / K := hdist.trans_le hδ2
        exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right habs_lt hγ₀) hK_pos
    _ = ε := by field_simp [hγ₀.ne', hK_pos.ne']

/-- Existence of valid positive I-FALM parameters `(γ_d, α)` for any initial dual center `lam0`
under linearly constrained composite Slater and smoothness assumptions. -/
theorem exists_ifalm_params_of_lam0
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {L_f D ε : ℝ} {x0 : E} (lam0 : F)
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hL_f : 0 < L_f) (hA : ‖A‖ ≠ 0) (hsl : HasLinearCompositeSlater h A b)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (hD1 : 1 ≤ D) (hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D)
    (hx0 : h x0 ≠ ⊤) (hε : 0 < ε) (hε_le : ε ≤ ‖A‖ ^ 2 / L_f) :
    let ρ := L_f / ‖A‖ ^ 2
    let ε0 := ρ⁻¹
    let σ : ℝ := 1 / 4
    let γ_p := ε / (2 * D)
    ∃ γ_d α : ℝ,
      0 < γ_d ∧ 0 < α ∧
      ε ≤ ε0 ∧ 4 * σ * ρ * ε ≤ 1 ∧ σ * ρ * ε ^ 2 ≤ D * ε / 4 ∧
      α < (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2 ∧
      α ≤ min ((9 / 10) * (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2)
        ((15 * D * ε / (28 * ε0)) ^ Real.sqrt (ρ * ε / D)) ∧
      let R_cal :=
        max 1 ‖perturbedDualOpt f h A b x0 lam0 γ_p γ_d - lam0‖ *
          (1 + Real.sqrt (2 * ε0 * floraConstC γ_d ρ α)) *
          (2 / Real.sqrt (1 - σ) + 1)
      γ_d = σ ^ (3 / 2 : ℝ) * ε / (Real.sqrt 3 * R_cal) := by
  dsimp only
  set ρ := L_f / ‖A‖ ^ 2
  set ε0 := ρ⁻¹
  set σ : ℝ := 1 / 4
  set γ_p := ε / (2 * D)
  have hA2_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg A) hA.symm)
  have hρ_pos : 0 < ρ := div_pos hL_f hA2_pos
  have hε0_pos : 0 < ε0 := inv_pos.2 hρ_pos
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hγ_p_pos : 0 < γ_p := div_pos hε (mul_pos two_pos hD_pos)
  have hε_le_ε0 : ε ≤ ε0 := by
    have hε0_eq : ε0 = ‖A‖ ^ 2 / L_f := by dsimp only [ε0, ρ]; rw [inv_div]
    exact hε0_eq ▸ hε_le
  have hρε : ρ * ε ≤ 1 := by
    dsimp only [ρ]
    rw [div_mul_eq_mul_div, div_le_one hA2_pos]
    linarith [(le_div_iff₀ hL_f).1 hε_le]
  have h4σρε : 4 * σ * ρ * ε ≤ 1 := by
    have h4 : 4 * σ = 1 := by dsimp only [σ]; norm_num
    calc 4 * σ * ρ * ε = (4 * σ) * (ρ * ε) := by ring
      _ ≤ 1 * 1 := mul_le_mul h4.le hρε (mul_nonneg hρ_pos.le hε.le) zero_le_one
      _ = 1 := one_mul 1
  have hσρε2 : σ * ρ * ε ^ 2 ≤ D * ε / 4 := by
    have h1 : σ * ρ * ε ≤ 1 / 4 := by
      have h4 : 4 * (σ * ρ * ε) ≤ 1 := by simpa only [mul_assoc] using h4σρε
      calc σ * ρ * ε = (4 * (σ * ρ * ε)) / 4 := by ring
        _ ≤ 1 / 4 := div_le_div_of_nonneg_right h4 (by norm_num)
    calc σ * ρ * ε ^ 2 = (σ * ρ * ε) * ε := by ring
      _ ≤ (1 / 4) * (D * ε) :=
          mul_le_mul h1 (le_mul_of_one_le_left hε.le hD1) hε.le (by norm_num)
      _ = D * ε / 4 := by ring
  set target := σ ^ (3 / 2 : ℝ) * ε / Real.sqrt 3
  have htarget_pos : 0 < target := div_pos
    (mul_pos (Real.rpow_pos_of_pos (by norm_num [σ]) _) hε) (Real.sqrt_pos.2 (by norm_num))
  set γ_hi := target
  let α_bound : ℝ → ℝ := fun γ ↦
    min ((9 / 10) * (1 + Real.sqrt (ρ * γ))⁻¹ ^ 2)
      ((15 * D * ε / (28 * ε0)) ^ Real.sqrt (ρ * ε / D))
  set α := (1 / 2) * α_bound γ_hi
  have hα_hi_pos : 0 < α_bound γ_hi :=
    lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_le_hi : α ≤ α_bound γ_hi := by dsimp only [α]; linarith only [hα_hi_pos]
  have hα_lt_inv_hi : α < (1 + Real.sqrt (ρ * γ_hi))⁻¹ ^ 2 := by
    have h1 : α ≤ (9 / 10) * (1 + Real.sqrt (ρ * γ_hi))⁻¹ ^ 2 :=
      hα_le_hi.trans (min_le_left _ _)
    have hinv_pos : 0 < (1 + Real.sqrt (ρ * γ_hi))⁻¹ ^ 2 := by positivity
    linarith only [h1, hinv_pos]
  obtain ⟨⟨lamStar, hlamStar_eq⟩, hweak⟩ :=
    exists_linearCompositeDualMax_of_slater hh hf_conv hf_lip.continuous hdom_bdd hsl
  have hlamStar_max : ∀ lam : F,
      linearCompositeDualObj f h A b lam ≤ linearCompositeDualObj f h A b lamStar :=
    fun lam ↦ hlamStar_eq ▸ hweak lam
  set dL := ‖lam0 - lamStar‖
  set c_σ := 2 / Real.sqrt (1 - σ) + 1
  have hc_σ_ge_one : 1 ≤ c_σ := le_add_of_nonneg_left (by positivity)
  set M := (1 + Real.sqrt (2 * ε0 * floraConstC γ_hi ρ α)) * c_σ
  have hM_pos : 0 < M := by positivity
  set δ := target / M
  have hδ_pos : 0 < δ := div_pos htarget_pos hM_pos
  set K_p := γ_p / 2 * D ^ 2
  have hK_p_pos : 0 < K_p := by positivity
  set γ_lo := min γ_hi (min ((δ / 2) / (dL + 1)) ((δ / 2) ^ 2 / K_p))
  have hγ_lo_pos : 0 < γ_lo := lt_min htarget_pos (lt_min (by positivity) (by positivity))
  have hlo_le_hi : γ_lo ≤ γ_hi := min_le_left _ _
  let R_cal : ℝ → ℝ := fun γ ↦
    max 1 ‖perturbedDualOpt f h A b x0 lam0 γ_p γ - lam0‖ *
      (1 + Real.sqrt (2 * ε0 * floraConstC γ ρ α)) * c_σ
  let G : ℝ → ℝ := fun γ ↦ γ * R_cal γ
  have hinv_anti {γ : ℝ} (hγ : γ ≤ γ_hi) :
      (1 + Real.sqrt (ρ * γ_hi))⁻¹ ^ 2 ≤ (1 + Real.sqrt (ρ * γ))⁻¹ ^ 2 :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity)
      (add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hγ hρ_pos.le)))) 2
  have hC_mono : ∀ γ ∈ Icc (0 : ℝ) γ_hi, floraConstC γ ρ α ≤ floraConstC γ_hi ρ α := by
    intro γ hγ
    rw [floraConstC_def, floraConstC_def]
    exact (summable_floraBCum_mul_pow hγ.1 hρ_pos hα_pos.le
      (hα_lt_inv_hi.trans_le (hinv_anti hγ.2))).tsum_le_tsum
      (fun i ↦ mul_le_mul_of_nonneg_right (floraBCum_mono_mu hγ.1 hγ.2 hρ_pos (i + 1))
        (pow_nonneg hα_pos.le i))
      (summable_floraBCum_mul_pow htarget_pos.le hρ_pos hα_pos.le hα_lt_inv_hi)
  have hG_lo : G γ_lo ≤ target := by
    set dtL_lo := ‖perturbedDualOpt f h A b x0 lam0 γ_p γ_lo - lam0‖
    have hquad := perturbedDualOpt_dist_sq_sub_le hh hf_lip.continuous hdom_bdd (lam0 := lam0)
      hlamStar_max hγ_p_pos.le hγ_lo_pos hx0 hD
    dsimp only at hquad
    rw [show γ_p / (2 * γ_lo) * D ^ 2 = K_p / γ_lo by dsimp only [K_p]; ring] at hquad
    have hrad_pos : 0 < Real.sqrt (K_p / γ_lo) := Real.sqrt_pos.2 (div_pos hK_p_pos hγ_lo_pos)
    have hdtL_le : dtL_lo ≤ dL + Real.sqrt (K_p / γ_lo) := by
      have hsq := Real.sq_sqrt (div_nonneg hK_p_pos.le hγ_lo_pos.le)
      have hdL_nn : 0 ≤ dL := norm_nonneg _
      have hdtL_nn : 0 ≤ dtL_lo := norm_nonneg _
      nlinarith only [hquad, hsq, hrad_pos, hdL_nn, hdtL_nn]
    have hlo1 : γ_lo ≤ (δ / 2) / (dL + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have hlo2 : γ_lo ≤ (δ / 2) ^ 2 / K_p := (min_le_right _ _).trans (min_le_right _ _)
    have hdL_nn : 0 ≤ dL := norm_nonneg _
    have hpart1 : γ_lo * dL ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hγ_lo_pos.le).trans
        ((le_div_iff₀ (by positivity : 0 < dL + 1)).1 hlo1)
    have hpart2 : γ_lo * Real.sqrt (K_p / γ_lo) ≤ δ / 2 := by
      have hrew : γ_lo * Real.sqrt (K_p / γ_lo) = Real.sqrt (γ_lo * K_p) := by
        calc γ_lo * Real.sqrt (K_p / γ_lo)
            = Real.sqrt (γ_lo ^ 2) * Real.sqrt (K_p / γ_lo) := by
                rw [Real.sqrt_sq hγ_lo_pos.le]
          _ = Real.sqrt (γ_lo ^ 2 * (K_p / γ_lo)) :=
              (Real.sqrt_mul (sq_nonneg γ_lo) _).symm
          _ = Real.sqrt (γ_lo * K_p) := by congr 1; field_simp [hγ_lo_pos.ne']
      exact hrew ▸ Real.sqrt_le_iff.2 ⟨by positivity, (le_div_iff₀ hK_p_pos).1 hlo2⟩
    have hmul_dtL : γ_lo * dtL_lo ≤ δ := by
      calc γ_lo * dtL_lo
          ≤ γ_lo * (dL + Real.sqrt (K_p / γ_lo)) :=
            mul_le_mul_of_nonneg_left hdtL_le hγ_lo_pos.le
        _ = γ_lo * dL + γ_lo * Real.sqrt (K_p / γ_lo) := mul_add _ _ _
        _ ≤ δ / 2 + δ / 2 := add_le_add hpart1 hpart2
        _ = δ := add_halves δ
    have hγ_lo_le_δ : γ_lo ≤ δ := by
      have hdiv : (δ / 2) / (dL + 1) ≤ δ / 2 :=
        div_le_self (by positivity) (le_add_of_nonneg_left hdL_nn)
      linarith only [hlo1, hdiv, hδ_pos]
    have hmax_le : γ_lo * max 1 dtL_lo ≤ δ := by
      rw [mul_max_of_nonneg _ _ hγ_lo_pos.le, mul_one]; exact max_le hγ_lo_le_δ hmul_dtL
    have hR_le_M : (1 + Real.sqrt (2 * ε0 * floraConstC γ_lo ρ α)) * c_σ ≤ M :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (hC_mono γ_lo ⟨hγ_lo_pos.le, hlo_le_hi⟩) (by positivity))))
        (by positivity)
    calc G γ_lo
        = (γ_lo * max 1 dtL_lo) * ((1 + Real.sqrt (2 * ε0 * floraConstC γ_lo ρ α)) * c_σ) := by
            dsimp only [G, R_cal]; ring
      _ ≤ δ * M := mul_le_mul hmax_le hR_le_M (by positivity) hδ_pos.le
      _ = target := div_mul_cancel₀ _ hM_pos.ne'
  have hR_ge_one (γ : ℝ) : 1 ≤ R_cal γ := by
    have h1 : 1 ≤ max (1 : ℝ) ‖perturbedDualOpt f h A b x0 lam0 γ_p γ - lam0‖ := le_max_left _ _
    have h2 : 1 ≤ 1 + Real.sqrt (2 * ε0 * floraConstC γ ρ α) :=
      le_add_of_nonneg_right (Real.sqrt_nonneg _)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) hc_σ_ge_one
  have hG_hi : target ≤ G γ_hi := le_mul_of_one_le_right htarget_pos.le (hR_ge_one γ_hi)
  have hG_cont : ContinuousOn G (Icc γ_lo γ_hi) := by
    have hsub_pos : Icc γ_lo γ_hi ⊆ Ioi (0 : ℝ) := fun _ hγ ↦ lt_of_lt_of_le hγ_lo_pos hγ.1
    have hsub_0 : Icc γ_lo γ_hi ⊆ Icc (0 : ℝ) γ_hi :=
      fun _ hγ ↦ ⟨hγ_lo_pos.le.trans hγ.1, hγ.2⟩
    have hopt_cont := (continuousOn_perturbedDualOpt_gamma_d hh hf_lip.continuous hdom_bdd A b
      x0 lam0 γ_p).mono hsub_pos
    have hmax_cont : ContinuousOn
        (fun γ ↦ max (1 : ℝ) ‖perturbedDualOpt f h A b x0 lam0 γ_p γ - lam0‖)
        (Icc γ_lo γ_hi) :=
      (continuous_const.max (continuous_norm.comp (continuous_id.sub continuous_const)))
        |>.comp_continuousOn hopt_cont
    have hC_cont := (continuousOn_floraConstC_left hρ_pos htarget_pos.le hα_pos.le
      hα_lt_inv_hi).mono hsub_0
    have hfac_cont : ContinuousOn
        (fun γ ↦ 1 + Real.sqrt (2 * ε0 * floraConstC γ ρ α)) (Icc γ_lo γ_hi) :=
      (continuous_const.add (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)))
        |>.comp_continuousOn hC_cont
    exact continuousOn_id.mul ((hmax_cont.mul hfac_cont).mul continuousOn_const)
  obtain ⟨γ_d, hγ_d_mem, hG_eq⟩ := intermediate_value_Icc hlo_le_hi hG_cont ⟨hG_lo, hG_hi⟩
  have hγ_d_pos : 0 < γ_d := lt_of_lt_of_le hγ_lo_pos hγ_d_mem.1
  have hinv_gd := hinv_anti hγ_d_mem.2
  have hR_pos : 0 < R_cal γ_d := lt_of_lt_of_le zero_lt_one (hR_ge_one γ_d)
  have hγ_d_eq : γ_d = σ ^ (3 / 2 : ℝ) * ε / (Real.sqrt 3 * R_cal γ_d) := by
    rw [eq_div_iff (mul_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num)) hR_pos.ne')]
    have ht : σ ^ (3 / 2 : ℝ) * ε = target * Real.sqrt 3 :=
      (div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 (by norm_num))).symm
    rw [ht, ← hG_eq]; dsimp only [G]; ring
  exact ⟨γ_d, α, hγ_d_pos, hα_pos, hε_le_ε0, h4σρε, hσρε2, hα_lt_inv_hi.trans_le hinv_gd,
    hα_le_hi.trans (min_le_min (mul_le_mul_of_nonneg_left hinv_gd (by norm_num)) le_rfl),
    hγ_d_eq⟩

/-- Existence of valid positive I-FALM parameters `(γ_d, α)` at initial dual multiplier
`lam0 = 0`. -/
theorem exists_ifalm_params
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {L_f D ε : ℝ} {x0 : E}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hL_f : 0 < L_f) (hA : ‖A‖ ≠ 0) (hsl : HasLinearCompositeSlater h A b)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (hD1 : 1 ≤ D) (hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D)
    (hx0 : h x0 ≠ ⊤) (hε : 0 < ε) (hε_le : ε ≤ ‖A‖ ^ 2 / L_f) :
    let ρ := L_f / ‖A‖ ^ 2
    let ε0 := ρ⁻¹
    let σ : ℝ := 1 / 4
    let γ_p := ε / (2 * D)
    ∃ γ_d α : ℝ,
      0 < γ_d ∧ 0 < α ∧
      ε ≤ ε0 ∧ 4 * σ * ρ * ε ≤ 1 ∧ σ * ρ * ε ^ 2 ≤ D * ε / 4 ∧
      α < (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2 ∧
      α ≤ min ((9 / 10) * (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2)
        ((15 * D * ε / (28 * ε0)) ^ Real.sqrt (ρ * ε / D)) ∧
      let R_cal :=
        max 1 ‖perturbedDualOpt f h A b x0 0 γ_p γ_d‖ *
          (1 + Real.sqrt (2 * ε0 * floraConstC γ_d ρ α)) *
          (2 / Real.sqrt (1 - σ) + 1)
      γ_d = σ ^ (3 / 2 : ℝ) * ε / (Real.sqrt 3 * R_cal) := by
  simpa only [sub_zero] using
    exists_ifalm_params_of_lam0 (0 : F) hh hf_conv hf_lip hL_f hA hsl hdom_bdd hD1 hD hx0 hε
      hε_le

end ContinuityAndParamExistence

end Papers.arxiv_2602_17878

end
