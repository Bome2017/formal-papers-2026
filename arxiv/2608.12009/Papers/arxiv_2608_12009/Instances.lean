/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhan Jin, Shengze Xu, Binghui Xie,
   Kaiwen Zhou, Fan Jia, James Cheng, Tieyong Zeng, "Adaptive Bregman Proximal Stochastic
   Gradient with a Stabilized Barzilai--Borwein Step Size", arXiv:2608.12009,
   https://arxiv.org/abs/2608.12009. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12009.ConvexConvergence
public import Papers.arxiv_2608_12009.NonconvexConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Convex.HessianTaylor
import PaperLib.Optimization.Convex.NormedConvexDuality
import PaperLib.Optimization.FirstOrder.BregmanProximal
import PaperLib.Optimization.FirstOrder.RelativeSmoothness
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Problem Models and Euclidean Compact-Domain Non-Vacuity Witness for Theorem 2

Formalizes the remaining optimization models and a complete Euclidean non-vacuity witness for
*Adaptive Bregman Proximal Stochastic Gradient with a Stabilized Barzilai--Borwein Step Size*
(`arXiv:2608.12009`):

1. **Regularized binary classification (§2.2 & §4.1)**: logistic component `logisticComp`,
   curvature weight `logisticCurvatureWeight` (`p_i(x) ∈ (0, 1/4]`), `C^∞` regularity, exact
   first derivative, exact Hessian formula `H_k` (`logisticFiniteSumHessian`), `λ`-strong
   convexity, `(b^2 ‖a‖^2 / 4 + λ)`-smoothness (`IsSmoothWrt`), Lipschitz gradient, and convex
   self-bounding inequality.
2. **Sparse NMF quartic kernel and rescaling symmetry (§4.4 & §3.3)**: `nmfQuarticKernel`, bridge
   to `Optimization.quarticKernel`, `C^∞` regularity, `‖M‖_F`-strong convexity and `IsDGF`,
   rescaling invariance `(t • U) * (t⁻¹ • V) = U * V`, unboundedness of sublevel sets, and
   compactness under an explicit box constraint.
3. **Joint Euclidean compact-`dom h` witness for Theorem 2**: concrete non-degenerate
   `EuclideanSpace ℝ (Fin 2)` instance (`n = 2`, `b = 1`, `σ_b = 1`, `m = 1`, `x₀ ≠ x* = 0`)
   built via `exists_isAdaBpsgRestartAssump_of_isCompact_dom` and
   `samplingSecondMoment_innerProductSpace`, instantiating `theorem_2_restarted_linear_rate`,
   `theorem_2_bregman_bound`, and `theorem_2_sq_norm_bound` for every `τ : ℕ`.

## Main declarations

- Logistic regression: `logisticCurvatureWeight`, `logisticComp`, `logisticCurvatureWeight_pos`,
  `logisticCurvatureWeight_le_quarter`, `contDiff_logisticComp`, `hasFDerivAt_logisticComp`,
  `fderiv_fderiv_logisticComp_apply`, `strongConvexOn_logisticComp`, `isSmoothWrt_logisticComp`,
  `lipschitz_fderiv_logisticComp`, `self_bound_logisticComp`, `logisticFiniteSumHessian`,
  `fderiv_fderiv_finiteSumObj_logisticComp`.
- Sparse NMF: `nmfQuarticKernel`, `nmfQuarticKernel_eq_quarticKernel`, `contDiff_nmfQuarticKernel`,
  `strongConvexOn_nmfQuarticKernel`, `isDGF_nmfQuarticKernel`, `nmf_rescaling_mul_eq`,
  `nmfObj`, `IsSparseNmfFeasible`, `nmfFactorToEuclidean`, `not_bddAbove_nmfSublevel`,
  `isCompact_sparseNmfBoxSet`.
- Euclidean Theorem 2 witness: `isDGF_half_norm_sq`, `euclidWitnessDomain`, `euclidWitnessReg`,
  `euclidWitnessObj`, `euclidWitnessStart`, `euclidWitness_restartAssump`,
  `euclidWitness_isAdaBpsgConvex`, `euclidWitness_rqg`, `euclidWitness_theorem_2`.

## Source correspondence

- `sections/02_algorithm.tex` (lines 20–29) and `sections/04_experiment.tex` (lines 5–12):
  regularized logistic regression component, curvature weight `p_i(x)`, and Hessian `H_k`.
- `sections/04_experiment.tex` (lines 142–167) and `sections/03_theory.tex` (line 93):
  sparse NMF objective, quartic Bregman kernel `ψ`, rescaling invariance `(tU, t⁻¹V)`, unbounded
  sublevel sets, and box-constrained compactness.
- `sections/03_theory.tex` (, lines 93, 155–185): compact-`dom h` sufficiency and
  restarted linear convergence, Bregman bound, and squared-norm bound.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_12009

open Set Filter Topology
open scoped BigOperators InnerProductSpace Gradient

/-! ### §2.2 & §4.1 Regularized binary classification (logistic regression) -/

section LogisticRegression

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Sample-dependent logistic curvature weight
`p_i(x) = exp(-b ⟪a, x⟫) / (1 + exp(-b ⟪a, x⟫))^2` (`sections/02_algorithm.tex:27`). -/
def logisticCurvatureWeight (a : H) (b : ℝ) (x : H) : ℝ :=
  let t := Real.exp (-b * ⟪a, x⟫_ℝ)
  t / (1 + t) ^ 2

/-- Definitional unfolding of `logisticCurvatureWeight`. -/
theorem logisticCurvatureWeight_def (a : H) (b : ℝ) (x : H) :
    logisticCurvatureWeight a b x =
      Real.exp (-b * ⟪a, x⟫_ℝ) / (1 + Real.exp (-b * ⟪a, x⟫_ℝ)) ^ 2 :=
  (rfl)

/-- Regularized logistic loss component
`f_i(x) = log(1 + exp(-b ⟪a, x⟫)) + (lam / 2) * ‖x‖^2`
(`sections/02_algorithm.tex:21`, `sections/04_experiment.tex:8`). -/
def logisticComp (a : H) (b lam : ℝ) (x : H) : ℝ :=
  Real.log (1 + Real.exp (-b * ⟪a, x⟫_ℝ)) + (lam / 2) * ‖x‖ ^ 2

/-- Definitional unfolding of `logisticComp`. -/
theorem logisticComp_def (a : H) (b lam : ℝ) (x : H) :
    logisticComp a b lam x =
      Real.log (1 + Real.exp (-b * ⟪a, x⟫_ℝ)) + (lam / 2) * ‖x‖ ^ 2 :=
  (rfl)

/-- Positivity `0 < logisticCurvatureWeight a b x` (`sections/02_algorithm.tex:27`). -/
theorem logisticCurvatureWeight_pos (a : H) (b : ℝ) (x : H) :
    0 < logisticCurvatureWeight a b x := by
  rw [logisticCurvatureWeight_def]
  exact div_pos (Real.exp_pos (-b * ⟪a, x⟫_ℝ))
    (sq_pos_of_pos (add_pos zero_lt_one (Real.exp_pos (-b * ⟪a, x⟫_ℝ))))

/-- Universal curvature-weight bound `logisticCurvatureWeight a b x ≤ 1 / 4`. -/
theorem logisticCurvatureWeight_le_quarter (a : H) (b : ℝ) (x : H) :
    logisticCurvatureWeight a b x ≤ 1 / 4 := by
  rw [logisticCurvatureWeight_def]
  set t : ℝ := Real.exp (-b * ⟪a, x⟫_ℝ)
  have ht_pos : 0 < t := Real.exp_pos _
  have hden : 0 < (1 + t) ^ 2 := sq_pos_of_pos (add_pos zero_lt_one ht_pos)
  have hsq : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
  rw [div_le_div_iff₀ hden (by norm_num)]
  linarith

/-- Smoothness `ContDiff ℝ ⊤` of `logisticComp a b lam`. -/
theorem contDiff_logisticComp (a : H) (b lam : ℝ) :
    ContDiff ℝ ⊤ (logisticComp a b lam) := by
  have hfun : logisticComp a b lam =
      fun x : H ↦ Real.log (1 + Real.exp (-b * (innerSL ℝ a) x)) + (lam / 2) * ‖x‖ ^ 2 := by
    ext x
    simp only [logisticComp_def, innerSL_apply_apply]
  rw [hfun]
  have hlin : ContDiff ℝ ⊤ (fun x : H ↦ -b * (innerSL ℝ a) x) :=
    contDiff_const.mul (innerSL ℝ a).contDiff
  have hexp : ContDiff ℝ ⊤ (fun x : H ↦ 1 + Real.exp (-b * (innerSL ℝ a) x)) :=
    contDiff_const.add hlin.exp
  have hne : ∀ x : H, 1 + Real.exp (-b * (innerSL ℝ a) x) ≠ 0 := fun x ↦
    (add_pos zero_lt_one (Real.exp_pos _)).ne'
  exact (hexp.log hne).add (contDiff_const.mul (contDiff_norm_sq ℝ))

/-- `ContDiffOn ℝ 2` regularity of `logisticComp a b lam` on `Set.univ`. -/
theorem contDiffOn_logisticComp_two (a : H) (b lam : ℝ) :
    ContDiffOn ℝ 2 (logisticComp a b lam) Set.univ :=
  ((contDiff_logisticComp a b lam).of_le le_top).contDiffOn

/-- Equivalent gradient-coefficient identity
`-b / (1 + exp(u)) = -b * (exp(-u) / (1 + exp(-u)))`. -/
private lemma neg_div_one_add_exp_eq (b u : ℝ) :
    -b / (1 + Real.exp u) = -b * (Real.exp (-u) / (1 + Real.exp (-u))) := by
  have hexp : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  have h1 : 1 + Real.exp u ≠ 0 := (add_pos zero_lt_one (Real.exp_pos u)).ne'
  have h2 : 1 + Real.exp (-u) ≠ 0 := (add_pos zero_lt_one (Real.exp_pos (-u))).ne'
  rw [Real.exp_neg]
  field_simp [hexp, h1, h2]
  ring

/-- Equivalent curvature-weight identity `exp(u) / (1 + exp(u))^2 = exp(-u) / (1 + exp(-u))^2`. -/
private lemma exp_div_sq_eq_neg (u : ℝ) :
    Real.exp u / (1 + Real.exp u) ^ 2 = Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 := by
  have hexp : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  have h1 : 1 + Real.exp u ≠ 0 := (add_pos zero_lt_one (Real.exp_pos u)).ne'
  have h2 : 1 + Real.exp (-u) ≠ 0 := (add_pos zero_lt_one (Real.exp_pos (-u))).ne'
  rw [Real.exp_neg]
  field_simp [hexp, h1, h2]
  ring

/-- Fréchet derivative `HasFDerivAt` of `logisticComp a b lam` at `x`:
`∇f_i(x) = (-b / (1 + exp(b ⟪a, x⟫))) • a + lam • x`. -/
theorem hasFDerivAt_logisticComp (a : H) (b lam : ℝ) (x : H) :
    HasFDerivAt (logisticComp a b lam)
      (innerSL ℝ ((-b / (1 + Real.exp (b * ⟪a, x⟫_ℝ))) • a + lam • x)) x := by
  have hlin : HasFDerivAt (fun z : H ↦ -b * ⟪a, z⟫_ℝ) ((-b) • innerSL ℝ a) x :=
    (innerSL ℝ a).hasFDerivAt.const_mul (-b)
  have hexp1 : HasFDerivAt (fun z : H ↦ 1 + Real.exp (-b * ⟪a, z⟫_ℝ))
      (Real.exp (-b * ⟪a, x⟫_ℝ) • ((-b) • innerSL ℝ a)) x :=
    hlin.exp.const_add 1
  have hlog : HasFDerivAt (fun z : H ↦ Real.log (1 + Real.exp (-b * ⟪a, z⟫_ℝ)))
      ((1 + Real.exp (-b * ⟪a, x⟫_ℝ))⁻¹ •
        (Real.exp (-b * ⟪a, x⟫_ℝ) • ((-b) • innerSL ℝ a))) x :=
    hexp1.log (add_pos zero_lt_one (Real.exp_pos _)).ne'
  have hquad : HasFDerivAt (fun z : H ↦ (lam / 2) * ‖z‖ ^ 2)
      ((lam / 2) • ((2 : ℕ) • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (lam / 2)
  have hsum : HasFDerivAt (logisticComp a b lam)
      ((1 + Real.exp (-b * ⟪a, x⟫_ℝ))⁻¹ •
          (Real.exp (-b * ⟪a, x⟫_ℝ) • ((-b) • innerSL ℝ a)) +
        (lam / 2) • ((2 : ℕ) • innerSL ℝ x)) x :=
    hlog.add hquad
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, nsmul_eq_mul, innerSL_apply_apply, inner_add_left,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  have hcoef := neg_div_one_add_exp_eq b (b * ⟪a, x⟫_ℝ)
  rw [show -(b * ⟪a, x⟫_ℝ) = -b * ⟪a, x⟫_ℝ by ring] at hcoef
  rw [hcoef]
  ring

/-- Equivalent Fréchet derivative formula for `logisticComp a b lam` in terms of
`exp(-b ⟪a, x⟫)`: `∇f_i(x) = (-b * (exp(-b ⟪a, x⟫) / (1 + exp(-b ⟪a, x⟫)))) • a + lam • x`. -/
theorem hasFDerivAt_logisticComp_exp_neg (a : H) (b lam : ℝ) (x : H) :
    HasFDerivAt (logisticComp a b lam)
      (innerSL ℝ
        ((-b * (Real.exp (-b * ⟪a, x⟫_ℝ) / (1 + Real.exp (-b * ⟪a, x⟫_ℝ)))) • a + lam • x))
      x := by
  have h := hasFDerivAt_logisticComp a b lam x
  have hcoef := neg_div_one_add_exp_eq b (b * ⟪a, x⟫_ℝ)
  rw [show -(b * ⟪a, x⟫_ℝ) = -b * ⟪a, x⟫_ℝ by ring] at hcoef
  rwa [hcoef] at h

/-- Exact formula for `fderiv ℝ (logisticComp a b lam) x`. -/
theorem fderiv_logisticComp (a : H) (b lam : ℝ) (x : H) :
    fderiv ℝ (logisticComp a b lam) x =
      innerSL ℝ ((-b / (1 + Real.exp (b * ⟪a, x⟫_ℝ))) • a + lam • x) :=
  (hasFDerivAt_logisticComp a b lam x).fderiv

/-- Gradient `∇ (logisticComp a b lam) x` in a complete inner product space. -/
theorem hasGradientAt_logisticComp [CompleteSpace H] (a : H) (b lam : ℝ) (x : H) :
    HasGradientAt (logisticComp a b lam)
      ((-b / (1 + Real.exp (b * ⟪a, x⟫_ℝ))) • a + lam • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_logisticComp a b lam x using 1
  ext v
  simp

/-- Exact gradient formula `∇ (logisticComp a b lam) x` in a complete inner product space. -/
theorem gradient_logisticComp [CompleteSpace H] (a : H) (b lam : ℝ) (x : H) :
    ∇ (logisticComp a b lam) x = (-b / (1 + Real.exp (b * ⟪a, x⟫_ℝ))) • a + lam • x :=
  (hasGradientAt_logisticComp a b lam x).gradient

/-- Pointwise logistic Hessian linear operator
`u ↦ (b^2 * p_i(x) * ⟪a, u⟫) • a + lam • u` (`sections/02_algorithm.tex:25`). -/
def logisticHessianOp (a : H) (b lam : ℝ) (x : H) : H →L[ℝ] H :=
  (b ^ 2 * logisticCurvatureWeight a b x) • ((innerSL ℝ a).smulRight a) +
    lam • ContinuousLinearMap.id ℝ H

/-- Definitional unfolding of `logisticHessianOp`. -/
theorem logisticHessianOp_def (a : H) (b lam : ℝ) (x : H) :
    logisticHessianOp a b lam x =
      (b ^ 2 * logisticCurvatureWeight a b x) • ((innerSL ℝ a).smulRight a) +
        lam • ContinuousLinearMap.id ℝ H :=
  (rfl)

@[simp]
theorem logisticHessianOp_apply (a : H) (b lam : ℝ) (x u : H) :
    logisticHessianOp a b lam x u =
      ((b ^ 2 * logisticCurvatureWeight a b x) * ⟪a, u⟫_ℝ) • a + lam • u := by
  simp [logisticHessianOp_def, smul_smul]

private lemma hasFDerivAt_logisticGradVec (a : H) (b lam : ℝ) (x : H) :
    HasFDerivAt (fun z : H ↦ (-b / (1 + Real.exp (b * ⟪a, z⟫_ℝ))) • a + lam • z)
      (logisticHessianOp a b lam x) x := by
  let s : ℝ := ⟪a, x⟫_ℝ
  have h1 : HasDerivAt (fun r : ℝ ↦ 1 + Real.exp (b * r)) (Real.exp (b * s) * b) s := by
    have hmul : HasDerivAt (fun r : ℝ ↦ b * r) b s := by
      simpa using (hasDerivAt_id s).const_mul b
    exact hmul.exp.const_add 1
  have hden : 1 + Real.exp (b * s) ≠ 0 := (add_pos zero_lt_one (Real.exp_pos _)).ne'
  have hdiv : HasDerivAt (fun r : ℝ ↦ -b / (1 + Real.exp (b * r)))
      (b ^ 2 * logisticCurvatureWeight a b x) s := by
    have hq := (hasDerivAt_const s (-b)).div h1 hden
    refine hq.congr_deriv ?_
    have hexp_eq : Real.exp (b * s) / (1 + Real.exp (b * s)) ^ 2 =
        logisticCurvatureWeight a b x := by
      rw [logisticCurvatureWeight_def]
      simpa [s, neg_mul] using exp_div_sq_eq_neg (b * s)
    rw [← hexp_eq]
    ring
  have hscalar : HasFDerivAt (fun z : H ↦ -b / (1 + Real.exp (b * ⟪a, z⟫_ℝ)))
      ((b ^ 2 * logisticCurvatureWeight a b x) • innerSL ℝ a) x := by
    refine (hdiv.comp_hasFDerivAt x (innerSL ℝ a).hasFDerivAt).congr_fderiv ?_
    ext u
    simp
  have hvec1 := hscalar.smul_const a
  have hvec2 : HasFDerivAt (fun z : H ↦ lam • z) (lam • ContinuousLinearMap.id ℝ H) x :=
    (ContinuousLinearMap.id ℝ H).hasFDerivAt.const_smul lam
  refine (hvec1.add hvec2).congr_fderiv ?_
  ext u
  simp [logisticHessianOp_apply]

/-- Second Fréchet derivative `HasFDerivAt (fderiv ℝ (logisticComp a b lam)) ... x`. -/
theorem hasFDerivAt_fderiv_logisticComp (a : H) (b lam : ℝ) (x : H) :
    HasFDerivAt (fderiv ℝ (logisticComp a b lam))
      ((innerSL ℝ : H →L[ℝ] StrongDual ℝ H).comp (logisticHessianOp a b lam x)) x := by
  have hfun : fderiv ℝ (logisticComp a b lam) =
      fun z : H ↦ innerSL ℝ ((-b / (1 + Real.exp (b * ⟪a, z⟫_ℝ))) • a + lam • z) :=
    funext (fderiv_logisticComp a b lam)
  rw [hfun]
  exact (innerSL ℝ : H →L[ℝ] StrongDual ℝ H).hasFDerivAt.comp x
    (hasFDerivAt_logisticGradVec a b lam x)

/-- **Exact logistic Hessian formula** (`sections/02_algorithm.tex:24-28`):
`fderiv ℝ (fderiv ℝ (logisticComp a b lam)) x u v` equals
`(b^2 * p_i(x)) * ⟪a, u⟫ * ⟪a, v⟫ + lam * ⟪u, v⟫`. -/
theorem fderiv_fderiv_logisticComp_apply (a : H) (b lam : ℝ) (x u v : H) :
    fderiv ℝ (fderiv ℝ (logisticComp a b lam)) x u v =
      (b ^ 2 * logisticCurvatureWeight a b x) * ⟪a, u⟫_ℝ * ⟪a, v⟫_ℝ + lam * ⟪u, v⟫_ℝ := by
  rw [(hasFDerivAt_fderiv_logisticComp a b lam x).fderiv, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, logisticHessianOp_apply, inner_add_left, inner_smul_left,
    inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]

/-- **Label `b ∈ {-1, 1}` specialization of the logistic Hessian**
(`sections/02_algorithm.tex:25-27`):
`fderiv ℝ (fderiv ℝ (logisticComp a b lam)) x u v = p_i(x) * ⟪a, u⟫ * ⟪a, v⟫ + lam * ⟪u, v⟫`. -/
theorem fderiv_fderiv_logisticComp_apply_of_label (a : H) {b : ℝ} (hb : b = 1 ∨ b = -1)
    (lam : ℝ) (x u v : H) :
    fderiv ℝ (fderiv ℝ (logisticComp a b lam)) x u v =
      logisticCurvatureWeight a b x * ⟪a, u⟫_ℝ * ⟪a, v⟫_ℝ + lam * ⟪u, v⟫_ℝ := by
  have hb2 : b ^ 2 = 1 := by
    rcases hb with rfl | rfl <;> norm_num
  rw [fderiv_fderiv_logisticComp_apply, hb2, one_mul]

/-- Strong convexity of `logisticComp a b lam` with modulus `lam` on `Set.univ`. -/
theorem strongConvexOn_logisticComp (a : H) (b lam : ℝ) :
    StrongConvexOn (Set.univ : Set H) lam (logisticComp a b lam) := by
  rw [← TauCeti.isStronglyConvexWrt_norm_iff]
  refine TauCeti.isStronglyConvexWrt_of_le_second_fderiv convex_univ
    (fun c v ↦ by rw [norm_smul, Real.norm_eq_abs])
    (fun z _ ↦ (hasFDerivAt_logisticComp a b lam z).differentiableAt.hasFDerivAt)
    (fun z _ ↦ hasFDerivAt_fderiv_logisticComp a b lam z) fun z _ v ↦ ?_
  rw [← (hasFDerivAt_fderiv_logisticComp a b lam z).fderiv, fderiv_fderiv_logisticComp_apply,
    real_inner_self_eq_norm_sq]
  have hcurv : 0 ≤ (b ^ 2 * logisticCurvatureWeight a b z) * ⟪a, v⟫_ℝ * ⟪a, v⟫_ℝ := by
    have hp : 0 < logisticCurvatureWeight a b z := logisticCurvatureWeight_pos a b z
    have hsq : 0 ≤ ⟪a, v⟫_ℝ * ⟪a, v⟫_ℝ := mul_self_nonneg _
    rw [mul_assoc]
    exact mul_nonneg (mul_nonneg (sq_nonneg b) hp.le) hsq
  linarith

/-- Convexity of `logisticComp a b lam` on `Set.univ` when `0 ≤ lam`. -/
theorem convexOn_logisticComp (a : H) (b : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ (Set.univ : Set H) (logisticComp a b lam) :=
  strongConvexOn_zero.mp ((strongConvexOn_logisticComp a b lam).mono hlam)

/-- Smoothness of `logisticComp a b lam` wrt `norm` with constant `b^2 * ‖a‖^2 / 4 + lam`. -/
theorem isSmoothWrt_logisticComp (a : H) (b lam : ℝ) :
    TauCeti.IsSmoothWrt (Set.univ : Set H) norm (b ^ 2 * ‖a‖ ^ 2 / 4 + lam)
      (logisticComp a b lam) := by
  refine TauCeti.isSmoothWrt_of_second_fderiv_le convex_univ
    (fun z _ ↦ (hasFDerivAt_logisticComp a b lam z).differentiableAt.hasFDerivAt)
    (fun z _ ↦ hasFDerivAt_fderiv_logisticComp a b lam z) fun z _ v ↦ ?_
  rw [← (hasFDerivAt_fderiv_logisticComp a b lam z).fderiv, fderiv_fderiv_logisticComp_apply,
    real_inner_self_eq_norm_sq]
  have hcs : ⟪a, v⟫_ℝ * ⟪a, v⟫_ℝ ≤ ‖a‖ ^ 2 * ‖v‖ ^ 2 := by
    have h := abs_real_inner_le_norm a v
    have hsq : |⟪a, v⟫_ℝ| ^ 2 ≤ (‖a‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hsq
    linarith [show ⟪a, v⟫_ℝ ^ 2 = ⟪a, v⟫_ℝ * ⟪a, v⟫_ℝ by ring,
      show (‖a‖ * ‖v‖) ^ 2 = ‖a‖ ^ 2 * ‖v‖ ^ 2 by ring]
  have hcurv : b ^ 2 * logisticCurvatureWeight a b z ≤ b ^ 2 / 4 := by
    have hle := logisticCurvatureWeight_le_quarter a b z
    nlinarith [sq_nonneg b]
  have hprod : (b ^ 2 * logisticCurvatureWeight a b z) * (⟪a, v⟫_ℝ * ⟪a, v⟫_ℝ) ≤
      (b ^ 2 / 4) * (‖a‖ ^ 2 * ‖v‖ ^ 2) :=
    mul_le_mul hcurv hcs (mul_self_nonneg _) (by positivity)
  linarith

section LogisticComplete

variable [CompleteSpace H]

private lemma norm_fderiv_logisticComp_sub (a : H) (b lam : ℝ) (x y : H) :
    ‖fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y‖ =
      ‖∇ (logisticComp a b lam) x - ∇ (logisticComp a b lam) y‖ := by
  rw [fderiv_logisticComp, fderiv_logisticComp, gradient_logisticComp, gradient_logisticComp]
  have heq : innerSL ℝ ((-b / (1 + Real.exp (b * ⟪a, x⟫_ℝ))) • a + lam • x) -
      innerSL ℝ ((-b / (1 + Real.exp (b * ⟪a, y⟫_ℝ))) • a + lam • y) =
      innerSL ℝ (((-b / (1 + Real.exp (b * ⟪a, x⟫_ℝ))) • a + lam • x) -
        ((-b / (1 + Real.exp (b * ⟪a, y⟫_ℝ))) • a + lam • y)) := by
    ext v
    simp
  rw [heq]
  exact (InnerProductSpace.toDual ℝ H).norm_map _

/-- Convex self-bounding inequality for `logisticComp a b lam` on `Set.univ`
(`sections/03_theory.tex:83-89`, Assumption 1 Item 6) with constant
`M_i = b^2 * ‖a‖^2 / 4 + lam`. -/
theorem self_bound_logisticComp (a : H) (b : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (x y : H) :
    ‖fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y‖ ^ 2 ≤
      2 * (b ^ 2 * ‖a‖ ^ 2 / 4 + lam) *
        (logisticComp a b lam x - logisticComp a b lam y -
          fderiv ℝ (logisticComp a b lam) y (x - y)) := by
  let M : ℝ := b ^ 2 * ‖a‖ ^ 2 / 4 + lam
  have hM_def : M = b ^ 2 * ‖a‖ ^ 2 / 4 + lam := rfl
  have hM_nn : 0 ≤ M := by positivity
  by_cases hM0 : M = 0
  · rw [hM_def] at hM0
    have hlam0 : lam = 0 := by
      have h1 : 0 ≤ b ^ 2 * ‖a‖ ^ 2 / 4 := by positivity
      linarith
    have hba : b = 0 ∨ a = 0 := by
      have h1 : b ^ 2 * ‖a‖ ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp h1 with hb0 | ha0
      · exact Or.inl (sq_eq_zero_iff.mp hb0)
      · exact Or.inr (norm_eq_zero.mp (sq_eq_zero_iff.mp ha0))
    have hfd0 : ∀ z : H, fderiv ℝ (logisticComp a b lam) z = 0 := fun z ↦ by
      rw [fderiv_logisticComp]
      rcases hba with rfl | rfl <;> simp [hlam0]
    have hconst : logisticComp a b lam x = logisticComp a b lam y := by
      rcases hba with rfl | rfl <;> simp [logisticComp_def, hlam0]
    simp [hfd0 x, hfd0 y, hconst]
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    have hco := TauCeti.dual_norm_gradient_sub_sq_le_two_mul_bregman
      (p := norm) (q := norm) TauCeti.isDualNormPair_norm hM_pos
      (convexOn_logisticComp a b hlam) (isSmoothWrt_logisticComp a b lam) x y
    rw [← norm_fderiv_logisticComp_sub, bregmanDivergence_def] at hco
    exact hco

/-- Global Lipschitz gradient bound for `logisticComp a b lam` on `Set.univ`
(`sections/03_theory.tex:78-82`) with constant `M_i = b^2 * ‖a‖^2 / 4 + lam`. -/
theorem lipschitz_fderiv_logisticComp (a : H) (b : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (x y : H) :
    ‖fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y‖ ≤
      (b ^ 2 * ‖a‖ ^ 2 / 4 + lam) * ‖x - y‖ := by
  let M : ℝ := b ^ 2 * ‖a‖ ^ 2 / 4 + lam
  have hM_nn : 0 ≤ M := by positivity
  by_cases hnorm0 : ‖fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y‖ = 0
  · rw [hnorm0]
    exact mul_nonneg hM_nn (norm_nonneg _)
  · have hnorm_pos :
        0 < ‖fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm0)
    have h1 : ‖fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y‖ ^ 2 ≤
        2 * M * (logisticComp a b lam x - logisticComp a b lam y -
          fderiv ℝ (logisticComp a b lam) y (x - y)) :=
      self_bound_logisticComp a b hlam x y
    have h2 : ‖fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y‖ ^ 2 ≤
        2 * M * (logisticComp a b lam y - logisticComp a b lam x -
          fderiv ℝ (logisticComp a b lam) x (y - x)) := by
      simpa only [norm_sub_rev] using self_bound_logisticComp a b hlam y x
    have hsymm := bregmanDivergence_add_symm (logisticComp a b lam) x y
    rw [bregmanDivergence_def, bregmanDivergence_def] at hsymm
    have hpair : (fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y) (x - y) ≤
        ‖fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y‖ * ‖x - y‖ :=
      (le_abs_self _).trans ((fderiv ℝ (logisticComp a b lam) x -
        fderiv ℝ (logisticComp a b lam) y).le_opNorm (x - y))
    have hsq :
        ‖fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y‖ ^ 2 ≤
          M * (‖fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y‖ *
            ‖x - y‖) := by
      have hsum_le :
          2 * ‖fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y‖ ^ 2 ≤
            2 * M * (fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y)
              (x - y) := by
        rw [← hsymm, mul_add]
        linarith
      have hMpair := mul_le_mul_of_nonneg_left hpair (by positivity : 0 ≤ 2 * M)
      linarith
    have hsq' :
        ‖fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y‖ *
            ‖fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y‖ ≤
          (M * ‖x - y‖) *
            ‖fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y‖ := by
      linarith [show ‖fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y‖ ^ 2 =
        ‖fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y‖ *
          ‖fderiv ℝ (logisticComp a b lam) x - fderiv ℝ (logisticComp a b lam) y‖ by ring]
    exact le_of_mul_le_mul_right hsq' hnorm_pos

end LogisticComplete

/-- Finite-sum logistic regression Hessian bilinear form `H_k` (`sections/02_algorithm.tex:25`):
`(1 / n) * ∑ i, p_i(x) ⟪a_i, u⟫ ⟪a_i, v⟫ + lam * ⟪u, v⟫`. -/
def logisticFiniteSumHessian {n : ℕ} (a : Fin n → H) (b : Fin n → ℝ) (lam : ℝ)
    (x u v : H) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, logisticCurvatureWeight (a i) (b i) x * ⟪a i, u⟫_ℝ * ⟪a i, v⟫_ℝ +
    lam * ⟪u, v⟫_ℝ

/-- Definitional unfolding of `logisticFiniteSumHessian`. -/
theorem logisticFiniteSumHessian_def {n : ℕ} (a : Fin n → H) (b : Fin n → ℝ) (lam : ℝ)
    (x u v : H) :
    logisticFiniteSumHessian a b lam x u v =
      (n : ℝ)⁻¹ * ∑ i : Fin n, logisticCurvatureWeight (a i) (b i) x * ⟪a i, u⟫_ℝ * ⟪a i, v⟫_ℝ +
        lam * ⟪u, v⟫_ℝ :=
  (rfl)

/-- **Exact finite-sum logistic Hessian identity (`sections/02_algorithm.tex:25`)**: when `0 < n`
and `b i ∈ {-1, 1}` for all `i`, the second Fréchet derivative of `finiteSumObj` of
`logisticComp` equals `logisticFiniteSumHessian`. -/
theorem fderiv_fderiv_finiteSumObj_logisticComp {n : ℕ} (hn : 0 < n) (a : Fin n → H)
    {b : Fin n → ℝ} (hb : ∀ i : Fin n, b i = 1 ∨ b i = -1) (lam : ℝ) (x u v : H) :
    fderiv ℝ (fderiv ℝ (finiteSumObj (fun i ↦ logisticComp (a i) (b i) lam))) x u v =
      logisticFiniteSumHessian a b lam x u v := by
  let f : Fin n → H → ℝ := fun i ↦ logisticComp (a i) (b i) lam
  have hdiff : ∀ z : H, ∀ i : Fin n, DifferentiableAt ℝ (f i) z := fun z i ↦
    (hasFDerivAt_logisticComp (a i) (b i) lam z).differentiableAt
  have hfirst : fderiv ℝ (finiteSumObj f) =
      fun z : H ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, fderiv ℝ (f i) z := by
    ext z w
    rw [fderiv_finiteSumObj (hdiff z), finiteSumGrad_def]
  have hsecond : HasFDerivAt (fun z : H ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, fderiv ℝ (f i) z)
      ((n : ℝ)⁻¹ • ∑ i : Fin n,
        (innerSL ℝ : H →L[ℝ] StrongDual ℝ H).comp (logisticHessianOp (a i) (b i) lam x)) x :=
    (HasFDerivAt.fun_sum fun i _ ↦
      hasFDerivAt_fderiv_logisticComp (a i) (b i) lam x).const_smul (n : ℝ)⁻¹
  rw [hfirst, hsecond.fderiv]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, logisticHessianOp_apply,
    inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  have hsum :
      (∑ i : Fin n,
        (((b i ^ 2 * logisticCurvatureWeight (a i) (b i) x) * ⟪a i, u⟫_ℝ) * ⟪a i, v⟫_ℝ +
          lam * ⟪u, v⟫_ℝ)) =
      (∑ i : Fin n, logisticCurvatureWeight (a i) (b i) x * ⟪a i, u⟫_ℝ * ⟪a i, v⟫_ℝ) +
        (n : ℝ) * (lam * ⟪u, v⟫_ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hb2 : b i ^ 2 = 1 := by
      rcases hb i with hi | hi <;> simp [hi]
    rw [hb2, one_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hsum, mul_add, logisticFiniteSumHessian_def]
  field_simp [hn0]

end LogisticRegression

/-! ### §4.4 Sparse nonnegative matrix factorization quartic kernel & rescaling symmetry -/

section SparseNmf

section NmfKernel

variable {H : Type*} [NormedAddCommGroup H]

/-- Sparse NMF quartic Bregman kernel
`ψ(z) = 3 * (‖z‖^2 / 2)^2 + matFrob * (‖z‖^2 / 2)` (`sections/04_experiment.tex:158-165`),
with `matFrob = ‖M‖_F` and `z = (U, V)` in product Frobenius Hilbert space. -/
def nmfQuarticKernel (matFrob : ℝ) (z : H) : ℝ :=
  3 * ((‖z‖ ^ 2 / 2) ^ 2) + matFrob * (‖z‖ ^ 2 / 2)

/-- Definitional unfolding of `nmfQuarticKernel`. -/
theorem nmfQuarticKernel_def (matFrob : ℝ) (z : H) :
    nmfQuarticKernel matFrob z = 3 * ((‖z‖ ^ 2 / 2) ^ 2) + matFrob * (‖z‖ ^ 2 / 2) :=
  (rfl)

/-- Identity connecting `nmfQuarticKernel` to `Optimization.quarticKernel`:
`nmfQuarticKernel matFrob z = 3 * Optimization.quarticKernel z + ((matFrob - 3) / 2) * ‖z‖^2`. -/
theorem nmfQuarticKernel_eq_quarticKernel (matFrob : ℝ) (z : H) :
    nmfQuarticKernel matFrob z =
      3 * Optimization.quarticKernel z + ((matFrob - 3) / 2) * ‖z‖ ^ 2 := by
  rw [nmfQuarticKernel_def, Optimization.quarticKernel_def]
  ring

variable [InnerProductSpace ℝ H]

/-- Smoothness `ContDiff ℝ ⊤` of `nmfQuarticKernel matFrob`. -/
theorem contDiff_nmfQuarticKernel (matFrob : ℝ) :
    ContDiff ℝ ⊤ (nmfQuarticKernel matFrob : H → ℝ) := by
  have hfun : (nmfQuarticKernel matFrob : H → ℝ) =
      fun z ↦ 3 * ((‖z‖ ^ 2 / 2) ^ 2) + matFrob * (‖z‖ ^ 2 / 2) :=
    funext (nmfQuarticKernel_def matFrob)
  rw [hfun]
  have hhalf : ContDiff ℝ ⊤ (fun z : H ↦ ‖z‖ ^ 2 / 2) :=
    (contDiff_norm_sq ℝ).div_const 2
  exact (contDiff_const.mul (hhalf.pow 2)).add (contDiff_const.mul hhalf)

/-- Strong convexity of `nmfQuarticKernel matFrob` with modulus `matFrob` on `Set.univ` whenever
`0 ≤ matFrob` (`sections/04_experiment.tex:158-166`). -/
theorem strongConvexOn_nmfQuarticKernel {matFrob : ℝ} (hmat : 0 ≤ matFrob) :
    StrongConvexOn (Set.univ : Set H) matFrob (nmfQuarticKernel matFrob) := by
  have hhalf_conv : ConvexOn ℝ (Set.univ : Set H) (fun z : H ↦ ‖z‖ ^ 2 / 2) := by
    have h1 := strongConvexOn_zero.mp ((Optimization.strongConvexOn_half_norm_sq
      (H := H) convex_univ).mono zero_le_one)
    have hfun : (fun z : H ↦ ‖z‖ ^ 2 / 2) = fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
      ext z
      ring
    rw [hfun]
    exact h1
  have hsq_conv : ConvexOn ℝ (Set.univ : Set H) (fun z : H ↦ 3 * ((‖z‖ ^ 2 / 2) ^ 2)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hx_nn : 0 ≤ ‖x‖ ^ 2 / 2 := by positivity
    have hy_nn : 0 ≤ ‖y‖ ^ 2 / 2 := by positivity
    have hcomb_nn : 0 ≤ ‖a • x + b • y‖ ^ 2 / 2 := by positivity
    have hle : ‖a • x + b • y‖ ^ 2 / 2 ≤ a * (‖x‖ ^ 2 / 2) + b * (‖y‖ ^ 2 / 2) := by
      simpa only [smul_eq_mul] using hhalf_conv.2 (mem_univ x) (mem_univ y) ha hb hab
    have hsq_le : (‖a • x + b • y‖ ^ 2 / 2) ^ 2 ≤
        (a * (‖x‖ ^ 2 / 2) + b * (‖y‖ ^ 2 / 2)) ^ 2 :=
      pow_le_pow_left₀ hcomb_nn hle 2
    have hconv_id :
        a * (‖x‖ ^ 2 / 2) ^ 2 + b * (‖y‖ ^ 2 / 2) ^ 2 -
          (a * (‖x‖ ^ 2 / 2) + b * (‖y‖ ^ 2 / 2)) ^ 2 =
          a * b * (‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2) ^ 2 := by
      have ha1 : 1 - a = b := by linarith
      have hb1 : 1 - b = a := by linarith
      calc a * (‖x‖ ^ 2 / 2) ^ 2 + b * (‖y‖ ^ 2 / 2) ^ 2 -
            (a * (‖x‖ ^ 2 / 2) + b * (‖y‖ ^ 2 / 2)) ^ 2
          = a * (1 - a) * (‖x‖ ^ 2 / 2) ^ 2 + b * (1 - b) * (‖y‖ ^ 2 / 2) ^ 2 -
              2 * a * b * (‖x‖ ^ 2 / 2) * (‖y‖ ^ 2 / 2) := by ring
        _ = a * b * (‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2) ^ 2 := by rw [ha1, hb1]; ring
    have hquad_nn : 0 ≤ a * b * (‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2) ^ 2 := by positivity
    nlinarith
  have hsc0 : TauCeti.IsStronglyConvexWrt (Set.univ : Set H) norm 0
      (fun z : H ↦ 3 * ((‖z‖ ^ 2 / 2) ^ 2)) :=
    TauCeti.isStronglyConvexWrt_zero_iff.mpr hsq_conv
  have hsc_half : TauCeti.IsStronglyConvexWrt (Set.univ : Set H) norm 1
      (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
    TauCeti.isStronglyConvexWrt_norm_iff.mpr (Optimization.strongConvexOn_half_norm_sq convex_univ)
  have hsc_quad : TauCeti.IsStronglyConvexWrt (Set.univ : Set H) norm matFrob
      (fun z : H ↦ matFrob * (‖z‖ ^ 2 / 2)) := by
    have hfun : (fun z : H ↦ matFrob * (‖z‖ ^ 2 / 2)) =
        fun z : H ↦ matFrob * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
      ext z
      ring
    rw [hfun]
    simpa only [mul_one] using hsc_half.const_mul hmat
  have hadd := hsc0.add hsc_quad
  rw [zero_add] at hadd
  exact TauCeti.isStronglyConvexWrt_norm_iff.mp hadd

/-- For `1 ≤ matFrob`, `nmfQuarticKernel matFrob` is a global distance-generating function
(`IsDGF`) on `H`. -/
theorem isDGF_nmfQuarticKernel {matFrob : ℝ} (hmat : 1 ≤ matFrob) :
    IsDGF (nmfQuarticKernel matFrob : H → ℝ) := by
  rw [isDGF_iff]
  refine ⟨(contDiff_nmfQuarticKernel matFrob).of_le le_top, ?_⟩
  exact (strongConvexOn_nmfQuarticKernel (zero_le_one.trans hmat)).mono hmat

end NmfKernel

section NmfRescalingAndBox

/-- **NMF rescaling invariance (`sections/03_theory.tex:93`)**: for `0 < t`,
`(t • U) * (t⁻¹ • V) = U * V`. -/
theorem nmf_rescaling_mul_eq {r₁ r r₂ : ℕ} (U : Matrix (Fin r₁) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin r₂) ℝ) {t : ℝ} (ht : 0 < t) :
    (t • U) * (t⁻¹ • V) = U * V := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

/-- Sparse NMF matrix objective `Φ(U, V) = (1/2) * ‖M - U * V‖_F^2`
(`sections/04_experiment.tex:147`). -/
def nmfObj {r₁ r r₂ : ℕ} (M : Matrix (Fin r₁) (Fin r₂) ℝ)
    (U : Matrix (Fin r₁) (Fin r) ℝ) (V : Matrix (Fin r) (Fin r₂) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin r₁, ∑ j : Fin r₂, (M i j - (U * V) i j) ^ 2

/-- Definitional unfolding of `nmfObj`. -/
theorem nmfObj_def {r₁ r r₂ : ℕ} (M : Matrix (Fin r₁) (Fin r₂) ℝ)
    (U : Matrix (Fin r₁) (Fin r) ℝ) (V : Matrix (Fin r) (Fin r₂) ℝ) :
    nmfObj M U V = (1 / 2 : ℝ) * ∑ i : Fin r₁, ∑ j : Fin r₂, (M i j - (U * V) i j) ^ 2 :=
  (rfl)

/-- Sparse NMF feasibility predicate (`sections/04_experiment.tex:149-151`): nonnegativity
`U, V ≥ 0` and column/row `ℓ₀` cardinality bounds `‖U_{:j}‖₀ ≤ s₁`, `‖V_{j:}‖₀ ≤ s₂`. -/
def IsSparseNmfFeasible {r₁ r r₂ : ℕ} (s₁ s₂ : ℕ)
    (U : Matrix (Fin r₁) (Fin r) ℝ) (V : Matrix (Fin r) (Fin r₂) ℝ) : Prop :=
  (∀ i j, 0 ≤ U i j) ∧ (∀ j k, 0 ≤ V j k) ∧
    (∀ j : Fin r, (Finset.univ.filter fun i : Fin r₁ ↦ U i j ≠ 0).card ≤ s₁) ∧
    (∀ j : Fin r, (Finset.univ.filter fun k : Fin r₂ ↦ V j k ≠ 0).card ≤ s₂)

/-- Linear equivalence identifying matrix factor pairs `(U, V)` with the product Frobenius
Euclidean space `EuclideanSpace ℝ (Fin r₁ × Fin r ⊕ Fin r × Fin r₂)`. -/
def nmfFactorToEuclidean (r₁ r r₂ : ℕ) :
    (Matrix (Fin r₁) (Fin r) ℝ × Matrix (Fin r) (Fin r₂) ℝ) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin r₁ × Fin r ⊕ Fin r × Fin r₂) where
  toFun p := (EuclideanSpace.equiv (Fin r₁ × Fin r ⊕ Fin r × Fin r₂) ℝ).symm
    (Sum.elim (fun ij ↦ p.1 ij.1 ij.2) (fun jk ↦ p.2 jk.1 jk.2))
  invFun z :=
    (Matrix.of fun i j ↦ z (Sum.inl (i, j)), Matrix.of fun j k ↦ z (Sum.inr (j, k)))
  map_add' p q := by
    ext x
    cases x <;> simp
  map_smul' c p := by
    ext x
    cases x <;> simp
  left_inv p := by
    ext i j <;> simp
  right_inv z := by
    ext x
    cases x <;> simp

@[simp]
theorem nmfFactorToEuclidean_apply_inl {r₁ r r₂ : ℕ}
    (U : Matrix (Fin r₁) (Fin r) ℝ) (V : Matrix (Fin r) (Fin r₂) ℝ)
    (i : Fin r₁) (j : Fin r) :
    nmfFactorToEuclidean r₁ r r₂ (U, V) (Sum.inl (i, j)) = U i j :=
  (rfl)

@[simp]
theorem nmfFactorToEuclidean_apply_inr {r₁ r r₂ : ℕ}
    (U : Matrix (Fin r₁) (Fin r) ℝ) (V : Matrix (Fin r) (Fin r₂) ℝ)
    (j : Fin r) (k : Fin r₂) :
    nmfFactorToEuclidean r₁ r r₂ (U, V) (Sum.inr (j, k)) = V j k :=
  (rfl)

@[simp]
theorem nmfFactorToEuclidean_symm_fst {r₁ r r₂ : ℕ}
    (z : EuclideanSpace ℝ (Fin r₁ × Fin r ⊕ Fin r × Fin r₂)) (i : Fin r₁) (j : Fin r) :
    ((nmfFactorToEuclidean r₁ r r₂).symm z).1 i j = z (Sum.inl (i, j)) :=
  (rfl)

@[simp]
theorem nmfFactorToEuclidean_symm_snd {r₁ r r₂ : ℕ}
    (z : EuclideanSpace ℝ (Fin r₁ × Fin r ⊕ Fin r × Fin r₂)) (j : Fin r) (k : Fin r₂) :
    ((nmfFactorToEuclidean r₁ r r₂).symm z).2 j k = z (Sum.inr (j, k)) :=
  (rfl)

/-- Squared Euclidean norm of `nmfFactorToEuclidean (U, V)` equals `‖U‖_F^2 + ‖V‖_F^2`. -/
theorem norm_sq_nmfFactorToEuclidean {r₁ r r₂ : ℕ}
    (U : Matrix (Fin r₁) (Fin r) ℝ) (V : Matrix (Fin r) (Fin r₂) ℝ) :
    ‖nmfFactorToEuclidean r₁ r r₂ (U, V)‖ ^ 2 =
      (∑ i : Fin r₁, ∑ j : Fin r, (U i j) ^ 2) +
        (∑ j : Fin r, ∑ k : Fin r₂, (V j k) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  congr 1
  · simp [Fintype.sum_prod_type]
  · simp [Fintype.sum_prod_type]

/-- Rescaling `(t • U, t⁻¹ • V)` for `0 < t` preserves `IsSparseNmfFeasible` and `nmfObj`. -/
theorem nmf_rescaling_preserves_feasible_and_obj {r₁ r r₂ s₁ s₂ : ℕ}
    (M : Matrix (Fin r₁) (Fin r₂) ℝ) {U : Matrix (Fin r₁) (Fin r) ℝ}
    {V : Matrix (Fin r) (Fin r₂) ℝ} (hfeas : IsSparseNmfFeasible s₁ s₂ U V)
    {t : ℝ} (ht : 0 < t) :
    IsSparseNmfFeasible s₁ s₂ (t • U) (t⁻¹ • V) ∧ nmfObj M (t • U) (t⁻¹ • V) = nmfObj M U V := by
  refine ⟨⟨fun i j ↦ mul_nonneg ht.le (hfeas.1 i j),
      fun j k ↦ mul_nonneg (inv_pos.mpr ht).le (hfeas.2.1 j k), fun j ↦ ?_, fun j ↦ ?_⟩, ?_⟩
  · have hflt : (Finset.univ.filter fun i : Fin r₁ ↦ (t • U) i j ≠ 0) =
        Finset.univ.filter fun i : Fin r₁ ↦ U i j ≠ 0 := by
      ext i
      simp [Matrix.smul_apply, smul_eq_mul, ht.ne']
    rw [hflt]
    exact hfeas.2.2.1 j
  · have hflt : (Finset.univ.filter fun k : Fin r₂ ↦ (t⁻¹ • V) j k ≠ 0) =
        Finset.univ.filter fun k : Fin r₂ ↦ V j k ≠ 0 := by
      ext k
      simp [Matrix.smul_apply, smul_eq_mul, ht.ne']
    rw [hflt]
    exact hfeas.2.2.2 j
  · simp only [nmfObj_def, nmf_rescaling_mul_eq U V ht]

/-- **Unbounded sublevel sets of sparse NMF** (`sections/03_theory.tex:93`): any feasible factor
pair `(U, V)` with `U ≠ 0` generates feasible points `(t • U, t⁻¹ • V)` in the same sublevel set
with arbitrarily large Frobenius norm, so the sublevel set is unbounded. -/
theorem not_bddAbove_nmfSublevel {r₁ r r₂ s₁ s₂ : ℕ}
    (M : Matrix (Fin r₁) (Fin r₂) ℝ) {U : Matrix (Fin r₁) (Fin r) ℝ}
    {V : Matrix (Fin r) (Fin r₂) ℝ} (hfeas : IsSparseNmfFeasible s₁ s₂ U V) (hU : U ≠ 0) :
    ¬ Bornology.IsBounded
      (nmfFactorToEuclidean r₁ r r₂ ''
        {p : Matrix (Fin r₁) (Fin r) ℝ × Matrix (Fin r) (Fin r₂) ℝ |
          IsSparseNmfFeasible s₁ s₂ p.1 p.2 ∧ nmfObj M p.1 p.2 ≤ nmfObj M U V}) := by
  intro hbdd
  obtain ⟨R, hR⟩ := (isBounded_iff_forall_norm_le.mp hbdd)
  have hex : ∃ i₀ j₀, U i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hU
    ext i j
    exact hall i j
  obtain ⟨i₀, j₀, hij⟩ := hex
  have hpos : 0 < |U i₀ j₀| := abs_pos.mpr hij
  set t : ℝ := (max R 0 + 1) / |U i₀ j₀|
  have ht_pos : 0 < t := div_pos (by positivity) hpos
  obtain ⟨hfeas', hobj'⟩ := nmf_rescaling_preserves_feasible_and_obj M hfeas ht_pos
  have hmem : nmfFactorToEuclidean r₁ r r₂ (t • U, t⁻¹ • V) ∈
      nmfFactorToEuclidean r₁ r r₂ ''
        {p | IsSparseNmfFeasible s₁ s₂ p.1 p.2 ∧ nmfObj M p.1 p.2 ≤ nmfObj M U V} :=
    ⟨(t • U, t⁻¹ • V), ⟨hfeas', hobj'.le⟩, rfl⟩
  have hnorm_le := hR _ hmem
  have hcoord_le : |(t • U) i₀ j₀| ≤ ‖nmfFactorToEuclidean r₁ r r₂ (t • U, t⁻¹ • V)‖ := by
    have hsq : ((t • U) i₀ j₀) ^ 2 ≤ ‖nmfFactorToEuclidean r₁ r r₂ (t • U, t⁻¹ • V)‖ ^ 2 := by
      rw [norm_sq_nmfFactorToEuclidean]
      have hterm : ((t • U) i₀ j₀) ^ 2 ≤ ∑ i : Fin r₁, ∑ j : Fin r, ((t • U) i j) ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ ∑ j : Fin r, ((t • U) i j) ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀) |>.trans'
          (Finset.single_le_sum (f := fun j ↦ ((t • U) i₀ j) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
        Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ sq_nonneg (V j k),
        show 0 ≤ ∑ j : Fin r, ∑ k : Fin r₂, ((t⁻¹ • V) j k) ^ 2 from
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hval : |(t • U) i₀ j₀| = max R 0 + 1 := by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht_pos]
    dsimp only [t]
    rw [div_mul_cancel₀ _ hpos.ne']
  linarith [le_max_left R 0]

private lemma isClosed_l0_le_euclidean {ι κ : Type*} [Fintype ι]
    (s : ℕ) (f : ι → EuclideanSpace ℝ κ → ℝ) (hf : ∀ i, Continuous (f i)) :
    IsClosed {z : EuclideanSpace ℝ κ | (Finset.univ.filter fun i : ι ↦ f i z ≠ 0).card ≤ s} := by
  rw [← isOpen_compl_iff]
  have hcomp : ({z : EuclideanSpace ℝ κ |
      (Finset.univ.filter fun i : ι ↦ f i z ≠ 0).card ≤ s})ᶜ =
      ⋃ S ∈ (Finset.univ.filter fun S : Finset ι ↦ S.card = s + 1),
        ⋂ i ∈ S, {z : EuclideanSpace ℝ κ | f i z ≠ 0} := by
    ext z
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_iInter, exists_prop]
    constructor
    · intro hlt
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hlt
      refine ⟨S, hS_card, fun i hi ↦ ?_⟩
      exact (Finset.mem_filter.mp (hS_sub hi)).2
    · rintro ⟨S, hS_card, hS_mem⟩
      have hsub : S ⊆ Finset.univ.filter fun i : ι ↦ f i z ≠ 0 := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hS_mem i hi⟩
      have hle := Finset.card_le_card hsub
      omega
  rw [hcomp]
  refine isOpen_biUnion fun S _ ↦ isOpen_biInter_finset fun i _ ↦ ?_
  exact isOpen_ne.preimage (hf i)

/-- **Compactness under box constraint** (`sections/03_theory.tex:93`): appending `U, V ≤ B` to the
sparse NMF feasibility constraints produces a compact subset of Euclidean Frobenius space. -/
theorem isCompact_sparseNmfBoxSet {r₁ r r₂ : ℕ} (s₁ s₂ : ℕ) (B : ℝ) :
    IsCompact
      (nmfFactorToEuclidean r₁ r r₂ ''
        {p : Matrix (Fin r₁) (Fin r) ℝ × Matrix (Fin r) (Fin r₂) ℝ |
          IsSparseNmfFeasible s₁ s₂ p.1 p.2 ∧ (∀ i j, p.1 i j ≤ B) ∧ (∀ j k, p.2 j k ≤ B)}) := by
  let S : Set (EuclideanSpace ℝ (Fin r₁ × Fin r ⊕ Fin r × Fin r₂)) :=
    nmfFactorToEuclidean r₁ r r₂ ''
      {p | IsSparseNmfFeasible s₁ s₂ p.1 p.2 ∧ (∀ i j, p.1 i j ≤ B) ∧ (∀ j k, p.2 j k ≤ B)}
  have hS_eq : S =
      (⋂ i : Fin r₁, ⋂ j : Fin r, {z | 0 ≤ z (Sum.inl (i, j)) ∧ z (Sum.inl (i, j)) ≤ B}) ∩
      (⋂ j : Fin r, ⋂ k : Fin r₂, {z | 0 ≤ z (Sum.inr (j, k)) ∧ z (Sum.inr (j, k)) ≤ B}) ∩
      (⋂ j : Fin r,
        {z | (Finset.univ.filter fun i : Fin r₁ ↦ z (Sum.inl (i, j)) ≠ 0).card ≤ s₁}) ∩
      (⋂ j : Fin r,
        {z | (Finset.univ.filter fun k : Fin r₂ ↦ z (Sum.inr (j, k)) ≠ 0).card ≤ s₂}) := by
    ext z
    simp only [S, mem_image, mem_ofPred_eq, Prod.exists, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨U, V, ⟨⟨hU0, hV0, hUcard, hVcard⟩, hUB, hVB⟩, rfl⟩
      exact ⟨⟨⟨fun i j ↦ ⟨hU0 i j, hUB i j⟩, fun j k ↦ ⟨hV0 j k, hVB j k⟩⟩, hUcard⟩, hVcard⟩
    · rintro ⟨⟨⟨hU, hV⟩, hUcard⟩, hVcard⟩
      refine ⟨((nmfFactorToEuclidean r₁ r r₂).symm z).1,
        ((nmfFactorToEuclidean r₁ r r₂).symm z).2, ⟨⟨fun i j ↦ (hU i j).1,
          fun j k ↦ (hV j k).1, hUcard, hVcard⟩, fun i j ↦ (hU i j).2, fun j k ↦ (hV j k).2⟩, ?_⟩
      exact (nmfFactorToEuclidean r₁ r r₂).apply_symm_apply z
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    refine (((IsClosed.inter ?_ ?_).inter ?_).inter ?_)
    · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        (isClosed_le continuous_const (EuclideanSpace.proj (Sum.inl (i, j))).continuous).inter
          (isClosed_le (EuclideanSpace.proj (Sum.inl (i, j))).continuous continuous_const)
    · exact isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
        (isClosed_le continuous_const (EuclideanSpace.proj (Sum.inr (j, k))).continuous).inter
          (isClosed_le (EuclideanSpace.proj (Sum.inr (j, k))).continuous continuous_const)
    · exact isClosed_iInter fun j ↦ isClosed_l0_le_euclidean s₁
        (fun i z ↦ z (Sum.inl (i, j))) fun i ↦ (EuclideanSpace.proj (Sum.inl (i, j))).continuous
    · exact isClosed_iInter fun j ↦ isClosed_l0_le_euclidean s₂
        (fun k z ↦ z (Sum.inr (j, k))) fun k ↦ (EuclideanSpace.proj (Sum.inr (j, k))).continuous
  let R : ℝ := Real.sqrt (((r₁ : ℝ) * r + r * r₂) * max B 0 ^ 2)
  have hS_sub : S ⊆ Metric.closedBall 0 R := by
    intro z hz
    rw [hS_eq] at hz
    rcases hz with ⟨⟨⟨hU, hV⟩, -⟩, -⟩
    simp only [mem_iInter, mem_ofPred_eq] at hU hV
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖z‖ ^ 2 ≤ ((r₁ : ℝ) * r + r * r₂) * max B 0 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      have h1 : ∑ p : Fin r₁ × Fin r, (z (Sum.inl p)) ^ 2 ≤
          ((r₁ : ℝ) * r) * max B 0 ^ 2 := by
        rw [Fintype.sum_prod_type]
        calc ∑ i : Fin r₁, ∑ j : Fin r, (z (Sum.inl (i, j))) ^ 2
            ≤ ∑ _i : Fin r₁, ∑ _j : Fin r, max B 0 ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have h0 := (hU i j).1
              have hB := (hU i j).2
              exact pow_le_pow_left₀ h0 (hB.trans (le_max_left B 0)) 2
          _ = ((r₁ : ℝ) * r) * max B 0 ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      have h2 : ∑ q : Fin r × Fin r₂, (z (Sum.inr q)) ^ 2 ≤
          ((r : ℝ) * r₂) * max B 0 ^ 2 := by
        rw [Fintype.sum_prod_type]
        calc ∑ j : Fin r, ∑ k : Fin r₂, (z (Sum.inr (j, k))) ^ 2
            ≤ ∑ _j : Fin r, ∑ _k : Fin r₂, max B 0 ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
              have h0 := (hV j k).1
              have hB := (hV j k).2
              exact pow_le_pow_left₀ h0 (hB.trans (le_max_left B 0)) 2
          _ = ((r : ℝ) * r₂) * max B 0 ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      linarith
    exact (Real.le_sqrt_of_sq_le hnorm_sq)
  exact (isCompact_closedBall 0 R).of_isClosed_subset hS_closed hS_sub

end NmfRescalingAndBox

end SparseNmf

/-! ### Joint Euclidean compact-`dom h` non-vacuity witness for Theorem 2 -/

section EuclideanTheoremTwoWitness

/-- On any real inner product space `H`, `ψ(x) = (1 / 2) * ‖x‖^2` is a global distance-generating
function (`IsDGF`). -/
theorem isDGF_half_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsDGF (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  rw [isDGF_iff]
  exact ⟨contDiff_const.mul (contDiff_norm_sq ℝ),
    Optimization.strongConvexOn_half_norm_sq convex_univ⟩

/-- Compact convex feasible ball `D = closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def euclidWitnessDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Ball indicator regularizer `h(x) = 0` on `euclidWitnessDomain`, `⊤` outside. -/
def euclidWitnessReg (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  @ite EReal (x ∈ euclidWitnessDomain) (Classical.propDecidable _) 0 ⊤

/-- Definitional unfolding of `euclidWitnessReg`. -/
theorem euclidWitnessReg_def (x : EuclideanSpace ℝ (Fin 2)) :
    euclidWitnessReg x = @ite EReal (x ∈ euclidWitnessDomain) (Classical.propDecidable _) 0 ⊤ :=
  (rfl)

@[simp]
theorem euclidWitnessReg_of_mem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ euclidWitnessDomain) :
    euclidWitnessReg x = 0 := by
  simp [euclidWitnessReg_def, hx]

@[simp]
theorem euclidWitnessReg_of_notMem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ euclidWitnessDomain) :
    euclidWitnessReg x = ⊤ := by
  simp [euclidWitnessReg_def, hx]

/-- Offset vector `c₀ = (1/2, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
def euclidWitnessCenter : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 0]

/-- Non-degenerate starting point `x₀ = (0, 1/2) ≠ 0` in `euclidWitnessDomain`. -/
def euclidWitnessStart : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1 / 2]

/-- Two-component quadratic finite-sum objective
`f 0 x = (1/2) * ‖x - c₀‖^2`, `f 1 x = (1/2) * ‖x + c₀‖^2`. -/
def euclidWitnessObj : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun x ↦ (1 / 2 : ℝ) * ‖x - euclidWitnessCenter‖ ^ 2,
    fun x ↦ (1 / 2 : ℝ) * ‖x + euclidWitnessCenter‖ ^ 2]

private lemma euclidWitnessObj_zero :
    euclidWitnessObj 0 = fun x ↦ (1 / 2 : ℝ) * ‖x - euclidWitnessCenter‖ ^ 2 :=
  rfl

private lemma euclidWitnessObj_one :
    euclidWitnessObj 1 = fun x ↦ (1 / 2 : ℝ) * ‖x + euclidWitnessCenter‖ ^ 2 :=
  rfl

@[simp]
theorem setOf_euclidWitnessReg_ne_top :
    {u : EuclideanSpace ℝ (Fin 2) | euclidWitnessReg u ≠ ⊤} = euclidWitnessDomain := by
  ext u
  by_cases hu : u ∈ euclidWitnessDomain <;> simp [hu]

private lemma norm_sq_euclidWitnessCenter : ‖euclidWitnessCenter‖ ^ 2 = 1 / 4 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h0 : euclidWitnessCenter 0 = 1 / 2 := rfl
  have h1 : euclidWitnessCenter 1 = 0 := rfl
  rw [h0, h1]
  norm_num

private lemma norm_sq_euclidWitnessStart : ‖euclidWitnessStart‖ ^ 2 = 1 / 4 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h0 : euclidWitnessStart 0 = 0 := rfl
  have h1 : euclidWitnessStart 1 = 1 / 2 := rfl
  rw [h0, h1]
  norm_num

/-- Non-degeneracy: `euclidWitnessStart ≠ 0` and `euclidWitnessStart ∈ euclidWitnessDomain`. -/
theorem euclidWitnessStart_ne_zero_and_mem :
    euclidWitnessStart ≠ 0 ∧ euclidWitnessStart ∈ euclidWitnessDomain := by
  refine ⟨?_, ?_⟩
  · intro h0
    have h1 : euclidWitnessStart 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := congrFun (congrArg
      (EuclideanSpace.equiv (Fin 2) ℝ) h0) 1
    have hval : euclidWitnessStart 1 = 1 / 2 := rfl
    simp [hval] at h1
  · rw [euclidWitnessDomain, Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖euclidWitnessStart‖ ^ 2 ≤ 1 ^ 2 := by
      rw [norm_sq_euclidWitnessStart]; norm_num
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq zero_le_one] at this

private lemma finiteSumObj_euclidWitnessObj (x : EuclideanSpace ℝ (Fin 2)) :
    finiteSumObj euclidWitnessObj x = (1 / 2 : ℝ) * ‖x‖ ^ 2 + 1 / 8 := by
  rw [finiteSumObj_def, Fin.sum_univ_two, euclidWitnessObj_zero, euclidWitnessObj_one]
  dsimp only
  rw [norm_sub_sq_real, norm_add_sq_real, norm_sq_euclidWitnessCenter]
  norm_num
  ring

private lemma hasFDerivAt_euclidWitnessObj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (euclidWitnessObj i)
      (innerSL ℝ (if i = 0 then x - euclidWitnessCenter else x + euclidWitnessCenter)) x := by
  fin_cases i
  · change HasFDerivAt (euclidWitnessObj 0) (innerSL ℝ (x - euclidWitnessCenter)) x
    rw [euclidWitnessObj_zero]
    have hshift : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - euclidWitnessCenter)
        (ContinuousLinearMap.id ℝ _) x :=
      (ContinuousLinearMap.id ℝ _).hasFDerivAt.sub_const euclidWitnessCenter
    have hcomp := (hasFDerivAt_half_norm_sq (x - euclidWitnessCenter)).comp x hshift
    refine hcomp.congr_fderiv ?_
    ext v
    simp
  · change HasFDerivAt (euclidWitnessObj 1) (innerSL ℝ (x + euclidWitnessCenter)) x
    rw [euclidWitnessObj_one]
    have hshift : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z + euclidWitnessCenter)
        (ContinuousLinearMap.id ℝ _) x :=
      (ContinuousLinearMap.id ℝ _).hasFDerivAt.add_const euclidWitnessCenter
    have hcomp := (hasFDerivAt_half_norm_sq (x + euclidWitnessCenter)).comp x hshift
    refine hcomp.congr_fderiv ?_
    ext v
    simp

private lemma bregmanDivergence_euclidWitnessObj (i : Fin 2)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    euclidWitnessObj i x - euclidWitnessObj i y -
        fderiv ℝ (euclidWitnessObj i) y (x - y) =
      (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [(hasFDerivAt_euclidWitnessObj i y).fderiv, innerSL_apply_apply]
  fin_cases i
  · dsimp only
    change (1 / 2 : ℝ) * ‖x - euclidWitnessCenter‖ ^ 2 -
        (1 / 2 : ℝ) * ‖y - euclidWitnessCenter‖ ^ 2 - ⟪y - euclidWitnessCenter, x - y⟫_ℝ =
      (1 / 2 : ℝ) * ‖x - y‖ ^ 2
    have hsub : x - euclidWitnessCenter = (x - y) + (y - euclidWitnessCenter) := by abel
    rw [hsub, norm_add_sq_real, real_inner_comm (x - y) (y - euclidWitnessCenter)]
    ring
  · dsimp only
    change (1 / 2 : ℝ) * ‖x + euclidWitnessCenter‖ ^ 2 -
        (1 / 2 : ℝ) * ‖y + euclidWitnessCenter‖ ^ 2 - ⟪y + euclidWitnessCenter, x - y⟫_ℝ =
      (1 / 2 : ℝ) * ‖x - y‖ ^ 2
    have hsub : x + euclidWitnessCenter = (x - y) + (y + euclidWitnessCenter) := by abel
    rw [hsub, norm_add_sq_real, real_inner_comm (x - y) (y + euclidWitnessCenter)]
    ring

private lemma fderiv_euclidWitnessObj_sub_norm (i : Fin 2) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (euclidWitnessObj i) x - fderiv ℝ (euclidWitnessObj i) y‖ = ‖x - y‖ := by
  rw [(hasFDerivAt_euclidWitnessObj i x).fderiv, (hasFDerivAt_euclidWitnessObj i y).fderiv]
  have hdiff :
      (if i = 0 then x - euclidWitnessCenter else x + euclidWitnessCenter) -
        (if i = 0 then y - euclidWitnessCenter else y + euclidWitnessCenter) = x - y := by
    split_ifs <;> abel
  have heq :
      innerSL ℝ (if i = 0 then x - euclidWitnessCenter else x + euclidWitnessCenter) -
        innerSL ℝ (if i = 0 then y - euclidWitnessCenter else y + euclidWitnessCenter) =
        innerSL ℝ (x - y) := by
    ext v
    simp only [sub_apply, innerSL_apply_apply, ← hdiff, inner_sub_left]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).norm_map _

/-- Restart-invariant Assumption 1 data (`IsAdaBpsgRestartAssump`) for the Euclidean ball witness
with `n = 2`, `b = 1`, `σ_b = 1`, `m = 1`, `Lbar = 1`, `Lubar = 0`, `M = 1`,
`η₀ = ηMin = ηMax = 1 / 40`, obtained via `exists_isAdaBpsgRestartAssump_of_isCompact_dom` and
`samplingSecondMoment_innerProductSpace`. -/
theorem euclidWitness_restartAssump (K : ℕ) :
    IsAdaBpsgRestartAssump K 2 1 (by decide) Set.univ euclidWitnessDomain Set.univ Set.univ
      euclidWitnessObj euclidWitnessReg (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      euclidWitnessStart (1 / 40) (1 / 40) (1 / 40) 1 1 1 0 1 1 1 := by
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hψ_dgf : IsDGF ψ := isDGF_half_norm_sq
  have hf_C2 : ∀ i : Fin 2, ContDiffOn ℝ 2 (euclidWitnessObj i) Set.univ := by
    intro i
    fin_cases i
    · change ContDiffOn ℝ 2 (euclidWitnessObj 0) Set.univ
      rw [euclidWitnessObj_zero]
      exact (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).contDiffOn
    · change ContDiffOn ℝ 2 (euclidWitnessObj 1) Set.univ
      rw [euclidWitnessObj_one]
      exact (contDiff_const.mul ((contDiff_id.add contDiff_const).norm_sq ℝ)).contDiffOn
  have hprop : TauCeti.IsProper euclidWitnessReg := by
    rw [TauCeti.isProper_iff]
    refine ⟨fun x ↦ by by_cases hx : x ∈ euclidWitnessDomain <;> simp [hx],
      ⟨0, by simp [euclidWitnessReg_of_mem (Metric.mem_closedBall_self zero_le_one)]⟩⟩
  have hlsc : LowerSemicontinuous euclidWitnessReg := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro y
    change IsOpen {x : EuclideanSpace ℝ (Fin 2) | y < euclidWitnessReg x}
    rcases eq_or_ne y ⊤ with rfl | hy_top
    · simp
    · rcases eq_or_ne y ⊥ with rfl | hy_bot
      · have huniv : {x : EuclideanSpace ℝ (Fin 2) | (⊥ : EReal) < euclidWitnessReg x} =
            Set.univ := by
          ext x
          by_cases hx : x ∈ euclidWitnessDomain <;> simp [hx]
        rw [huniv]
        exact isOpen_univ
      · have hy_coe : ((y.toReal : ℝ) : EReal) = y := EReal.coe_toReal hy_top hy_bot
        by_cases hy0 : y.toReal < 0
        · have huniv : {x : EuclideanSpace ℝ (Fin 2) | y < euclidWitnessReg x} = Set.univ := by
            ext x
            rw [Set.mem_ofPred_eq, ← hy_coe]
            by_cases hx : x ∈ euclidWitnessDomain
            · simp only [hx, euclidWitnessReg_of_mem, Set.mem_univ, iff_true]
              exact EReal.coe_lt_coe_iff.mpr hy0
            · simp [hx, lt_top_iff_ne_top]
          rw [huniv]
          exact isOpen_univ
        · push Not at hy0
          have hcomp : {x : EuclideanSpace ℝ (Fin 2) | y < euclidWitnessReg x} =
              euclidWitnessDomainᶜ := by
            ext x
            rw [Set.mem_ofPred_eq, Set.mem_compl_iff]
            by_cases hx : x ∈ euclidWitnessDomain
            · simp only [hx, euclidWitnessReg_of_mem, not_true_eq_false, iff_false, not_lt]
              rw [← hy_coe]
              exact EReal.coe_le_coe_iff.mpr hy0
            · simp [hx, lt_top_iff_ne_top.mpr hy_top]
          rw [hcomp]
          exact Metric.isClosed_closedBall.isOpen_compl
  have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | euclidWitnessReg p.1 ≤ p.2} := by
    classical
    have hfun : ∀ x, euclidWitnessReg x =
        if x ∈ euclidWitnessDomain then ((0 : ℝ) : EReal) else ⊤ := fun x ↦ by
      by_cases hx : x ∈ euclidWitnessDomain <;> simp [hx]
    simp_rw [hfun]
    exact (TauCeti.convexOn_iff_convex_epigraph_ite).mp
      (convexOn_const 0 (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
  have hcomp : IsCompact {u : EuclideanSpace ℝ (Fin 2) | euclidWitnessReg u ≠ ⊤} := by
    rw [setOf_euclidWitnessReg_ne_top]
    exact isCompact_closedBall 0 1
  have hx₀ : euclidWitnessReg euclidWitnessStart ≠ ⊤ := by
    simp [euclidWitnessStart_ne_zero_and_mem.2]
  have hψ_cont : ContinuousOn ψ {u : EuclideanSpace ℝ (Fin 2) | euclidWitnessReg u ≠ ⊤} :=
    (isDGF_iff.mp hψ_dgf).1.continuous.continuousOn
  have hsamp : SamplingSecondMoment (EuclideanSpace ℝ (Fin 2)) 2 1 1 :=
    samplingSecondMoment_innerProductSpace (EuclideanSpace ℝ (Fin 2)) zero_lt_one (by decide)
  have hfinite_diff : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (finiteSumObj euclidWitnessObj) (innerSL ℝ x) x := fun x ↦ by
    have h1 := (hasFDerivAt_half_norm_sq x).add_const (1 / 8 : ℝ)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    exact finiteSumObj_euclidWitnessObj z
  have hrel_smooth : Optimization.IsRelativelySmoothOn
      ({u : EuclideanSpace ℝ (Fin 2) | euclidWitnessReg u ≠ ⊤} ∩ Set.univ) 1 ψ
      (finiteSumObj euclidWitnessObj) := fun x _ y _ ↦ by
    rw [(hfinite_diff y).fderiv, innerSL_apply_apply, bregmanDivergence_half_norm_sq,
      finiteSumObj_euclidWitnessObj, finiteSumObj_euclidWitnessObj, one_mul]
    have hdiv : (1 / 2 : ℝ) * ‖x‖ ^ 2 + 1 / 8 - ((1 / 2 : ℝ) * ‖y‖ ^ 2 + 1 / 8) -
        ⟪y, x - y⟫_ℝ = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
      have h1 : ‖x‖ ^ 2 = ‖(x - y) + y‖ ^ 2 := by rw [sub_add_cancel]
      rw [h1, norm_add_sq_real, real_inner_comm (x - y) y]
      ring
    linarith
  have hrel_weak : Optimization.IsRelativelyWeaklyConvexOn
      ({u : EuclideanSpace ℝ (Fin 2) | euclidWitnessReg u ≠ ⊤} ∩ Set.univ) 0 ψ
      (finiteSumObj euclidWitnessObj) := fun x _ y _ ↦ by
    rw [(hfinite_diff y).fderiv, innerSL_apply_apply, bregmanDivergence_half_norm_sq,
      finiteSumObj_euclidWitnessObj, finiteSumObj_euclidWitnessObj, zero_mul, neg_zero]
    have hdiv : (1 / 2 : ℝ) * ‖x‖ ^ 2 + 1 / 8 - ((1 / 2 : ℝ) * ‖y‖ ^ 2 + 1 / 8) -
        ⟪y, x - y⟫_ℝ = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
      have h1 : ‖x‖ ^ 2 = ‖(x - y) + y‖ ^ 2 := by rw [sub_add_cancel]
      rw [h1, norm_add_sq_real, real_inner_comm (x - y) y]
      ring
    rw [hdiv]
    positivity
  obtain ⟨M₀, _, hres0⟩ := exists_isAdaBpsgRestartAssump_of_isCompact_dom (K := K) (n := 2) (b := 1)
    (by decide) (X := Set.univ) (Ωsc := Set.univ) (Ωdiff := Set.univ) (f := euclidWitnessObj)
    (h := euclidWitnessReg) (ψ := ψ) (x₀ := euclidWitnessStart) (η₀ := 1 / 40) (ηMin := 1 / 40)
    (ηMax := 1 / 40) (α := 1) (θ := 1) (Lbar := 1) (Lubar := 0) (σb := 1) 1 (by decide)
    zero_lt_one le_rfl zero_lt_one zero_lt_one (by norm_num) le_rfl ⟨le_rfl, le_rfl⟩ zero_lt_one
    le_rfl Set.univ_nonempty convex_univ isOpen_univ hf_C2 hprop hlsc hepi hcomp
    (subset_univ _) (subset_univ _) hx₀ hψ_dgf.isDGFOn hψ_cont hsamp hrel_smooth hrel_weak
  rw [setOf_euclidWitnessReg_ne_top] at hres0
  exact {
    hn := hres0.hn, hb := hres0.hb, hm := hres0.hm, hα := hres0.hα, hθ := hres0.hθ,
    hηMin := hres0.hηMin, hηMinMax := hres0.hηMinMax, hη₀ := hres0.hη₀,
    hLbar := hres0.hLbar, hLubar := hres0.hLubar, hM := zero_le_one, hσb := hres0.hσb,
    hX_ne := hres0.hX_ne, hX_conv := hres0.hX_conv, hX_open := hres0.hX_open,
    hf_diff := hres0.hf_diff, hf_cont := hres0.hf_cont,
    hD_ne := hres0.hD_ne, hD_conv := hres0.hD_conv, hD_bdd := hres0.hD_bdd,
    hDX := hres0.hDX, hDΩsc := hres0.hDΩsc,
    hx₀_mem_D := hres0.hx₀_mem_D, hx₀_mem_diff := hres0.hx₀_mem_diff, hx₀_dom := hres0.hx₀_dom,
    hdgf := hres0.hdgf, hprop := hres0.hprop, hlsc := hres0.hlsc, hepi := hres0.hepi,
    hdom_sc := hres0.hdom_sc, hprox_ex := hres0.hprox_ex, hrun_mem_D_of := hres0.hrun_mem_D_of,
    hsampling := hres0.hsampling, hrel_smooth := hres0.hrel_smooth, hrel_weak := hres0.hrel_weak,
    hcomp_lip := fun i x _ y _ ↦ by
      rw [fderiv_euclidWitnessObj_sub_norm, one_mul] }

/-- Convex Assumption 1 (`IsAdaBpsgConvex`) for the Euclidean witness with `M = 1` and `x* = 0`. -/
theorem euclidWitness_isAdaBpsgConvex :
    IsAdaBpsgConvex euclidWitnessDomain euclidWitnessObj euclidWitnessReg 1 0 := by
  refine ⟨Metric.mem_closedBall_self zero_le_one, ?_, ?_, ?_⟩
  · intro x _
    change compositeObj (finiteSumObj euclidWitnessObj) euclidWitnessReg 0 ≤
      compositeObj (finiteSumObj euclidWitnessObj) euclidWitnessReg x
    rw [compositeObj_def, compositeObj_def]
    by_cases hx : x ∈ euclidWitnessDomain
    · have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ euclidWitnessDomain :=
        Metric.mem_closedBall_self zero_le_one
      simp only [euclidWitnessReg_of_mem h0, euclidWitnessReg_of_mem hx, add_zero]
      rw [EReal.coe_le_coe_iff, finiteSumObj_euclidWitnessObj, finiteSumObj_euclidWitnessObj]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add]
      nlinarith [sq_nonneg ‖x‖]
    · simp [hx]
  · intro i
    have hsc : StrongConvexOn euclidWitnessDomain 1 (euclidWitnessObj i) := by
      refine ⟨convex_closedBall 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
      fin_cases i
      · change euclidWitnessObj 0 (a • x + b • y) ≤
            a * euclidWitnessObj 0 x + b * euclidWitnessObj 0 y - a * b * (1 / 2 * ‖x - y‖ ^ 2)
        rw [euclidWitnessObj_zero]
        dsimp only
        have h1 := (Optimization.strongConvexOn_half_norm_sq
          (H := EuclideanSpace ℝ (Fin 2)) convex_univ).2
          (mem_univ (x - euclidWitnessCenter)) (mem_univ (y - euclidWitnessCenter)) ha hb hab
        have heq1 : a • (x - euclidWitnessCenter) + b • (y - euclidWitnessCenter) =
            a • x + b • y - euclidWitnessCenter := by
          rw [smul_sub, smul_sub]
          calc a • x - a • euclidWitnessCenter + (b • y - b • euclidWitnessCenter)
              = a • x + b • y - (a + b) • euclidWitnessCenter := by module
            _ = a • x + b • y - euclidWitnessCenter := by rw [hab, one_smul]
        have heq2 : (x - euclidWitnessCenter) - (y - euclidWitnessCenter) = x - y := by abel
        simpa only [heq1, heq2, smul_eq_mul] using h1
      · change euclidWitnessObj 1 (a • x + b • y) ≤
            a * euclidWitnessObj 1 x + b * euclidWitnessObj 1 y - a * b * (1 / 2 * ‖x - y‖ ^ 2)
        rw [euclidWitnessObj_one]
        dsimp only
        have h1 := (Optimization.strongConvexOn_half_norm_sq
          (H := EuclideanSpace ℝ (Fin 2)) convex_univ).2
          (mem_univ (x + euclidWitnessCenter)) (mem_univ (y + euclidWitnessCenter)) ha hb hab
        have heq1 : a • (x + euclidWitnessCenter) + b • (y + euclidWitnessCenter) =
            a • x + b • y + euclidWitnessCenter := by
          rw [smul_add, smul_add]
          calc a • x + a • euclidWitnessCenter + (b • y + b • euclidWitnessCenter)
              = a • x + b • y + (a + b) • euclidWitnessCenter := by module
            _ = a • x + b • y + euclidWitnessCenter := by rw [hab, one_smul]
        have heq2 : (x + euclidWitnessCenter) - (y + euclidWitnessCenter) = x - y := by abel
        simpa only [heq1, heq2, smul_eq_mul] using h1
    exact strongConvexOn_zero.mp (hsc.mono zero_le_one)
  · intro i x _ y _
    rw [fderiv_euclidWitnessObj_sub_norm, bregmanDivergence_euclidWitnessObj]
    ring_nf
    exact le_rfl

/-- Relative quadratic growth with constant `μ = 1` for the Euclidean witness. -/
theorem euclidWitness_rqg :
    IsRelativeQuadraticGrowth euclidWitnessDomain euclidWitnessObj euclidWitnessReg
      (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) 0 1 := by
  rw [isRelativeQuadraticGrowth_iff]
  refine ⟨zero_lt_one, fun x hx _ ↦ ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ euclidWitnessDomain :=
    Metric.mem_closedBall_self zero_le_one
  rw [compositeObjReal_def, compositeObjReal_def, finiteSumObj_euclidWitnessObj,
    finiteSumObj_euclidWitnessObj, bregmanDivergence_half_norm_sq]
  simp [hx, h0]

/-- **Joint Euclidean non-vacuity witness for Theorem 2** (`sections/03_theory.tex:93, 155-185`):
for every `τ : ℕ`, with `K = 164`, `η₀ = ηMin = ηMax = 1 / 40`, `μ = 1`, `M = 1`, `Lbar = 1`,
`x₀ ≠ 0`, and initial gap `F(x₀) - F(0) = 1 / 8 > 0`, all three Theorem 2 guarantees hold
simultaneously: restarted linear rate, Bregman divergence bound, and squared-norm bound. -/
theorem euclidWitness_theorem_2 (τ : ℕ) :
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let ηInit : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ η ↦ η
    let initGap : ℝ :=
      compositeObjReal (finiteSumObj euclidWitnessObj) euclidWitnessReg euclidWitnessStart -
        compositeObjReal (finiteSumObj euclidWitnessObj) euclidWitnessReg 0
    euclidWitnessStart ≠ 0 ∧ initGap = 1 / 8 ∧
    ((∫ Ω, compositeObjReal (finiteSumObj euclidWitnessObj) euclidWitnessReg
        (adaBpsgRestartIter (by decide : 1 ≤ 2) euclidWitnessObj euclidWitnessReg ψ
          euclidWitnessStart (1 / 40) (1 / 40) (1 / 40) 1 1 1 164 ηInit τ Ω)
        ∂(restartMeasure τ 164 2 1)) -
      compositeObjReal (finiteSumObj euclidWitnessObj) euclidWitnessReg 0 ≤
      (2 : ℝ) ^ (-(τ : ℤ)) * initGap) ∧
    (∫ Ω, bregmanDivergence ψ 0
        (adaBpsgRestartIter (by decide : 1 ≤ 2) euclidWitnessObj euclidWitnessReg ψ
          euclidWitnessStart (1 / 40) (1 / 40) (1 / 40) 1 1 1 164 ηInit τ Ω)
        ∂(restartMeasure τ 164 2 1) ≤
      ((2 : ℝ) ^ (-(τ : ℤ)) / 1) * initGap) ∧
    (∫ Ω, ‖adaBpsgRestartIter (by decide : 1 ≤ 2) euclidWitnessObj euclidWitnessReg ψ
          euclidWitnessStart (1 / 40) (1 / 40) (1 / 40) 1 1 1 164 ηInit τ Ω - 0‖ ^ 2
        ∂(restartMeasure τ 164 2 1) ≤
      2 * ∫ Ω, bregmanDivergence ψ 0
        (adaBpsgRestartIter (by decide : 1 ≤ 2) euclidWitnessObj euclidWitnessReg ψ
          euclidWitnessStart (1 / 40) (1 / 40) (1 / 40) 1 1 1 164 ηInit τ Ω)
        ∂(restartMeasure τ 164 2 1)) := by
  dsimp only
  have hres := euclidWitness_restartAssump 164
  have hcv := euclidWitness_isAdaBpsgConvex
  have hrqg := euclidWitness_rqg
  have hηMax : (1 / 40 : ℝ) ≤ (1 + 32 * 1 * 1 / ((1 : ℕ) : ℝ))⁻¹ := by norm_num
  have hηInit : ∀ (_ : ℕ) (_ : EuclideanSpace ℝ (Fin 2)) (η : ℝ),
      η ∈ Set.Icc (1 / 40 : ℝ) (1 / 40) → η ∈ Set.Icc (1 / 40 : ℝ) (1 / 40) :=
    fun _ _ _ h ↦ h
  have hK_ge : 4 * (AbConst 2 1 + (1 * (1 / 40 : ℝ))⁻¹) ≤ (164 : ℝ) := by
    rw [AbConst_def]
    norm_num
  have hgap : compositeObjReal (finiteSumObj euclidWitnessObj) euclidWitnessReg
      euclidWitnessStart -
      compositeObjReal (finiteSumObj euclidWitnessObj) euclidWitnessReg 0 = 1 / 8 := by
    have hx₀ : euclidWitnessStart ∈ euclidWitnessDomain := euclidWitnessStart_ne_zero_and_mem.2
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ euclidWitnessDomain :=
      Metric.mem_closedBall_self zero_le_one
    rw [compositeObjReal_def, compositeObjReal_def, finiteSumObj_euclidWitnessObj,
      finiteSumObj_euclidWitnessObj, norm_sq_euclidWitnessStart,
      euclidWitnessReg_of_mem hx₀, euclidWitnessReg_of_mem h0]
    norm_num
  refine ⟨euclidWitnessStart_ne_zero_and_mem.1, hgap,
    theorem_2_restarted_linear_rate hres hcv hrqg hηMax hηInit (by norm_num) hK_ge τ,
    theorem_2_bregman_bound hres hcv hrqg hηMax hηInit (by norm_num) hK_ge τ,
    theorem_2_sq_norm_bound hres (Metric.mem_closedBall_self zero_le_one) hηInit
      (by norm_num) τ⟩

end EuclideanTheoremTwoWitness

end Papers.arxiv_2608_12009
