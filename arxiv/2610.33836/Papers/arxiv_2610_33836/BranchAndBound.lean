

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from Krishan Kumar, Ishan Bajaj (https://arxiv.org/abs/2610.33836); copyright (c)
   2026 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2610_33836/README.md.
-/

public import Papers.arxiv_2610_33836.CubicUnderestimator
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.Gradient
/-!
# Branch-and-Bound Algorithm, Hessian Lipschitz Estimation, and Data Profiles (`arxiv-2610.33836`)
Formalization of Sections 5–6 of Krishan Kumar and Ishan Bajaj,
*A Cubic Underestimator for Deterministic Global Optimization* (`arXiv:2610.33836`):
1. **Hessian Lipschitz estimation**: `Optimization.frobeniusThirdDerivBound`,
   `Optimization.hasLipschitzHessianOn_of_thirdDeriv_bound`, `Optimization.exactHessianLipQuotient`.
2. **Algorithm 2, counterexample, and repaired lower bounds**:
   `Optimization.cecuVertexLowerBound`, conditional validity under nonpositive diagonal Hessian
   entries at the midpoint, a counterexample on `P = [-1, 1]^2`, and two valid repairs:
   `Optimization.exactCubicLowerBound` (`((L + Θ) / 48) * diam(P) ^ 3` gap) and
   `Optimization.repairedVertexLowerBound` (via `Optimization.diagTruncCubicUnderestimator`).
3. **Branch-and-bound framework**: `Optimization.BranchBoundState`,
   `Optimization.activeMinLB`, `Optimization.extractMinLBBox`, `Optimization.bnbShouldContinue`,
   `Optimization.bnbInit`, `Optimization.bnbProcessChild`, `Optimization.bnbStep`,
   `Optimization.BranchBoundInvariant`, soundness, termination gaps, `bisect_diam_sq_le`,
   subbox cubic gaps, and instantiations for `repairedVertexLowerBound`, `exactCubicLowerBound`,
   and (conditionally) `cecuVertexLowerBound`.
4. **Illustrative example**: `Optimization.example1Box`,
   `Optimization.example1Fun`, gradient/Hessian evaluations, `L = 2 * Real.sqrt 3` via Section 5.1,
   closed-form underestimator, validity, edge-concavity, and vertex minimum.
5. **Data profiles**: `Optimization.dataProfile` and its monotonicity and
   unsolved-ceiling bounds. Sections 6.1–6.3 (MATLAB R2024a, GAMS/CONOPT, C++/GiNaC timings and
   node counts across 130 test problems) are software benchmarks outside formalization scope.
## Main declarations
- Estimation: `Optimization.frobeniusThirdDerivBound`, `Optimization.frobeniusThirdDerivBound_def`,
  `Optimization.frobeniusThirdDerivBound_nonneg`, `Optimization.exactHessianLipQuotient`,
  `Optimization.exactHessianLipQuotient_def`, `Optimization.exactHessianLipQuotient_nonneg`,
  `Optimization.exactHessianLipQuotient_bddAbove_of_hasLipschitzHessianOn`,
  `Optimization.exactHessianLipQuotient_le_of_hasLipschitzHessianOn`,
  `Optimization.hasLipschitzHessianOn_exactHessianLipQuotient`,
  `Optimization.hasLipschitzHessianOn_of_thirdDeriv_bound`,
  `Optimization.exactHessianLipQuotient_le_frobeniusBound`.
- Lower bounds & repairs: `Optimization.cecuVertexLowerBound`,
  `Optimization.cecuVertexLowerBound_def`,
  `Optimization.paperEdgeConcaveThetaThreshold_eq_of_diag_nonpos`,
  `Optimization.cecuVertexLowerBound_le_of_diag_nonpos`,
  `Optimization.cecuVertexLowerBound_le_sInf_of_diag_nonpos`,
  `Optimization.not_cecuVertexLowerBound_valid`,
  `Optimization.not_cecuVertexLowerBound_valid_forall`, `Optimization.exactCubicLowerBound`,
  `Optimization.exactCubicLowerBound_def`, `Optimization.exactCubicLowerBound_bddBelow`,
  `Optimization.exactCubicLowerBound_exists_isMinOn`, `Optimization.exactCubicLowerBound_le`,
  `Optimization.exactCubicLowerBound_le_sInf`, `Optimization.sInf_sub_exactCubicLowerBound_le`,
  `Optimization.diagTruncCubicUnderestimator`, `Optimization.diagTruncCubicUnderestimator_def`,
  `Optimization.diagTruncCubicUnderestimator_le_cubicUnderestimator`,
  `Optimization.diagTruncCubicUnderestimator_eq_cubicUnderestimator_of_diag_nonpos`,
  `Optimization.diagTruncCubicUnderestimator_le`,
  `Optimization.isEdgeConcaveOn_diagTruncCubicUnderestimator`,
  `Optimization.repairedVertexLowerBound`, `Optimization.repairedVertexLowerBound_def`,
  `Optimization.repairedVertexLowerBound_eq_sInf`, `Optimization.repairedVertexLowerBound_le`,
  `Optimization.repairedVertexLowerBound_le_sInf`,
  `Optimization.repairedVertexLowerBound_le_exactCubicLowerBound`,
  `Optimization.repairedVertexLowerBound_eq_cecuVertexLowerBound_of_diag_nonpos`.
- Branch-and-bound: `Optimization.BranchBoundState`, `Optimization.activeMinLB`,
  `Optimization.activeMinLB_eq_inf'`, `Optimization.activeMinLB_le_of_mem`,
  `Optimization.activeMinLB_eq_upperBound_of_empty`, `Optimization.extractMinLBBox`,
  `Optimization.bnbShouldContinue`, `Optimization.bnbShouldContinue_def`,
  `Optimization.bnbShouldContinue_iff`, `Optimization.bnbInit`, `Optimization.bnbProcessChild`,
  `Optimization.bnbStep`, `Optimization.BranchBoundInvariant`,
  `Optimization.branchBoundInvariant_def`, `Optimization.branchBoundInvariant_iff`,
  `Optimization.bnbInit_invariant`, `Optimization.bnbStep_invariant`,
  `Optimization.bnbStep_invariant_strict`, `Optimization.bnb_iterate_invariant`,
  `Optimization.bnb_iterate_invariant_strict`,
  `Optimization.bnbInvariant_isMinOn_of_active_empty`, `Optimization.bnbInvariant_lower_bound`,
  `Optimization.bnbInvariant_activeMinLB_le_of_lt`, `Optimization.bnb_termination_gap`,
  `Optimization.bisect_diam_sq_le`, `Optimization.exactCubicLowerBound_subbox_gap`,
  `Optimization.bnb_repairedVertex_invariant`, `Optimization.bnb_exactCubic_invariant`,
  `Optimization.bnb_cecuVertex_invariant`.
- Example & data profile: `Optimization.example1Box`, `Optimization.example1Box_isStrict`,
  `Optimization.example1Box_midpoint`, `Optimization.example1Box_zero_mem`,
  `Optimization.example1Fun`, `Optimization.example1Fun_def`, `Optimization.example1Fun_contDiff`,
  `Optimization.gradient_example1Fun_eq`, `Optimization.gradientWithin_example1Fun_eq`,
  `Optimization.gradientWithin_example1Fun_zero`,
  `Optimization.hessianMatrixWithin_example1Fun_apply`,
  `Optimization.hessianMatrixWithin_example1Fun_zero`, `Optimization.example1ThirdDerivBound`,
  `Optimization.example1ThirdDerivBound_frobenius`,
  `Optimization.example1Fun_hasLipschitzHessianOn`,
  `Optimization.example1_cubicUnderestimator_eq`, `Optimization.example1_isValidUnderestimator`,
  `Optimization.example1_isEdgeConcave`, `Optimization.example1_cecuVertexLowerBound_eq`,
  `Optimization.dataProfile`, `Optimization.dataProfile_def`,
  `Optimization.dataProfile_eq_zero_of_empty`, `Optimization.dataProfile_eq_one_of_forall_le`,
  `Optimization.dataProfile_nonneg`, `Optimization.dataProfile_le_one`,
  `Optimization.dataProfile_mono`, `Optimization.dataProfile_le_of_exists_unsolved`.
## Source correspondence
From `Main_format.tex`:
- `\label{alg:bnb}`: `Optimization.BranchBoundState`, `Optimization.bnbInit`,
  `Optimization.bnbStep`, `Optimization.bnbShouldContinue`, `Optimization.BranchBoundInvariant`,
  `Optimization.bnb_iterate_invariant`, `Optimization.bnb_termination_gap`,
  `Optimization.bisect_diam_sq_le`, `Optimization.exactCubicLowerBound_subbox_gap`.
- `\label{alg:lowerbound}`: `Optimization.cecuVertexLowerBound`,
  `Optimization.cecuVertexLowerBound_le_of_diag_nonpos`,
  `Optimization.not_cecuVertexLowerBound_valid`, `Optimization.exactCubicLowerBound`,
  `Optimization.diagTruncCubicUnderestimator`, `Optimization.repairedVertexLowerBound`.
- `\label{subsec:lipschitz_estimation}`, `\label{eq:Lipschitz_upper_bound}`:
  `Optimization.frobeniusThirdDerivBound`, `Optimization.hasLipschitzHessianOn_of_thirdDeriv_bound`,
  `Optimization.exactHessianLipQuotient`, `Optimization.exactHessianLipQuotient_le_frobeniusBound`.
- `\label{ex:cubic_underestimator}`: `Optimization.example1Box`, `Optimization.example1Fun`,
  `Optimization.example1Fun_hasLipschitzHessianOn`, `Optimization.example1_cubicUnderestimator_eq`,
  `Optimization.example1_isValidUnderestimator`, `Optimization.example1_isEdgeConcave`,
  `Optimization.example1_cecuVertexLowerBound_eq`.
- `\label{eq:dataprofile}`: `Optimization.dataProfile`; Sections 6.1–6.3 (`MATLAB`/`GAMS`/`CONOPT`/
  `GiNaC` empirical benchmarks) are outside formalization scope.

## Formalization Notes

- **Section 5**: Algorithm 2 sets `Θ` via
  `Optimization.paperEdgeConcaveThetaThreshold` and returns the
  vertex minimum of `Optimization.cubicUnderestimator`, which fails edge-concavity when any
  diagonal Hessian entry at the midpoint is positive. On `P = [-1, 1]^2` with
  `f(y) = 10 * (y 0)^2 + (y 0)^3 / 6` (`HasLipschitzHessianOn 1 f P`), Algorithm 2 computes
  `Θ = 12 / Real.sqrt 8` and `cecuVertexLowerBound f P 1 = 8 > 0 = f P.midpoint`
  (`Optimization.not_cecuVertexLowerBound_valid`). Algorithm 2 is valid when all diagonal Hessian
  entries at `P.midpoint` are nonpositive (`Optimization.cecuVertexLowerBound_le_of_diag_nonpos`),
  and is repaired unconditionally by `Optimization.exactCubicLowerBound` and
  `Optimization.repairedVertexLowerBound`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Optimization

/-! ### Private Helpers for Higher-Order Directional Derivatives -/

private lemma hasDerivAt_seg_coord {n : ℕ} (x v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ (x + t • v) i) (v i) 0 := by
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)

private lemma fderiv_and_second_of_scalar_derivs {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {d1 : E → E → ℝ} (hd1 : ∀ x v, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (d1 x v) 0)
    {d2 : E → E → E → ℝ}
    (hd2 : ∀ x v₁ v₂, HasDerivAt (fun t : ℝ ↦ d1 (x + t • v₁) v₂) (d2 x v₁ v₂) 0) :
    (∀ x v, fderiv ℝ f x v = d1 x v) ∧
      (∀ x v₁ v₂, fderiv ℝ (fderiv ℝ f) x v₁ v₂ = d2 x v₁ v₂) := by
  have hseg : ∀ x v : E, HasDerivAt (fun t : ℝ ↦ x + t • v) v (0 : ℝ) := fun x v ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf1 : ∀ x v₂, fderiv ℝ f x v₂ = d1 x v₂ := fun x v₂ ↦ by
    have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v₂) := by
      simpa using ((hf.differentiable (by norm_num)) x).hasFDerivAt
    exact (hfd.comp_hasDerivAt (0 : ℝ) (hseg x v₂)).unique (hd1 x v₂)
  refine ⟨hf1, fun x v₁ v₂ ↦ ?_⟩
  have hfd1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v₁) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
    simpa using ((h1.differentiable one_ne_zero) x).hasFDerivAt
  let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v₂
  have hline : HasDerivAt (fun t : ℝ ↦ d1 (x + t • v₁) v₂)
      (fderiv ℝ (fderiv ℝ f) x v₁ v₂) (0 : ℝ) := by
    simpa [Function.comp_def, ev, hf1] using
      ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hfd1.comp_hasDerivAt (0 : ℝ) (hseg x v₁))
  exact hline.unique (hd2 x v₁ v₂)

private lemma iteratedFDeriv_three_of_scalar_derivs {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    {d1 : E → E → ℝ} (hd1 : ∀ x v, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (d1 x v) 0)
    {d2 : E → E → E → ℝ}
    (hd2 : ∀ x v₁ v₂, HasDerivAt (fun t : ℝ ↦ d1 (x + t • v₁) v₂) (d2 x v₁ v₂) 0)
    {d3 : E → E → E → E → ℝ}
    (hd3 : ∀ x v₀ v₁ v₂, HasDerivAt (fun t : ℝ ↦ d2 (x + t • v₀) v₁ v₂) (d3 x v₀ v₁ v₂) 0)
    (z v₀ v₁ v₂ : E) :
    iteratedFDeriv ℝ 3 f z ![v₀, v₁, v₂] = d3 z v₀ v₁ v₂ := by
  have hseg : ∀ x v : E, HasDerivAt (fun t : ℝ ↦ x + t • v) v (0 : ℝ) := fun x v ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h12 := fderiv_and_second_of_scalar_derivs (hf.of_le (by norm_num)) hd1 hd2
  have hf2 : ∀ x, iteratedFDeriv ℝ 2 f x ![v₁, v₂] = d2 x v₁ v₂ := fun x ↦ by
    rw [iteratedFDeriv_two_apply, h12.2]; rfl
  rw [iteratedFDeriv_succ_apply_left, show Fin.tail ![v₀, v₁, v₂] = ![v₁, v₂] from rfl]
  have hfd2 : HasFDerivAt (iteratedFDeriv ℝ 2 f) (fderiv ℝ (iteratedFDeriv ℝ 2 f) z)
      (z + (0 : ℝ) • v₀) := by
    simpa using (hf.differentiable_iteratedFDeriv (by norm_num) z).hasFDerivAt
  let ev : (E [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v₁, v₂]
  have hline : HasDerivAt (fun t : ℝ ↦ d2 (z + t • v₀) v₁ v₂)
      (fderiv ℝ (iteratedFDeriv ℝ 2 f) z v₀ ![v₁, v₂]) (0 : ℝ) := by
    simpa [Function.comp_def, ev, hf2] using
      ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hfd2.comp_hasDerivAt (0 : ℝ) (hseg z v₀))
  exact hline.unique (hd3 z v₀ v₁ v₂)

private lemma fderivWithin_two_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} {x : E} (hf : ContDiff ℝ 2 f) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    fderivWithin ℝ f s x = fderiv ℝ f x ∧
      fderivWithin ℝ (fderivWithin ℝ f s) s x = fderiv ℝ (fderiv ℝ f) x := by
  have hfd1 : ∀ z ∈ s, fderivWithin ℝ f s z = fderiv ℝ f z := fun z hz ↦
    ((hf.differentiable (by norm_num)) z).fderivWithin (hs z hz)
  have hf1_diff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((contDiff_succ_iff_fderiv.mp hf).2.2.differentiable one_ne_zero) x
  have hev : fderivWithin ℝ f s =ᶠ[𝓝[s] x] fderiv ℝ f := eventually_nhdsWithin_of_forall hfd1
  have hfd2 : HasFDerivWithinAt (fderivWithin ℝ f s) (fderiv ℝ (fderiv ℝ f) x) s x :=
    hf1_diff.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hev (hfd1 x hx)
  exact ⟨hfd1 x hx, hfd2.fderivWithin (hs x hx)⟩

/-! ### Subsection 5.1: Hessian Lipschitz Estimation -/

section LipschitzEstimation

/-- Frobenius-norm bound `√(∑_{i,j,k} (U i j k) ^ 2)` on a coordinate third-derivative tensor `U`.
-/
def frobeniusThirdDerivBound {n : ℕ} (U : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (U i j k) ^ 2)

/-- Definitional unfolding of `Optimization.frobeniusThirdDerivBound`. -/
theorem frobeniusThirdDerivBound_def {n : ℕ} (U : Fin n → Fin n → Fin n → ℝ) :
    frobeniusThirdDerivBound U =
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (U i j k) ^ 2) := rfl

/-- Nonnegativity of `Optimization.frobeniusThirdDerivBound`. -/
theorem frobeniusThirdDerivBound_nonneg {n : ℕ} (U : Fin n → Fin n → Fin n → ℝ) :
    0 ≤ frobeniusThirdDerivBound U := Real.sqrt_nonneg _

/-- If `f` is `C^3` on a strict hyperbox `P` and its coordinate third partial derivatives on `P`
are bounded in absolute value by `U i j k`, then `f` has `frobeniusThirdDerivBound U`-Lipschitz
Hessian on `P`. -/
theorem hasLipschitzHessianOn_of_thirdDeriv_bound {n : ℕ} {P : Hyperbox n}
    (hP : P.IsStrict) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf3 : ContDiffOn ℝ 3 f (P : Set (EuclideanSpace ℝ (Fin n))))
    (U : Fin n → Fin n → Fin n → ℝ)
    (hU : ∀ z ∈ P, ∀ i j k : Fin n,
      |iteratedFDerivWithin ℝ 3 f (P : Set (EuclideanSpace ℝ (Fin n))) z
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ),
          EuclideanSpace.single k (1 : ℝ)]| ≤ U i j k) :
    TauCeti.HasLipschitzHessianOn (frobeniusThirdDerivBound U) f
      (P : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [frobeniusThirdDerivBound_def]
  refine TauCeti.HasLipschitzHessianOn.of_contDiffOn_three_bound P.convex (P.uniqueDiffOn hP)
    hf3 U fun z hz i j k ↦ le_of_eq_of_le ?_ (hU z hz i j k)
  congr 2; exact funext fun r ↦ by fin_cases r <;> rfl

section ExactQuotient

open scoped Matrix.Norms.L2Operator

/-- Exact Hessian Lipschitz quotient on a hyperbox `P` (returning `0` if empty). -/
def exactHessianLipQuotient {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (P : Hyperbox n) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
    r = ‖TauCeti.hessianMatrixWithin f P x - TauCeti.hessianMatrixWithin f P y‖ / ‖x - y‖}

/-- Definitional unfolding of `Optimization.exactHessianLipQuotient`. -/
theorem exactHessianLipQuotient_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (P : Hyperbox n) :
    exactHessianLipQuotient f P = sSup {r : ℝ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      r = ‖TauCeti.hessianMatrixWithin f P x - TauCeti.hessianMatrixWithin f P y‖ / ‖x - y‖} :=
  rfl

/-- Nonnegativity of `Optimization.exactHessianLipQuotient`. -/
theorem exactHessianLipQuotient_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : Hyperbox n) : 0 ≤ exactHessianLipQuotient f P := by
  rw [exactHessianLipQuotient_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Boundedness above of the Hessian Lipschitz quotient set under `HasLipschitzHessianOn L f P`.
-/
theorem exactHessianLipQuotient_bddAbove_of_hasLipschitzHessianOn {n : ℕ} {P : Hyperbox n}
    {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n)))) :
    BddAbove {r : ℝ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      r = ‖TauCeti.hessianMatrixWithin f P x - TauCeti.hessianMatrixWithin f P y‖ /
        ‖x - y‖} :=
  ⟨L, fun _ ⟨_, hx, _, hy, hne, hr⟩ ↦ hr ▸ (div_le_iff₀ (norm_sub_pos_iff.mpr hne)).mpr
    (l2OpNorm_hessianMatrixWithin_sub_le hLip hx hy)⟩

/-- Any Lipschitz Hessian constant `L` on `P` dominates `Optimization.exactHessianLipQuotient f P`.
-/
theorem exactHessianLipQuotient_le_of_hasLipschitzHessianOn {n : ℕ} {P : Hyperbox n}
    {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n)))) :
    exactHessianLipQuotient f P ≤ L := by
  rw [exactHessianLipQuotient_def]
  exact Real.sSup_le (fun _ ⟨_, hx, _, hy, hne, hr⟩ ↦ hr ▸
    (div_le_iff₀ (norm_sub_pos_iff.mpr hne)).mpr (l2OpNorm_hessianMatrixWithin_sub_le hLip hx hy))
    hLip.nonneg

/-- When `f` is `C^2` on `P` and the quotient set is bounded above,
`Optimization.exactHessianLipQuotient f P` is itself a valid Hessian Lipschitz constant on `P`. -/
theorem hasLipschitzHessianOn_exactHessianLipQuotient {n : ℕ} {P : Hyperbox n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 2 f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      r = ‖TauCeti.hessianMatrixWithin f P x - TauCeti.hessianMatrixWithin f P y‖ /
        ‖x - y‖}) :
    TauCeti.HasLipschitzHessianOn (exactHessianLipQuotient f P) f
      (P : Set (EuclideanSpace ℝ (Fin n))) := by
  refine hasLipschitzHessianOn_of_l2OpNorm_hessianMatrixWithin
    (exactHessianLipQuotient_nonneg f P) hf fun x hx y hy ↦ ?_
  rcases eq_or_ne x y with rfl | hne
  · simp [sub_self]
  · exact (div_le_iff₀ (norm_sub_pos_iff.mpr hne)).mp
      (by rw [exactHessianLipQuotient_def]; exact le_csSup hbdd ⟨x, hx, y, hy, hne, rfl⟩)

/-- The exact Hessian Lipschitz quotient over a strict hyperbox `P` is bounded above by
`Optimization.frobeniusThirdDerivBound U`. -/
theorem exactHessianLipQuotient_le_frobeniusBound {n : ℕ} {P : Hyperbox n}
    (hP : P.IsStrict) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf3 : ContDiffOn ℝ 3 f (P : Set (EuclideanSpace ℝ (Fin n)))) (U : Fin n → Fin n → Fin n → ℝ)
    (hU : ∀ z ∈ P, ∀ i j k : Fin n,
      |iteratedFDerivWithin ℝ 3 f (P : Set (EuclideanSpace ℝ (Fin n))) z
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ),
          EuclideanSpace.single k (1 : ℝ)]| ≤ U i j k) :
    exactHessianLipQuotient f P ≤ frobeniusThirdDerivBound U :=
  exactHessianLipQuotient_le_of_hasLipschitzHessianOn
    (hasLipschitzHessianOn_of_thirdDeriv_bound hP hf3 U hU)

end ExactQuotient

end LipschitzEstimation

/-! ### Algorithm 2, Counterexample, and Repaired Valid Lower Bounds -/

section LowerBoundAlgorithm

/-- Vertex minimum of `Optimization.cubicUnderestimator` centered at `P.midpoint` with parameter
`Optimization.paperEdgeConcaveThetaThreshold L f P P.midpoint`. -/
def cecuVertexLowerBound {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (P : Hyperbox n) (L : ℝ) : ℝ :=
  P.vertexFinset.inf' P.vertexFinset_nonempty
    (cubicUnderestimator f P (paperEdgeConcaveThetaThreshold L f P P.midpoint) P.midpoint)

/-- Definitional unfolding of `Optimization.cecuVertexLowerBound`. -/
theorem cecuVertexLowerBound_def {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (P : Hyperbox n) (L : ℝ) :
    cecuVertexLowerBound f P L = P.vertexFinset.inf' P.vertexFinset_nonempty
      (cubicUnderestimator f P (paperEdgeConcaveThetaThreshold L f P P.midpoint) P.midpoint) := rfl

/-- When `0 ≤ L` and diagonal entries of `TauCeti.hessianMatrixWithin f P x` are `≤ 0`,
`Optimization.paperEdgeConcaveThetaThreshold L f P x` equals `L`. -/
theorem paperEdgeConcaveThetaThreshold_eq_of_diag_nonpos {n : ℕ} [NeZero n] {L : ℝ}
    (hL : 0 ≤ L) (f : EuclideanSpace ℝ (Fin n) → ℝ) (P : Hyperbox n)
    (x : EuclideanSpace ℝ (Fin n))
    (hdiag : ∀ i : Fin n, TauCeti.hessianMatrixWithin f P x i i ≤ 0) :
    paperEdgeConcaveThetaThreshold L f P x = L := by
  rw [paperEdgeConcaveThetaThreshold_def]
  have hdiv : maxDiagHessianWithin f P x /
      Metric.diam (P : Set (EuclideanSpace ℝ (Fin n))) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (maxDiagHessianWithin_le_iff.mpr hdiag) Metric.diam_nonneg
  exact max_eq_left (by nlinarith)

/-- Pointwise lower-bound validity of `Optimization.cecuVertexLowerBound` on a strict hyperbox `P`
when all diagonal Hessian entries at `P.midpoint` are nonpositive. -/
theorem cecuVertexLowerBound_le_of_diag_nonpos {n : ℕ} [NeZero n] {P : Hyperbox n} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hdiag : ∀ i : Fin n, TauCeti.hessianMatrixWithin f P P.midpoint i i ≤ 0)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ P) : cecuVertexLowerBound f P L ≤ f y := by
  rw [cecuVertexLowerBound_def]
  exact cubicUnderestimator_vertex_inf'_le hP hLip
    (by rw [paperEdgeConcaveThetaThreshold_def]; exact le_max_left _ _) P.midpoint_mem hy hdiag

/-- Infimum validity of `Optimization.cecuVertexLowerBound` on a strict hyperbox `P` when all
diagonal Hessian entries at `P.midpoint` are nonpositive. -/
theorem cecuVertexLowerBound_le_sInf_of_diag_nonpos {n : ℕ} [NeZero n] {P : Hyperbox n} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hdiag : ∀ i : Fin n, TauCeti.hessianMatrixWithin f P P.midpoint i i ≤ 0) :
    cecuVertexLowerBound f P L ≤ sInf (f '' (P : Set (EuclideanSpace ℝ (Fin n)))) :=
  le_csInf (P.nonempty.image f) fun _ ⟨_, hy, hyf⟩ ↦
    hyf ▸ cecuVertexLowerBound_le_of_diag_nonpos hP hLip hdiag hy

/-- Counterexample refuting unconditional lower-bound validity of
`Optimization.cecuVertexLowerBound`: on `P = [-1, 1]^2` with `f(y) = 10 * (y 0)^2 + (y 0)^3 / 6`,
`Optimization.frobeniusThirdDerivBound` gives `HasLipschitzHessianOn 1 f P` via `U 0 0 0 = 1` (and
`0` elsewhere), yet `cecuVertexLowerBound f P 1 = 8 > 0 = f P.midpoint`. -/
theorem not_cecuVertexLowerBound_valid :
    let P : Hyperbox 2 := ⟨fun _ ↦ (-1 : ℝ), fun _ ↦ (1 : ℝ), fun _ ↦ neg_le_self zero_le_one⟩
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 10 * (y 0) ^ 2 + (y 0) ^ 3 / 6
    P.IsStrict ∧ ContDiff ℝ ⊤ f ∧
      TauCeti.HasLipschitzHessianOn 1 f (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      cecuVertexLowerBound f P 1 = 8 ∧ f P.midpoint = 0 ∧
      sInf (f '' (P : Set (EuclideanSpace ℝ (Fin 2)))) < cecuVertexLowerBound f P 1 := by
  let P : Hyperbox 2 := ⟨fun _ ↦ (-1 : ℝ), fun _ ↦ (1 : ℝ), fun _ ↦ neg_le_self zero_le_one⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 10 * (y 0) ^ 2 + (y 0) ^ 3 / 6
  let U : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j k ↦ if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0
  have hP_strict : P.IsStrict := fun _ ↦ by norm_num [P]
  have hf_smooth : ContDiff ℝ ⊤ f := by
    let g₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    change ContDiff ℝ ⊤ (fun y ↦ 10 * (g₀ y) ^ 2 + (g₀ y) ^ 3 / 6); fun_prop
  have hf3 : ContDiff ℝ 3 f := hf_smooth.of_le le_top
  have hd1 : ∀ x v : EuclideanSpace ℝ (Fin 2),
      HasDerivAt (fun t : ℝ ↦ f (x + t • v)) ((20 * x 0 + (x 0) ^ 2 / 2) * v 0) 0 := fun x v ↦ by
    have hlin := hasDerivAt_seg_coord x v 0
    exact (((hlin.pow 2).const_mul 10).add ((hlin.pow 3).div_const 6)).congr_deriv
      (by simp only [zero_smul, add_zero, Nat.cast_ofNat]; ring)
  have hd2 : ∀ x v₁ v₂ : EuclideanSpace ℝ (Fin 2),
      HasDerivAt (fun t : ℝ ↦ (20 * (x + t • v₁) 0 + ((x + t • v₁) 0) ^ 2 / 2) * v₂ 0)
        ((20 + x 0) * v₁ 0 * v₂ 0) 0 := fun x v₁ v₂ ↦ by
    have hlin := hasDerivAt_seg_coord x v₁ 0
    exact (((hlin.const_mul 20).add ((hlin.pow 2).div_const 2)).mul_const (v₂ 0)).congr_deriv
      (by simp only [zero_smul, add_zero, Nat.cast_ofNat]; ring)
  have hd3 : ∀ x v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2),
      HasDerivAt (fun t : ℝ ↦ (20 + (x + t • v₀) 0) * v₁ 0 * v₂ 0) (v₀ 0 * v₁ 0 * v₂ 0) 0 :=
    fun x v₀ v₁ v₂ ↦ (((hasDerivAt_seg_coord x v₀ 0).const_add 20).mul_const (v₁ 0)).mul_const _
  have hU_frob : frobeniusThirdDerivBound U = 1 := by
    rw [frobeniusThirdDerivBound_def, show (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      (U i j k) ^ 2) = 1 by simp only [Fin.sum_univ_two, U]; norm_num, Real.sqrt_one]
  have hLip : TauCeti.HasLipschitzHessianOn 1 f (P : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hU_frob]
    refine hasLipschitzHessianOn_of_thirdDeriv_bound hP_strict hf3.contDiffOn U fun z hz i j k ↦ ?_
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (P.uniqueDiffOn hP_strict) hf3.contDiffAt hz,
      iteratedFDeriv_three_of_scalar_derivs hf3 hd1 hd2 hd3]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [U]
  have hmid : P.midpoint = 0 := by ext i; simp [P, Hyperbox.midpoint_apply]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P := hmid ▸ P.midpoint_mem
  have hderivs := fderiv_and_second_of_scalar_derivs (hf_smooth.of_le le_top) hd1 hd2
  have hfd_w := fderivWithin_two_eq_fderiv (hf_smooth.of_le le_top)
    (P.uniqueDiffOn hP_strict) h0_mem
  have hgrad0 : gradientWithin f P 0 = 0 := by
    ext i; rw [gradientWithin_apply, hfd_w.1, hderivs.1]; simp [PiLp.zero_apply]
  have hhess : ∀ i j : Fin 2, TauCeti.hessianMatrixWithin f P 0 i j =
      if i = 0 ∧ j = 0 then 20 else 0 := fun i j ↦ by
    rw [hessianMatrixWithin_apply_eq_fderivWithin (P.uniqueDiffOn hP_strict _ h0_mem),
      hfd_w.2, hderivs.2]
    fin_cases i <;> fin_cases j <;> simp [PiLp.zero_apply]
  have hhess_op0 : ∀ w : EuclideanSpace ℝ (Fin 2),
      ⟪TauCeti.hessianOperatorWithin f P 0 w, w⟫_ℝ = 20 * (w 0) ^ 2 := fun w ↦ by
    rw [TauCeti.inner_hessianOperatorWithin_left (P.uniqueDiffOn hP_strict _ h0_mem),
      hfd_w.2, hderivs.2]; simp [PiLp.zero_apply]; ring
  have hmax_diag : maxDiagHessianWithin f P 0 = 20 := by
    refine le_antisymm ?_ ?_
    · rw [maxDiagHessianWithin_le_iff, Fin.forall_fin_two, hhess 0 0, hhess 1 1]; norm_num
    · have h00 := hhess 0 0
      simp only [and_self, ↓reduceIte] at h00
      exact h00 ▸ hessianMatrixWithin_diag_le_maxDiagHessianWithin f P 0 0
  have hdiam : Metric.diam (P : Set (EuclideanSpace ℝ (Fin 2))) = Real.sqrt 8 := by
    rw [P.diam_eq_sqrt]; congr 1; simp [P]; norm_num
  have hthresh : paperEdgeConcaveThetaThreshold 1 f P 0 = 12 / Real.sqrt 8 := by
    rw [paperEdgeConcaveThetaThreshold_def, hmax_diag, hdiam]
    have hlt : (1 : ℝ) < (3 / 5 : ℝ) * (20 / Real.sqrt 8) := by
      have hsq : Real.sqrt 8 < 12 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hpos : 0 < Real.sqrt 8 := by positivity
      calc (1 : ℝ) = Real.sqrt 8 / Real.sqrt 8 := (div_self hpos.ne').symm
        _ < 12 / Real.sqrt 8 := div_lt_div_of_pos_right hsq hpos
        _ = (3 / 5 : ℝ) * (20 / Real.sqrt 8) := by ring
    rw [max_eq_right hlt.le]; ring
  have hf_mid : f P.midpoint = 0 := by rw [hmid]; simp [f]
  have hvert_val : ∀ v ∈ P.vertexFinset,
      cubicUnderestimator f P (paperEdgeConcaveThetaThreshold 1 f P P.midpoint) P.midpoint v = 8 :=
    fun v hv ↦ by
      have hv_coord := Hyperbox.mem_vertexFinset_iff.mp hv
      have hv0_sq : (v 0) ^ 2 = 1 := by rcases hv_coord 0 with h | h <;> simp [P, h]
      have hv1_sq : (v 1) ^ 2 = 1 := by rcases hv_coord 1 with h | h <;> simp [P, h]
      have hv_cube : ‖v‖ ^ 3 = Real.sqrt 8 := by
        rw [show ‖v‖ = Real.sqrt 2 by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs, hv0_sq, hv1_sq]; norm_num]
        calc (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
          _ = Real.sqrt (2 ^ 2) * Real.sqrt 2 := by
            rw [Real.sq_sqrt (by norm_num), Real.sqrt_sq (by norm_num)]
          _ = Real.sqrt 8 := by rw [← Real.sqrt_mul (by norm_num) 2]; norm_num
      rw [hmid, hthresh, cubicUnderestimator_def, sub_zero, hgrad0, inner_zero_left, add_zero,
        hhess_op0, hv0_sq, hv_cube, show f 0 = 0 by simp [f]]
      have hsqrt_ne : Real.sqrt 8 ≠ 0 := by positivity
      field_simp [hsqrt_ne]; norm_num
  have hcecu : cecuVertexLowerBound f P 1 = 8 := by
    rw [cecuVertexLowerBound_def]; obtain ⟨v, hv⟩ := P.vertexFinset_nonempty
    exact le_antisymm ((Finset.inf'_le _ hv).trans (hvert_val v hv).le)
      (Finset.le_inf' _ _ fun w hw ↦ (hvert_val w hw).ge)
  have hsInf_lt :
      sInf (f '' (P : Set (EuclideanSpace ℝ (Fin 2)))) < cecuVertexLowerBound f P 1 := by
    have hbdd : BddBelow (f '' (P : Set (EuclideanSpace ℝ (Fin 2)))) := ⟨-1, fun _ ⟨y, hy, hyf⟩ ↦ by
      have hy0 := hy 0; have : -1 ≤ (y 0) ^ 3 := by nlinarith [hy0.1, hy0.2, sq_nonneg (y 0)]
      rw [← hyf]; dsimp [f]; linarith [sq_nonneg (y 0)]⟩
    linarith [csInf_le hbdd (Set.mem_image_of_mem f P.midpoint_mem), hf_mid, hcecu]
  exact ⟨hP_strict, hf_smooth, hLip, hcecu, hf_mid, hsInf_lt⟩

/-- Universal negation of unconditional lower-bound validity for
`Optimization.cecuVertexLowerBound`. -/
theorem not_cecuVertexLowerBound_valid_forall :
    ¬ ∀ (n : ℕ) [NeZero n] (P : Hyperbox n) (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ),
      P.IsStrict → 0 < L →
        TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))) →
        cecuVertexLowerBound f P L ≤ sInf (f '' (P : Set (EuclideanSpace ℝ (Fin n)))) := by
  intro hall
  let P : Hyperbox 2 := ⟨fun _ ↦ (-1 : ℝ), fun _ ↦ (1 : ℝ), fun _ ↦ neg_le_self zero_le_one⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 10 * (y 0) ^ 2 + (y 0) ^ 3 / 6
  obtain ⟨hP, _, hLip, _, _, hlt⟩ := not_cecuVertexLowerBound_valid
  exact hlt.not_ge (hall 2 P f 1 hP one_pos hLip)

/-- Exact cubic lower bound on `P`: `sInf (cubicUnderestimator f P Θ P.midpoint '' P)`. -/
def exactCubicLowerBound {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (P : Hyperbox n) (Θ : ℝ) : ℝ :=
  sInf ((cubicUnderestimator f P Θ P.midpoint) '' (P : Set (EuclideanSpace ℝ (Fin n))))
/-- Definitional unfolding of `Optimization.exactCubicLowerBound`. -/
theorem exactCubicLowerBound_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : Hyperbox n) (Θ : ℝ) : exactCubicLowerBound f P Θ =
      sInf ((cubicUnderestimator f P Θ P.midpoint) '' (P : Set (EuclideanSpace ℝ (Fin n)))) := rfl
/-- Boundedness below of `(cubicUnderestimator f P Θ P.midpoint) '' P`. -/
theorem exactCubicLowerBound_bddBelow {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : Hyperbox n) (Θ : ℝ) :
    BddBelow ((cubicUnderestimator f P Θ P.midpoint) '' (P : Set (EuclideanSpace ℝ (Fin n)))) :=
  (P.isCompact.image (continuous_cubicUnderestimator f P Θ P.midpoint)).bddBelow
/-- Attainment of `Optimization.exactCubicLowerBound f P Θ` at a minimizer `y⋆ ∈ P`. -/
theorem exactCubicLowerBound_exists_isMinOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : Hyperbox n) (Θ : ℝ) :
    ∃ y ∈ P, IsMinOn (cubicUnderestimator f P Θ P.midpoint) (P : Set (EuclideanSpace ℝ (Fin n))) y ∧
      exactCubicLowerBound f P Θ = cubicUnderestimator f P Θ P.midpoint y := by
  obtain ⟨y, hy, hy_min⟩ := P.isCompact.exists_isMinOn P.nonempty
    (continuous_cubicUnderestimator f P Θ P.midpoint).continuousOn
  have hleast : IsLeast ((cubicUnderestimator f P Θ P.midpoint) ''
      (P : Set (EuclideanSpace ℝ (Fin n)))) (cubicUnderestimator f P Θ P.midpoint y) :=
    ⟨Set.mem_image_of_mem _ hy, by rintro _ ⟨z, hz, rfl⟩; exact hy_min hz⟩
  exact ⟨y, hy, hy_min, by rw [exactCubicLowerBound_def, hleast.csInf_eq]⟩

/-- Unconditional pointwise lower-bound validity of `Optimization.exactCubicLowerBound`. -/
theorem exactCubicLowerBound_le {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ P) :
    exactCubicLowerBound f P Θ ≤ f y := by
  rw [exactCubicLowerBound_def]
  exact (csInf_le (exactCubicLowerBound_bddBelow f P Θ) (Set.mem_image_of_mem _ hy)).trans
    (cubicUnderestimator_le hP hLip hΘ P.midpoint_mem hy)

/-- Unconditional infimum validity of `Optimization.exactCubicLowerBound`. -/
theorem exactCubicLowerBound_le_sInf {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) : exactCubicLowerBound f P Θ ≤ sInf (f '' (P : Set (EuclideanSpace ℝ (Fin n)))) :=
  le_csInf (P.nonempty.image f) fun _ ⟨_, hy, hyf⟩ ↦ hyf ▸ exactCubicLowerBound_le hP hLip hΘ hy

/-- Cubic relaxation gap for `Optimization.exactCubicLowerBound` centered at `P.midpoint`. -/
theorem sInf_sub_exactCubicLowerBound_le {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) :
    sInf (f '' (P : Set (EuclideanSpace ℝ (Fin n)))) - exactCubicLowerBound f P Θ ≤
      ((L + Θ) / 48) * Metric.diam (P : Set (EuclideanSpace ℝ (Fin n))) ^ 3 := by
  obtain ⟨y, hy, _, hy_eq⟩ := exactCubicLowerBound_exists_isMinOn f P Θ
  have hbdd : BddBelow (f '' (P : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨exactCubicLowerBound f P Θ, fun _ ⟨_, hz, hzf⟩ ↦ hzf ▸ exactCubicLowerBound_le hP hLip hΘ hz⟩
  have hsInf_le := csInf_le hbdd (Set.mem_image_of_mem f hy)
  have hgap := (f_sub_cubicUnderestimator_bounds hP hLip hΘ P.midpoint_mem hy).2
  have hdist : ‖y - P.midpoint‖ ≤ Metric.diam (P : Set (EuclideanSpace ℝ (Fin n))) / 2 := by
    rw [P.midpoint_def]; exact norm_sub_midpoint_le_half_diam P.lower_le hy
  have hLΘ : 0 ≤ L + Θ := by linarith [hLip.nonneg]
  have hcube := pow_le_pow_left₀ (norm_nonneg _) hdist 3
  calc sInf (f '' (P : Set (EuclideanSpace ℝ (Fin n)))) - exactCubicLowerBound f P Θ
      ≤ f y - cubicUnderestimator f P Θ P.midpoint y := by linarith
    _ ≤ ((L + Θ) / 6) * ‖y - P.midpoint‖ ^ 3 := hgap
    _ ≤ ((L + Θ) / 6) * (Metric.diam (P : Set (EuclideanSpace ℝ (Fin n))) / 2) ^ 3 :=
        mul_le_mul_of_nonneg_left hcube (by positivity)
    _ = ((L + Θ) / 48) * Metric.diam (P : Set (EuclideanSpace ℝ (Fin n))) ^ 3 := by ring

/-- Diagonally truncated cubic underestimator: subtracts positive diagonal quadratic terms. -/
def diagTruncCubicUnderestimator {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (Θ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  cubicUnderestimator f s Θ x y -
    (1 / 2 : ℝ) * ∑ i : Fin n, max (TauCeti.hessianMatrixWithin f s x i i) 0 * (y i - x i) ^ 2

/-- Definitional unfolding of `Optimization.diagTruncCubicUnderestimator`. -/
theorem diagTruncCubicUnderestimator_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (Θ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    diagTruncCubicUnderestimator f s Θ x y = cubicUnderestimator f s Θ x y - (1 / 2 : ℝ) *
      ∑ i : Fin n, max (TauCeti.hessianMatrixWithin f s x i i) 0 * (y i - x i) ^ 2 := rfl

/-- Pointwise dominance `diagTruncCubicUnderestimator ≤ cubicUnderestimator`. -/
theorem diagTruncCubicUnderestimator_le_cubicUnderestimator {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (s : Set (EuclideanSpace ℝ (Fin n))) (Θ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    diagTruncCubicUnderestimator f s Θ x y ≤ cubicUnderestimator f s Θ x y := by
  rw [diagTruncCubicUnderestimator_def]
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, max (TauCeti.hessianMatrixWithin f s x i i) 0 *
      (y i - x i) ^ 2 := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_max_right _ _) (sq_nonneg _))
  linarith

/-- Agreement with `cubicUnderestimator` when diagonal Hessian entries at `x` are nonpositive. -/
theorem diagTruncCubicUnderestimator_eq_cubicUnderestimator_of_diag_nonpos {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (s : Set (EuclideanSpace ℝ (Fin n))) (Θ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hdiag : ∀ i : Fin n, TauCeti.hessianMatrixWithin f s x i i ≤ 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    diagTruncCubicUnderestimator f s Θ x y = cubicUnderestimator f s Θ x y := by
  rw [diagTruncCubicUnderestimator_def, show (∑ i : Fin n,
      max (TauCeti.hessianMatrixWithin f s x i i) 0 * (y i - x i) ^ 2) = 0 from
    Finset.sum_eq_zero fun i _ ↦ by rw [max_eq_right (hdiag i), zero_mul], mul_zero, sub_zero]

/-- Validity of `Optimization.diagTruncCubicUnderestimator` on a strict hyperbox `P` for `L ≤ Θ`.
-/
theorem diagTruncCubicUnderestimator_le {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P) (hy : y ∈ P) :
    diagTruncCubicUnderestimator f P Θ x y ≤ f y :=
  (diagTruncCubicUnderestimator_le_cubicUnderestimator f P Θ x y).trans
    (cubicUnderestimator_le hP hLip hΘ hx hy)

private lemma toLp_update_sub_eq_add_smul' {n : ℕ} (y x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (t : ℝ) :
    WithLp.toLp 2 (Function.update y.ofLp i t) - x =
      (WithLp.toLp 2 (Function.update y.ofLp i (0 : ℝ)) - x) +
        t • EuclideanSpace.single i (1 : ℝ) := by
  classical
  ext j; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hj : j = i
  · subst hj; simp; ring
  · simp [hj]

/-- Unconditional edge-concavity of `Optimization.diagTruncCubicUnderestimator f P Θ x` on `P`
whenever `0 ≤ Θ` (without requiring nonpositive diagonal Hessian entries at `x`). -/
theorem isEdgeConcaveOn_diagTruncCubicUnderestimator {n : ℕ} (P : Hyperbox n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsEdgeConcaveOn P.lower P.upper (diagTruncCubicUnderestimator f P Θ x) := by
  classical
  let g := gradientWithin f P x; let H := TauCeti.hessianOperatorWithin f P x
  let p : Fin n → ℝ := fun i ↦ max (TauCeti.hessianMatrixWithin f P x i i) 0
  have haff := isEdgeConcaveOn_affine P.lower P.upper (f x - ⟪g, x⟫_ℝ) g
  have hcub := (isEdgeConcaveOn_neg_norm_cube P.lower P.upper x).smul_nonneg
    (by positivity : 0 ≤ Θ / 6)
  have hquad : IsEdgeConcaveOn P.lower P.upper
      (fun y ↦ (1 / 2 : ℝ) * ⟪H (y - x), y - x⟫_ℝ -
        (1 / 2 : ℝ) * ∑ i : Fin n, p i * (y i - x i) ^ 2) := by
    rw [isEdgeConcaveOn_iff]; intro y _ i
    refine ⟨convex_Icc _ _, fun s _ t _ α β hα hβ hαβ ↦ ?_⟩
    let v := WithLp.toLp 2 (Function.update y.ofLp i (0 : ℝ)) - x
    let e := EuclideanSpace.single i (1 : ℝ)
    let Coff := ∑ j ∈ Finset.univ.erase i, p j * (y j - x j) ^ 2
    let a' := TauCeti.hessianMatrixWithin f P x i i - p i
    let c₀ := (1 / 2 : ℝ) * ⟪H v, v⟫_ℝ - (1 / 2 : ℝ) * Coff - (1 / 2 : ℝ) * p i * (x i) ^ 2
    let c₁ := (1 / 2 : ℝ) * (⟪H v, e⟫_ℝ + ⟪H e, v⟫_ℝ) + p i * x i
    have hform : ∀ r : ℝ, (1 / 2 : ℝ) * ⟪H (WithLp.toLp 2 (Function.update y.ofLp i r) - x),
            WithLp.toLp 2 (Function.update y.ofLp i r) - x⟫_ℝ - (1 / 2 : ℝ) * ∑ j : Fin n,
          p j * ((WithLp.toLp 2 (Function.update y.ofLp i r)) j - x j) ^ 2 =
          c₀ + c₁ * r + ((1 / 2 : ℝ) * a') * r ^ 2 := fun r ↦ by
      have hH : (1 / 2 : ℝ) * ⟪H (WithLp.toLp 2 (Function.update y.ofLp i r) - x),
            WithLp.toLp 2 (Function.update y.ofLp i r) - x⟫_ℝ =
          (1 / 2 : ℝ) * ⟪H v, v⟫_ℝ + ((1 / 2 : ℝ) * (⟪H v, e⟫_ℝ + ⟪H e, v⟫_ℝ)) * r +
            ((1 / 2 : ℝ) * TauCeti.hessianMatrixWithin f P x i i) * r ^ 2 := by
        rw [toLp_update_sub_eq_add_smul' y x i r, map_add, map_smul, inner_add_left,
          inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, TauCeti.hessianMatrixWithin_apply]; ring
      have hsum : ∑ j : Fin n, p j *
            ((WithLp.toLp 2 (Function.update y.ofLp i r)) j - x j) ^ 2 =
          p i * (r - x i) ^ 2 + Coff := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1; · simp [Function.update_self]
        · exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      rw [hH, hsum]; dsimp [c₀, c₁, a']; ring
    simp only [smul_eq_mul, hform]
    have hlin : α * (c₀ + c₁ * s) + β * (c₀ + c₁ * t) = c₀ + c₁ * (α * s + β * t) := by
      linear_combination c₀ * hαβ
    have hsq : α * s ^ 2 + β * t ^ 2 - (α * s + β * t) ^ 2 = α * β * (s - t) ^ 2 := by
      calc α * s ^ 2 + β * t ^ 2 - (α * s + β * t) ^ 2
          = α * (α + β) * s ^ 2 + β * (α + β) * t ^ 2 - (α * s + β * t) ^ 2 := by
            rw [hαβ, mul_one, mul_one]
        _ = α * β * (s - t) ^ 2 := by ring
    have hai : (1 / 2 : ℝ) * a' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (le_max_left _ _))
    nlinarith [hlin, hsq, mul_nonpos_of_nonpos_of_nonneg hai
      (mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (s - t)))]
  have heq : diagTruncCubicUnderestimator f P Θ x = fun y ↦ ((f x - ⟪g, x⟫_ℝ) + ⟪g, y⟫_ℝ) +
      (((1 / 2 : ℝ) * ⟪H (y - x), y - x⟫_ℝ - (1 / 2 : ℝ) * ∑ i : Fin n, p i * (y i - x i) ^ 2) +
        (Θ / 6) * (-‖y - x‖ ^ 3)) := by
    ext y; rw [diagTruncCubicUnderestimator_def, cubicUnderestimator_def, inner_sub_right]
    dsimp [g, H, p]; ring
  rw [heq]; exact haff.add (hquad.add hcub)

/-- Repaired vertex-minimum lower bound on `P`: minimum over `P.vertexFinset` of
`Optimization.diagTruncCubicUnderestimator f P Θ P.midpoint`. -/
def repairedVertexLowerBound {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : Hyperbox n) (Θ : ℝ) : ℝ :=
  P.vertexFinset.inf' P.vertexFinset_nonempty (diagTruncCubicUnderestimator f P Θ P.midpoint)

/-- Definitional unfolding of `Optimization.repairedVertexLowerBound`. -/
theorem repairedVertexLowerBound_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : Hyperbox n) (Θ : ℝ) : repairedVertexLowerBound f P Θ =
      P.vertexFinset.inf' P.vertexFinset_nonempty (diagTruncCubicUnderestimator f P Θ P.midpoint) :=
  rfl

/-- When `0 ≤ Θ`, `Optimization.repairedVertexLowerBound f P Θ` equals the infimum of
`Optimization.diagTruncCubicUnderestimator f P Θ P.midpoint` over `P`. -/
theorem repairedVertexLowerBound_eq_sInf {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : Hyperbox n) {Θ : ℝ} (hΘ : 0 ≤ Θ) :
    sInf ((diagTruncCubicUnderestimator f P Θ P.midpoint) ''
        (P : Set (EuclideanSpace ℝ (Fin n)))) = repairedVertexLowerBound f P Θ := by
  rw [repairedVertexLowerBound_def]
  exact (isEdgeConcaveOn_diagTruncCubicUnderestimator P f hΘ P.midpoint).sInf_eq_inf'_vertex

/-- Unconditional pointwise validity of `Optimization.repairedVertexLowerBound`. -/
theorem repairedVertexLowerBound_le {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ P) :
    repairedVertexLowerBound f P Θ ≤ f y := by
  rw [repairedVertexLowerBound_def]
  obtain ⟨v, hv, hv_le⟩ := P.exists_vertex_le
    (isEdgeConcaveOn_diagTruncCubicUnderestimator P f (hLip.nonneg.trans hΘ) P.midpoint) hy
  exact (Finset.inf'_le _ hv).trans
    (hv_le.trans (diagTruncCubicUnderestimator_le hP hLip hΘ P.midpoint_mem hy))

/-- Unconditional infimum validity of `Optimization.repairedVertexLowerBound`. -/
theorem repairedVertexLowerBound_le_sInf {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) :
    repairedVertexLowerBound f P Θ ≤ sInf (f '' (P : Set (EuclideanSpace ℝ (Fin n)))) :=
  le_csInf (P.nonempty.image f) fun _ ⟨_, hy, hyf⟩ ↦
    hyf ▸ repairedVertexLowerBound_le hP hLip hΘ hy

/-- Ordering between `Optimization.repairedVertexLowerBound` and
`Optimization.exactCubicLowerBound` for `0 ≤ Θ`. -/
theorem repairedVertexLowerBound_le_exactCubicLowerBound {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (P : Hyperbox n) {Θ : ℝ} (hΘ : 0 ≤ Θ) :
    repairedVertexLowerBound f P Θ ≤ exactCubicLowerBound f P Θ := by
  rw [← repairedVertexLowerBound_eq_sInf f P hΘ, exactCubicLowerBound_def]
  refine le_csInf (P.nonempty.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hbdd : BddBelow ((diagTruncCubicUnderestimator f P Θ P.midpoint) ''
      (P : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine ⟨repairedVertexLowerBound f P Θ, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [repairedVertexLowerBound_def]
    obtain ⟨v, hv, hv_le⟩ := P.exists_vertex_le
      (isEdgeConcaveOn_diagTruncCubicUnderestimator P f hΘ P.midpoint) hz
    exact (Finset.inf'_le _ hv).trans hv_le
  exact (csInf_le hbdd (Set.mem_image_of_mem _ hy)).trans
    (diagTruncCubicUnderestimator_le_cubicUnderestimator f P Θ P.midpoint y)

/-- Agreement of `Optimization.repairedVertexLowerBound f P L` with
`Optimization.cecuVertexLowerBound f P L` when `0 ≤ L` and diagonal Hessian entries at
`P.midpoint` are nonpositive. -/
theorem repairedVertexLowerBound_eq_cecuVertexLowerBound_of_diag_nonpos {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {P : Hyperbox n} {L : ℝ} (hL : 0 ≤ L)
    (hdiag : ∀ i : Fin n, TauCeti.hessianMatrixWithin f P P.midpoint i i ≤ 0) :
    repairedVertexLowerBound f P L = cecuVertexLowerBound f P L := by
  rw [repairedVertexLowerBound_def, cecuVertexLowerBound_def,
    paperEdgeConcaveThetaThreshold_eq_of_diag_nonpos hL f P P.midpoint hdiag]
  congr 1; ext v
  exact diagTruncCubicUnderestimator_eq_cubicUnderestimator_of_diag_nonpos f P L hdiag v

end LowerBoundAlgorithm

/-! ### Algorithm 1: Branch-and-Bound Framework -/

section BranchAndBound

/-- State of the spatial branch-and-bound procedure on `EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure BranchBoundState (n : ℕ) where
  /-- Active subboxes remaining to be explored. -/
  active : List (Hyperbox n)
  /-- Current best feasible point. -/
  incumbent : EuclideanSpace ℝ (Fin n)
  /-- Objective value at the incumbent. -/
  upperBound : ℝ
  /-- Completed iteration counter. -/
  iter : ℕ

/-- Minimum lower bound over `state.active` (`state.upperBound` when `state.active = []`). -/
def activeMinLB {n : ℕ} (lb : Hyperbox n → ℝ) (state : BranchBoundState n) : ℝ := by
  classical
  exact if h : state.active = [] then state.upperBound
  else state.active.toFinset.inf' ((List.toFinset_nonempty_iff state.active).mpr h) lb

/-- When `state.active ≠ []`, `activeMinLB lb state` equals `(state.active.toFinset).inf' _ lb`. -/
theorem activeMinLB_eq_inf' {n : ℕ} (lb : Hyperbox n → ℝ) {state : BranchBoundState n}
    (h : state.active ≠ []) : activeMinLB lb state = by
      classical
      exact state.active.toFinset.inf' ((List.toFinset_nonempty_iff state.active).mpr h) lb := by
  classical
  simp [activeMinLB, h]

/-- Every active subbox `Q ∈ state.active` satisfies `activeMinLB lb state ≤ lb Q`. -/
theorem activeMinLB_le_of_mem {n : ℕ} (lb : Hyperbox n → ℝ) {state : BranchBoundState n}
    {Q : Hyperbox n} (hQ : Q ∈ state.active) : activeMinLB lb state ≤ lb Q := by
  classical
  rw [activeMinLB_eq_inf' lb (List.ne_nil_of_mem hQ)]
  exact Finset.inf'_le lb (List.mem_toFinset.mpr hQ)

/-- When `state.active = []`, `activeMinLB lb state = state.upperBound`. -/
@[simp] theorem activeMinLB_eq_upperBound_of_empty {n : ℕ} (lb : Hyperbox n → ℝ)
    {state : BranchBoundState n} (h : state.active = []) :
    activeMinLB lb state = state.upperBound := by
  classical
  simp [activeMinLB, h]

/-- Extracts a subbox `m ∈ best :: Qs` minimizing `lb` together with the remaining subboxes. -/
def extractMinLBBox {n : ℕ} (lb : Hyperbox n → ℝ) :
    Hyperbox n → List (Hyperbox n) → Hyperbox n × List (Hyperbox n)
  | best, [] => (best, [])
  | best, R :: Rs => by
    classical
    exact if lb R < lb best then let p := extractMinLBBox lb R Rs; (p.1, best :: p.2)
    else let p := extractMinLBBox lb best Rs; (p.1, R :: p.2)

private lemma extractMinLBBox_spec {n : ℕ} (lb : Hyperbox n → ℝ)
    (best : Hyperbox n) (Qs : List (Hyperbox n)) :
    let (m, rest) := extractMinLBBox lb best Qs
    m ∈ best :: Qs ∧ (∀ X ∈ best :: Qs, lb m ≤ lb X) ∧
      (∀ X ∈ rest, X ∈ best :: Qs) ∧ (∀ X ∈ best :: Qs, X = m ∨ X ∈ rest) := by
  classical
  induction Qs generalizing best with
  | nil => simp [extractMinLBBox]
  | cons R Rs ih =>
    simp only [extractMinLBBox]
    split_ifs with hlt
    · obtain ⟨hm_mem, hm_le, hrest_sub, hsplit⟩ := ih R
      refine ⟨List.mem_cons_of_mem best hm_mem, fun X hX ↦ ?_, fun X hX ↦ ?_, fun X hX ↦ ?_⟩
      · rcases List.mem_cons.mp hX with rfl | hX' <;>
          [exact (hm_le R (List.mem_cons_self ..)).trans hlt.le; exact hm_le X hX']
      · rcases List.mem_cons.mp hX with rfl | hX' <;>
          [exact List.mem_cons_self ..; exact List.mem_cons_of_mem best (hrest_sub X hX')]
      · rcases List.mem_cons.mp hX with rfl | hX'
        · exact Or.inr (List.mem_cons_self ..)
        · rcases hsplit X hX' with hxm | hXr <;>
            [exact Or.inl hxm; exact Or.inr (List.mem_cons_of_mem best hXr)]
    · obtain ⟨hm_mem, hm_le, hrest_sub, hsplit⟩ := ih best
      have hle : lb best ≤ lb R := not_lt.mp hlt
      have hm_best := hm_le best (List.mem_cons_self ..)
      refine ⟨?_, fun X hX ↦ ?_, fun X hX ↦ ?_, fun X hX ↦ ?_⟩
      · rcases List.mem_cons.mp hm_mem with h1 | h2
        · rw [h1]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem best (List.mem_cons_of_mem R h2)
      · rcases List.mem_cons.mp hX with rfl | hX'
        · exact hm_best
        · rcases List.mem_cons.mp hX' with rfl | hX'' <;>
            [exact hm_best.trans hle; exact hm_le X (List.mem_cons_of_mem best hX'')]
      · rcases List.mem_cons.mp hX with rfl | hX'
        · exact List.mem_cons_of_mem best (List.mem_cons_self ..)
        · rcases List.mem_cons.mp (hrest_sub X hX') with rfl | hX'' <;>
            [exact List.mem_cons_self ..;
              exact List.mem_cons_of_mem best (List.mem_cons_of_mem R hX'')]
      · rcases List.mem_cons.mp hX with hxb | hX'
        · subst hxb; rcases hsplit X (List.mem_cons_self ..) with hxm | hbr <;>
            [exact Or.inl hxm; exact Or.inr (List.mem_cons_of_mem R hbr)]
        · rcases List.mem_cons.mp hX' with rfl | hX''
          · exact Or.inr (List.mem_cons_self ..)
          · rcases hsplit X (List.mem_cons_of_mem best hX'') with hxm | hxr <;>
              [exact Or.inl hxm; exact Or.inr (List.mem_cons_of_mem R hxr)]

/-- Continuation predicate testing absolute gap, relative gap against `max 1 lb` (`0 < max 1 lb`),
and iteration limit `iter ≤ maxIter`. -/
def bnbShouldContinue (tol : ℝ) (maxIter : ℕ) (upperBound lb : ℝ) (iter : ℕ) : Prop :=
  tol < upperBound - lb ∧ tol < (upperBound - lb) / max 1 lb ∧ iter ≤ maxIter
/-- Definitional unfolding of `Optimization.bnbShouldContinue`. -/
theorem bnbShouldContinue_def (tol : ℝ) (maxIter : ℕ) (upperBound lb : ℝ) (iter : ℕ) :
    bnbShouldContinue tol maxIter upperBound lb iter =
      (tol < upperBound - lb ∧ tol < (upperBound - lb) / max 1 lb ∧ iter ≤ maxIter) := rfl
/-- Characterization of `Optimization.bnbShouldContinue`. -/
@[simp, grind =] theorem bnbShouldContinue_iff (tol : ℝ) (maxIter : ℕ) (upperBound lb : ℝ)
    (iter : ℕ) : bnbShouldContinue tol maxIter upperBound lb iter ↔
      tol < upperBound - lb ∧ tol < (upperBound - lb) / max 1 lb ∧ iter ≤ maxIter := Iff.rfl

/-- Initial branch-and-bound state on hyperbox `P₀` with initial feasible point `x₀`. -/
def bnbInit {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (P₀ : Hyperbox n)
    (x₀ : EuclideanSpace ℝ (Fin n)) : BranchBoundState n :=
  { active := [P₀], incumbent := x₀, upperBound := f x₀, iter := 0 }
@[simp] theorem bnbInit_active {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (P₀ : Hyperbox n)
    (x₀ : EuclideanSpace ℝ (Fin n)) : (bnbInit f P₀ x₀).active = [P₀] := rfl
@[simp] theorem bnbInit_incumbent {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (P₀ : Hyperbox n)
    (x₀ : EuclideanSpace ℝ (Fin n)) : (bnbInit f P₀ x₀).incumbent = x₀ := rfl
@[simp] theorem bnbInit_upperBound {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (P₀ : Hyperbox n)
    (x₀ : EuclideanSpace ℝ (Fin n)) : (bnbInit f P₀ x₀).upperBound = f x₀ := rfl
@[simp] theorem bnbInit_iter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (P₀ : Hyperbox n)
    (x₀ : EuclideanSpace ℝ (Fin n)) : (bnbInit f P₀ x₀).iter = 0 := rfl

/-- Child-subbox incumbent update and fathoming step for `Optimization.BranchBoundState`. -/
def bnbProcessChild {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (lb : Hyperbox n → ℝ)
    (Q : Hyperbox n) (xQ : EuclideanSpace ℝ (Fin n)) (state : BranchBoundState n) :
    BranchBoundState n := by
  classical
  let newInc := if f xQ < state.upperBound then xQ else state.incumbent
  let newUB := if f xQ < state.upperBound then f xQ else state.upperBound
  exact ⟨if lb Q < newUB then Q :: state.active else state.active, newInc, newUB, state.iter⟩

/-- Single spatial branch-and-bound iteration: extracts an active box of minimum `lb`, bisects its
longest edge, updates the incumbent, and prunes fathomed children. -/
def bnbStep {n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin n) → ℝ) (lb : Hyperbox n → ℝ)
    (localPoint : Hyperbox n → EuclideanSpace ℝ (Fin n))
    (state : BranchBoundState n) : BranchBoundState n :=
  match state.active with
  | [] => state
  | Q :: Qs =>
    let split := extractMinLBBox lb Q Qs
    let state₀ : BranchBoundState n := ⟨split.2, state.incumbent, state.upperBound, state.iter⟩
    let state₁ := bnbProcessChild f lb split.1.bisectLeft (localPoint split.1.bisectLeft) state₀
    let state₂ := bnbProcessChild f lb split.1.bisectRight (localPoint split.1.bisectRight) state₁
    { state₂ with iter := state.iter + 1 }

/-- Loop invariant certifying feasibility of `incumbent`, validity of `lb` on active subboxes, and
coverage of all unpruned minimizers over `P₀`. -/
def BranchBoundInvariant {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (lb : Hyperbox n → ℝ)
    (P₀ : Hyperbox n) (state : BranchBoundState n) : Prop :=
  state.incumbent ∈ P₀ ∧ state.upperBound = f state.incumbent ∧
    (∀ Q ∈ state.active, (Q : Set (EuclideanSpace ℝ (Fin n))) ⊆ P₀ ∧ ∀ y ∈ Q, lb Q ≤ f y) ∧
    ∀ x ∈ P₀, (∃ Q ∈ state.active, x ∈ Q) ∨ state.upperBound ≤ f x
/-- Definitional unfolding of `Optimization.BranchBoundInvariant`. -/
theorem branchBoundInvariant_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (lb : Hyperbox n → ℝ)
    (P₀ : Hyperbox n) (state : BranchBoundState n) : BranchBoundInvariant f lb P₀ state =
      (state.incumbent ∈ P₀ ∧ state.upperBound = f state.incumbent ∧
        (∀ Q ∈ state.active, (Q : Set (EuclideanSpace ℝ (Fin n))) ⊆ P₀ ∧ ∀ y ∈ Q, lb Q ≤ f y) ∧
        ∀ x ∈ P₀, (∃ Q ∈ state.active, x ∈ Q) ∨ state.upperBound ≤ f x) := rfl
/-- Characterization of `Optimization.BranchBoundInvariant`. -/
@[simp, grind =] theorem branchBoundInvariant_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (lb : Hyperbox n → ℝ) (P₀ : Hyperbox n) (state : BranchBoundState n) :
    BranchBoundInvariant f lb P₀ state ↔
      state.incumbent ∈ P₀ ∧ state.upperBound = f state.incumbent ∧
        (∀ Q ∈ state.active, (Q : Set (EuclideanSpace ℝ (Fin n))) ⊆ P₀ ∧ ∀ y ∈ Q, lb Q ≤ f y) ∧
        ∀ x ∈ P₀, (∃ Q ∈ state.active, x ∈ Q) ∨ state.upperBound ≤ f x := Iff.rfl

/-- Initialization soundness: `Optimization.bnbInit` satisfies `Optimization.BranchBoundInvariant`
when `x₀ ∈ P₀` and `lb P₀` lower-bounds `f` on `P₀`. -/
theorem bnbInit_invariant {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {lb : Hyperbox n → ℝ}
    {P₀ : Hyperbox n} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ P₀)
    (hlb : ∀ y ∈ P₀, lb P₀ ≤ f y) : BranchBoundInvariant f lb P₀ (bnbInit f P₀ x₀) := by
  refine ⟨hx₀, rfl, fun Q hQ ↦ ?_, fun x hx ↦ Or.inl ⟨P₀, by simp, hx⟩⟩
  simp only [bnbInit_active, List.mem_singleton] at hQ; subst hQ; exact ⟨Subset.rfl, hlb⟩

private lemma bnbProcessChild_spec {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lb : Hyperbox n → ℝ} {P₀ Q : Hyperbox n} {xQ : EuclideanSpace ℝ (Fin n)}
    (state : BranchBoundState n) (hinc : state.incumbent ∈ P₀)
    (hub : state.upperBound = f state.incumbent)
    (hact : ∀ R ∈ state.active, (R : Set (EuclideanSpace ℝ (Fin n))) ⊆ P₀ ∧ ∀ y ∈ R, lb R ≤ f y)
    (hQP : (Q : Set (EuclideanSpace ℝ (Fin n))) ⊆ P₀) (hxQ : xQ ∈ Q) (hlbQ : ∀ y ∈ Q, lb Q ≤ f y) :
    let state' := bnbProcessChild f lb Q xQ state
    state'.incumbent ∈ P₀ ∧ state'.upperBound = f state'.incumbent ∧
      state'.upperBound ≤ state.upperBound ∧
      (∀ R ∈ state'.active, (R : Set (EuclideanSpace ℝ (Fin n))) ⊆ P₀ ∧ ∀ y ∈ R, lb R ≤ f y) ∧
      (∀ R ∈ state.active, R ∈ state'.active) ∧
      (∀ R ∈ state'.active, R = Q ∨ R ∈ state.active) ∧
      ∀ x ∈ Q, (∃ R ∈ state'.active, x ∈ R) ∨ state'.upperBound ≤ f x := by
  classical
  dsimp only [bnbProcessChild]
  set newUB := if f xQ < state.upperBound then f xQ else state.upperBound
  have hinc' : (if f xQ < state.upperBound then xQ else state.incumbent) ∈ P₀ := by
    by_cases h1 : f xQ < state.upperBound <;> simp only [h1, ↓reduceIte] <;>
      [exact hQP hxQ; exact hinc]
  have hub' : newUB = f (if f xQ < state.upperBound then xQ else state.incumbent) := by
    by_cases h1 : f xQ < state.upperBound <;> simp only [newUB, h1, ↓reduceIte]; exact hub
  have hub_le : newUB ≤ state.upperBound := by
    by_cases h1 : f xQ < state.upperBound <;> simp only [newUB, h1, ↓reduceIte] <;>
      [exact h1.le; exact le_rfl]
  refine ⟨hinc', hub', hub_le, fun R hR ↦ ?_, fun R hR ↦ ?_, fun R hR ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases h2 : lb Q < newUB <;> simp only [h2, ↓reduceIte] at hR
    · rcases List.mem_cons.mp hR with rfl | hR' <;> [exact ⟨hQP, hlbQ⟩; exact hact R hR']
    · exact hact R hR
  · by_cases h2 : lb Q < newUB <;> simp [h2, hR]
  · by_cases h2 : lb Q < newUB <;> simp only [h2, ↓reduceIte] at hR
    · exact List.mem_cons.mp hR
    · exact Or.inr hR
  · by_cases h2 : lb Q < newUB <;> simp only [h2, ↓reduceIte]
    · exact Or.inl ⟨Q, List.mem_cons_self .., hx⟩
    · exact Or.inr ((not_lt.mp h2).trans (hlbQ x hx))

private lemma bnbStep_invariant_aux {n : ℕ} [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lb : Hyperbox n → ℝ} {localPoint : Hyperbox n → EuclideanSpace ℝ (Fin n)}
    {P₀ : Hyperbox n} {state : BranchBoundState n}
    (hinv : BranchBoundInvariant f lb P₀ state)
    (hloc : ∀ Q : Hyperbox n, localPoint Q ∈ Q)
    (hlb : ∀ P ∈ state.active,
      (∀ y ∈ P.bisectLeft, lb P.bisectLeft ≤ f y) ∧
        (∀ y ∈ P.bisectRight, lb P.bisectRight ≤ f y)) :
    BranchBoundInvariant f lb P₀ (bnbStep f lb localPoint state) ∧
      ∀ Q ∈ (bnbStep f lb localPoint state).active,
        Q ∈ state.active ∨ ∃ P ∈ state.active, Q = P.bisectLeft ∨ Q = P.bisectRight := by
  rw [branchBoundInvariant_iff] at hinv ⊢; rcases hinv with ⟨hinc, hub, hact, hcov⟩
  cases hlist : state.active with
  | nil =>
    refine ⟨?_, fun Q hQ ↦ ?_⟩
    · rw [bnbStep, hlist]; exact ⟨hinc, hub, hact, hcov⟩
    · rw [bnbStep, hlist] at hQ; dsimp only at hQ; exact Or.inl (hlist ▸ hQ)
  | cons A As =>
    rw [bnbStep, hlist]; dsimp only
    obtain ⟨hm_mem, _, hrest_sub, hsplit⟩ := extractMinLBBox_spec lb A As
    set split := extractMinLBBox lb A As; set P := split.1; set rest := split.2
    have hm_active : P ∈ state.active := hlist.symm ▸ hm_mem
    have hP_sub : (P : Set (EuclideanSpace ℝ (Fin n))) ⊆ P₀ := (hact P hm_active).1
    have hrest_active : ∀ R ∈ rest, R ∈ state.active := fun R hR ↦ hlist.symm ▸ hrest_sub R hR
    have hrest_inv : ∀ R ∈ rest, (R : Set (EuclideanSpace ℝ (Fin n))) ⊆ P₀ ∧ ∀ y ∈ R, lb R ≤ f y :=
      fun R hR ↦ hact R (hrest_active R hR)
    have hLR_lb := hlb P hm_active
    let state₀ : BranchBoundState n :=
      { active := rest, incumbent := state.incumbent,
        upperBound := state.upperBound, iter := state.iter }
    obtain ⟨hinc₁, hub₁, hub₁_le, hact₁, hmem₁, hfrom₁, hcov₁⟩ :=
      bnbProcessChild_spec state₀ hinc hub hrest_inv (P.bisectLeft_subset.trans hP_sub)
        (hloc P.bisectLeft) hLR_lb.1
    obtain ⟨hinc₂, hub₂, hub₂_le, hact₂, hmem₂, hfrom₂, hcov₂⟩ :=
      bnbProcessChild_spec (bnbProcessChild f lb P.bisectLeft (localPoint P.bisectLeft) state₀)
        hinc₁ hub₁ hact₁ (P.bisectRight_subset.trans hP_sub) (hloc P.bisectRight) hLR_lb.2
    refine ⟨⟨hinc₂, hub₂, hact₂, fun x hx ↦ ?_⟩, fun Q hQ ↦ ?_⟩
    · rcases hcov x hx with ⟨R, hR_act, hxR⟩ | hx_ub
      · rw [hlist] at hR_act
        rcases hsplit R hR_act with rfl | hR_rest
        · have hx_bisect : x ∈ (P.bisectLeft : Set (EuclideanSpace ℝ (Fin n))) ∪ P.bisectRight :=
            P.bisect_union_eq.symm ▸ hxR
          rcases hx_bisect with hxL | hxR'
          · rcases hcov₁ x hxL with ⟨T, hT, hxT⟩ | hle₁
            · exact Or.inl ⟨T, hmem₂ T hT, hxT⟩
            · exact Or.inr (hub₂_le.trans hle₁)
          · exact hcov₂ x hxR'
        · exact Or.inl ⟨R, hmem₂ R (hmem₁ R hR_rest), hxR⟩
      · exact Or.inr (hub₂_le.trans (hub₁_le.trans hx_ub))
    · rcases hfrom₂ Q hQ with rfl | hQ₁
      · exact Or.inr ⟨P, hlist ▸ hm_active, Or.inr rfl⟩
      · rcases hfrom₁ Q hQ₁ with rfl | hQ₀
        · exact Or.inr ⟨P, hlist ▸ hm_active, Or.inl rfl⟩
        · exact Or.inl (hlist ▸ hrest_active Q hQ₀)

/-- Step preservation of `Optimization.BranchBoundInvariant` under `Optimization.bnbStep`. -/
theorem bnbStep_invariant {n : ℕ} [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lb : Hyperbox n → ℝ} {localPoint : Hyperbox n → EuclideanSpace ℝ (Fin n)}
    {P₀ : Hyperbox n} {state : BranchBoundState n} (hinv : BranchBoundInvariant f lb P₀ state)
    (hloc : ∀ Q : Hyperbox n, localPoint Q ∈ Q)
    (hlb : ∀ Q : Hyperbox n, (Q : Set (EuclideanSpace ℝ (Fin n))) ⊆ P₀ → ∀ y ∈ Q, lb Q ≤ f y) :
    BranchBoundInvariant f lb P₀ (bnbStep f lb localPoint state) := by
  have hact := (branchBoundInvariant_iff f lb P₀ state).mp hinv |>.2.2.1
  exact (bnbStep_invariant_aux hinv hloc fun P hP ↦
    ⟨hlb P.bisectLeft (P.bisectLeft_subset.trans (hact P hP).1),
      hlb P.bisectRight (P.bisectRight_subset.trans (hact P hP).1)⟩).1

/-- Strictness-preserving step invariant for `Optimization.bnbStep`. -/
theorem bnbStep_invariant_strict {n : ℕ} [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lb : Hyperbox n → ℝ} {localPoint : Hyperbox n → EuclideanSpace ℝ (Fin n)}
    {P₀ : Hyperbox n} {state : BranchBoundState n} (hinv : BranchBoundInvariant f lb P₀ state)
    (hstrict : ∀ Q ∈ state.active, Q.IsStrict) (hloc : ∀ Q : Hyperbox n, localPoint Q ∈ Q)
    (hlb : ∀ Q : Hyperbox n, Q.IsStrict → (Q : Set (EuclideanSpace ℝ (Fin n))) ⊆ P₀ →
      ∀ y ∈ Q, lb Q ≤ f y) :
    BranchBoundInvariant f lb P₀ (bnbStep f lb localPoint state) ∧
      ∀ Q ∈ (bnbStep f lb localPoint state).active, Q.IsStrict := by
  have hact := (branchBoundInvariant_iff f lb P₀ state).mp hinv |>.2.2.1
  obtain ⟨hinv', hfrom⟩ := bnbStep_invariant_aux hinv hloc fun P hP ↦
    ⟨hlb P.bisectLeft (hstrict P hP).bisectLeft (P.bisectLeft_subset.trans (hact P hP).1),
      hlb P.bisectRight (hstrict P hP).bisectRight (P.bisectRight_subset.trans (hact P hP).1)⟩
  refine ⟨hinv', fun Q hQ ↦ ?_⟩
  rcases hfrom Q hQ with hQ_old | ⟨P, hP, rfl | rfl⟩
  · exact hstrict Q hQ_old
  · exact (hstrict P hP).bisectLeft
  · exact (hstrict P hP).bisectRight

/-- Multi-step inductive soundness of `Optimization.bnbStep` over `k` iterations. -/
theorem bnb_iterate_invariant {n : ℕ} [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lb : Hyperbox n → ℝ} {localPoint : Hyperbox n → EuclideanSpace ℝ (Fin n)}
    {P₀ : Hyperbox n} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ P₀)
    (hloc : ∀ Q : Hyperbox n, localPoint Q ∈ Q)
    (hlb : ∀ Q : Hyperbox n, (Q : Set (EuclideanSpace ℝ (Fin n))) ⊆ P₀ → ∀ y ∈ Q, lb Q ≤ f y)
    (k : ℕ) : BranchBoundInvariant f lb P₀ ((bnbStep f lb localPoint)^[k] (bnbInit f P₀ x₀)) := by
  induction k with
  | zero => exact bnbInit_invariant hx₀ (hlb P₀ Subset.rfl)
  | succ k ih => rw [Function.iterate_succ_apply']; exact bnbStep_invariant ih hloc hlb

/-- Multi-step strictness-preserving soundness of `Optimization.bnbStep` over `k` iterations. -/
theorem bnb_iterate_invariant_strict {n : ℕ} [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lb : Hyperbox n → ℝ} {localPoint : Hyperbox n → EuclideanSpace ℝ (Fin n)}
    {P₀ : Hyperbox n} {x₀ : EuclideanSpace ℝ (Fin n)} (hP₀ : P₀.IsStrict) (hx₀ : x₀ ∈ P₀)
    (hloc : ∀ Q : Hyperbox n, localPoint Q ∈ Q)
    (hlb : ∀ Q : Hyperbox n, Q.IsStrict → (Q : Set (EuclideanSpace ℝ (Fin n))) ⊆ P₀ →
      ∀ y ∈ Q, lb Q ≤ f y) (k : ℕ) :
    BranchBoundInvariant f lb P₀ ((bnbStep f lb localPoint)^[k] (bnbInit f P₀ x₀)) ∧
      ∀ Q ∈ ((bnbStep f lb localPoint)^[k] (bnbInit f P₀ x₀)).active, Q.IsStrict := by
  induction k with
  | zero =>
    refine ⟨bnbInit_invariant hx₀ (hlb P₀ hP₀ Subset.rfl), fun Q hQ ↦ ?_⟩
    simp only [Function.iterate_zero_apply, bnbInit_active, List.mem_singleton] at hQ
    exact hQ ▸ hP₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact bnbStep_invariant_strict ih.1 ih.2 hloc hlb

/-- When `state.active = []`, `state.incumbent` is an exact global minimizer of `f` on `P₀`. -/
theorem bnbInvariant_isMinOn_of_active_empty {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lb : Hyperbox n → ℝ} {P₀ : Hyperbox n} {state : BranchBoundState n}
    (hinv : BranchBoundInvariant f lb P₀ state) (hemp : state.active = []) :
    IsMinOn f (P₀ : Set (EuclideanSpace ℝ (Fin n))) state.incumbent ∧
      state.upperBound = sInf (f '' (P₀ : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [branchBoundInvariant_iff] at hinv; rcases hinv with ⟨hinc, hub, _, hcov⟩
  have hmin : IsMinOn f (P₀ : Set (EuclideanSpace ℝ (Fin n))) state.incumbent := fun x hx ↦ by
    rcases hcov x hx with ⟨Q, hQ, _⟩ | hle
    · simp [hemp] at hQ
    · exact hub ▸ hle
  have hleast : IsLeast (f '' (P₀ : Set (EuclideanSpace ℝ (Fin n)))) state.upperBound :=
    ⟨⟨state.incumbent, hinc, hub.symm⟩, by rintro _ ⟨x, hx, rfl⟩; exact hub ▸ hmin hx⟩
  exact ⟨hmin, hleast.csInf_eq.symm⟩

private lemma bnbInvariant_bddBelow {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lb : Hyperbox n → ℝ} {P₀ : Hyperbox n} {state : BranchBoundState n}
    (hinv : BranchBoundInvariant f lb P₀ state) :
    ∀ x ∈ P₀, min state.upperBound (activeMinLB lb state) ≤ f x := by
  rw [branchBoundInvariant_iff] at hinv; rcases hinv with ⟨_, _, hact, hcov⟩
  intro x hx; rcases hcov x hx with ⟨Q, hQ, hxQ⟩ | hle
  · exact (min_le_right _ _).trans ((activeMinLB_le_of_mem lb hQ).trans ((hact Q hQ).2 x hxQ))
  · exact (min_le_left _ _).trans hle

/-- Global lower-bound soundness of `Optimization.BranchBoundInvariant`. -/
theorem bnbInvariant_lower_bound {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lb : Hyperbox n → ℝ} {P₀ : Hyperbox n} {state : BranchBoundState n}
    (hinv : BranchBoundInvariant f lb P₀ state) :
    min state.upperBound (activeMinLB lb state) ≤
      sInf (f '' (P₀ : Set (EuclideanSpace ℝ (Fin n)))) :=
  le_csInf (P₀.nonempty.image f) fun _ ⟨x, hx, hxf⟩ ↦ hxf ▸ bnbInvariant_bddBelow hinv x hx

/-- When every active box satisfies `lb Q < state.upperBound`, `activeMinLB lb state` directly
bounds `sInf (f '' P₀)` from below. -/
theorem bnbInvariant_activeMinLB_le_of_lt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lb : Hyperbox n → ℝ} {P₀ : Hyperbox n} {state : BranchBoundState n}
    (hinv : BranchBoundInvariant f lb P₀ state)
    (hlt : ∀ Q ∈ state.active, lb Q < state.upperBound) :
    activeMinLB lb state ≤ sInf (f '' (P₀ : Set (EuclideanSpace ℝ (Fin n)))) := by
  by_cases hemp : state.active = []
  · rw [activeMinLB_eq_upperBound_of_empty lb hemp,
      (bnbInvariant_isMinOn_of_active_empty hinv hemp).2]
  · obtain ⟨Q, hQ⟩ := List.exists_mem_of_ne_nil _ hemp
    have hbd := bnbInvariant_lower_bound hinv
    rwa [min_eq_right ((activeMinLB_le_of_mem lb hQ).trans (hlt Q hQ).le)] at hbd

/-- Termination optimality gap when `Optimization.bnbShouldContinue` is false and
`state.iter ≤ maxIter`. -/
theorem bnb_termination_gap {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lb : Hyperbox n → ℝ} {P₀ : Hyperbox n} {state : BranchBoundState n}
    {tol : ℝ} {maxIter : ℕ} (hinv : BranchBoundInvariant f lb P₀ state)
    (htol : 0 ≤ tol) (hiter : state.iter ≤ maxIter)
    (hstop : ¬ bnbShouldContinue tol maxIter state.upperBound (activeMinLB lb state) state.iter) :
    f state.incumbent - sInf (f '' (P₀ : Set (EuclideanSpace ℝ (Fin n)))) ≤ tol ∨
      f state.incumbent - sInf (f '' (P₀ : Set (EuclideanSpace ℝ (Fin n)))) ≤
        tol * max 1 (sInf (f '' (P₀ : Set (EuclideanSpace ℝ (Fin n))))) := by
  have hinc := (branchBoundInvariant_iff f lb P₀ state).mp hinv |>.1
  have hub := (branchBoundInvariant_iff f lb P₀ state).mp hinv |>.2.1
  have hbdd : BddBelow (f '' (P₀ : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨min state.upperBound (activeMinLB lb state), fun _ ⟨x, hx, hxf⟩ ↦
      hxf ▸ bnbInvariant_bddBelow hinv x hx⟩
  have hsInf_le : sInf (f '' (P₀ : Set (EuclideanSpace ℝ (Fin n)))) ≤ state.upperBound := by
    rw [hub]; exact csInf_le hbdd (Set.mem_image_of_mem f hinc)
  set LB : ℝ := activeMinLB lb state
  rcases le_total LB state.upperBound with hLB_le | hUB_lt
  · have hLB_sInf : LB ≤ sInf (f '' (P₀ : Set (EuclideanSpace ℝ (Fin n)))) := by
      have hbd := bnbInvariant_lower_bound hinv; rwa [min_eq_right hLB_le] at hbd
    by_cases habs : state.upperBound - LB ≤ tol
    · left; linarith [hub, hLB_sInf]
    · by_cases hrel : (state.upperBound - LB) / max 1 LB ≤ tol
      · right
        have hmul := (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left 1 LB))).mp hrel
        linarith [hub, hLB_sInf, hmul, mul_le_mul_of_nonneg_left (max_le_max_left 1 hLB_sInf) htol]
      · exact False.elim (hstop ((bnbShouldContinue_iff ..).mpr
          ⟨lt_of_not_ge habs, lt_of_not_ge hrel, hiter⟩))
  · have hUB_sInf : state.upperBound ≤ sInf (f '' (P₀ : Set (EuclideanSpace ℝ (Fin n)))) := by
      have hbd := bnbInvariant_lower_bound hinv; rwa [min_eq_left hUB_lt] at hbd
    left; linarith [hub, hsInf_le, hUB_sInf]

/-- Squared-diameter contraction `1 - 3 / (4 * n)` for both children produced by longest-edge
bisection of `P`. -/
theorem bisect_diam_sq_le {n : ℕ} [NeZero n] (P : Hyperbox n) :
    Metric.diam (P.bisectLeft : Set (EuclideanSpace ℝ (Fin n))) ^ 2 ≤
        (1 - 3 / (4 * (n : ℝ))) * Metric.diam (P : Set (EuclideanSpace ℝ (Fin n))) ^ 2 ∧
      Metric.diam (P.bisectRight : Set (EuclideanSpace ℝ (Fin n))) ^ 2 ≤
        (1 - 3 / (4 * (n : ℝ))) * Metric.diam (P : Set (EuclideanSpace ℝ (Fin n))) ^ 2 :=
  ⟨P.diam_bisectLeft_sq_le, P.diam_bisectRight_sq_le⟩

/-- Subbox gap bound for `Optimization.exactCubicLowerBound` on any strict `Q ⊆ P₀`. -/
theorem exactCubicLowerBound_subbox_gap {n : ℕ} {P₀ Q : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP₀ : P₀.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P₀ : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) (hQ : Q.IsStrict)
    (hQP : (Q : Set (EuclideanSpace ℝ (Fin n))) ⊆ P₀) :
    sInf (f '' (Q : Set (EuclideanSpace ℝ (Fin n)))) - exactCubicLowerBound f Q Θ ≤
      ((L + Θ) / 48) * Metric.diam (Q : Set (EuclideanSpace ℝ (Fin n))) ^ 3 :=
  sInf_sub_exactCubicLowerBound_le hQ
    (hLip.mono_set hQP (Q.uniqueDiffOn hQ) (P₀.uniqueDiffOn hP₀)) hΘ

/-- End-to-end soundness of `Optimization.bnbStep` using `Optimization.repairedVertexLowerBound`. -/
theorem bnb_repairedVertex_invariant {n : ℕ} [NeZero n] {P₀ : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {localPoint : Hyperbox n → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hP₀ : P₀.IsStrict) (hx₀ : x₀ ∈ P₀)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P₀ : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) (hloc : ∀ Q : Hyperbox n, localPoint Q ∈ Q) (k : ℕ) :
    BranchBoundInvariant f (fun Q ↦ repairedVertexLowerBound f Q Θ) P₀
        ((bnbStep f (fun Q ↦ repairedVertexLowerBound f Q Θ) localPoint)^[k] (bnbInit f P₀ x₀)) ∧
      ∀ Q ∈ ((bnbStep f (fun Q ↦ repairedVertexLowerBound f Q Θ) localPoint)^[k]
        (bnbInit f P₀ x₀)).active, Q.IsStrict :=
  bnb_iterate_invariant_strict hP₀ hx₀ hloc (fun Q hQ hQP _ hy ↦ repairedVertexLowerBound_le hQ
    (hLip.mono_set hQP (Q.uniqueDiffOn hQ) (P₀.uniqueDiffOn hP₀)) hΘ hy) k

/-- End-to-end soundness of `Optimization.bnbStep` using `Optimization.exactCubicLowerBound`. -/
theorem bnb_exactCubic_invariant {n : ℕ} [NeZero n] {P₀ : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {localPoint : Hyperbox n → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hP₀ : P₀.IsStrict) (hx₀ : x₀ ∈ P₀)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P₀ : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) (hloc : ∀ Q : Hyperbox n, localPoint Q ∈ Q) (k : ℕ) :
    BranchBoundInvariant f (fun Q ↦ exactCubicLowerBound f Q Θ) P₀
        ((bnbStep f (fun Q ↦ exactCubicLowerBound f Q Θ) localPoint)^[k] (bnbInit f P₀ x₀)) ∧
      ∀ Q ∈ ((bnbStep f (fun Q ↦ exactCubicLowerBound f Q Θ) localPoint)^[k]
        (bnbInit f P₀ x₀)).active, Q.IsStrict :=
  bnb_iterate_invariant_strict hP₀ hx₀ hloc (fun Q hQ hQP _ hy ↦ exactCubicLowerBound_le hQ
    (hLip.mono_set hQP (Q.uniqueDiffOn hQ) (P₀.uniqueDiffOn hP₀)) hΘ hy) k

/-- Conditional soundness of `Optimization.bnbStep` using `Optimization.cecuVertexLowerBound` when
all diagonal Hessian entries on `P₀` are nonpositive. -/
theorem bnb_cecuVertex_invariant {n : ℕ} [NeZero n] {P₀ : Hyperbox n} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {localPoint : Hyperbox n → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hP₀ : P₀.IsStrict) (hx₀ : x₀ ∈ P₀)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P₀ : Set (EuclideanSpace ℝ (Fin n))))
    (hdiag : ∀ x ∈ P₀, ∀ i : Fin n, TauCeti.hessianMatrixWithin f P₀ x i i ≤ 0)
    (hloc : ∀ Q : Hyperbox n, localPoint Q ∈ Q) (k : ℕ) :
    BranchBoundInvariant f (fun Q ↦ cecuVertexLowerBound f Q L) P₀
        ((bnbStep f (fun Q ↦ cecuVertexLowerBound f Q L) localPoint)^[k] (bnbInit f P₀ x₀)) ∧
      ∀ Q ∈ ((bnbStep f (fun Q ↦ cecuVertexLowerBound f Q L) localPoint)^[k]
        (bnbInit f P₀ x₀)).active, Q.IsStrict := by
  refine bnb_iterate_invariant_strict hP₀ hx₀ hloc (fun Q hQ hQP y hy ↦ ?_) k
  have hdiagQ : ∀ i : Fin n, TauCeti.hessianMatrixWithin f Q Q.midpoint i i ≤ 0 := fun i ↦ by
    have heq_f : fderivWithin ℝ f Q =ᶠ[𝓝[Q] Q.midpoint] fderivWithin ℝ f P₀ :=
      eventually_nhdsWithin_of_forall fun w hw ↦ fderivWithin_subset hQP (Q.uniqueDiffOn hQ w hw)
        ((hLip.contDiffOn w (hQP hw)).differentiableWithinAt (by norm_num))
    have hfd_P₀ : HasFDerivWithinAt (fderivWithin ℝ f P₀)
        (fderivWithin ℝ (fderivWithin ℝ f P₀) P₀ Q.midpoint) P₀ Q.midpoint :=
      (((hLip.contDiffOn Q.midpoint (hQP Q.midpoint_mem)).fderivWithin_right
        (P₀.uniqueDiffOn hP₀) (by norm_num) (hQP Q.midpoint_mem)).differentiableWithinAt
        one_ne_zero).hasFDerivWithinAt
    have hfd_Q : fderivWithin ℝ (fderivWithin ℝ f Q) Q Q.midpoint =
        fderivWithin ℝ (fderivWithin ℝ f P₀) P₀ Q.midpoint :=
      ((hfd_P₀.mono hQP).congr_of_eventuallyEq heq_f
        (heq_f.eq_of_nhdsWithin Q.midpoint_mem)).fderivWithin
        (Q.uniqueDiffOn hQ Q.midpoint Q.midpoint_mem)
    rw [hessianMatrixWithin_apply_eq_fderivWithin (Q.uniqueDiffOn hQ Q.midpoint Q.midpoint_mem),
      hfd_Q, ← hessianMatrixWithin_apply_eq_fderivWithin
        (P₀.uniqueDiffOn hP₀ Q.midpoint (hQP Q.midpoint_mem))]
    exact hdiag Q.midpoint (hQP Q.midpoint_mem) i
  exact cecuVertexLowerBound_le_of_diag_nonpos hQ
    (hLip.mono_set hQP (Q.uniqueDiffOn hQ) (P₀.uniqueDiffOn hP₀)) hdiagQ hy

end BranchAndBound

/-! ### Example 1 -/

section Example1

/-- Two-dimensional hyperbox `[-1, 1] × [-1, 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
def example1Box : Hyperbox 2 :=
  ⟨fun _ ↦ (-1 : ℝ), fun _ ↦ (1 : ℝ), fun _ ↦ neg_le_self zero_le_one⟩

/-- `Optimization.example1Box` is strict. -/
theorem example1Box_isStrict : example1Box.IsStrict := fun _ ↦ by norm_num [example1Box]
/-- The midpoint of `Optimization.example1Box` is `0`. -/
@[simp] theorem example1Box_midpoint : example1Box.midpoint = 0 := by
  ext i; simp [example1Box, Hyperbox.midpoint_apply]
/-- `0` belongs to `Optimization.example1Box`. -/
theorem example1Box_zero_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ example1Box :=
  example1Box_midpoint ▸ example1Box.midpoint_mem

/-- Nonconvex cubic objective `f(x₁, x₂) = x₁^2 * x₂` on `EuclideanSpace ℝ (Fin 2)`. -/
def example1Fun (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0) ^ 2 * x 1
/-- Definitional unfolding of `Optimization.example1Fun`. -/
theorem example1Fun_def (x : EuclideanSpace ℝ (Fin 2)) : example1Fun x = (x 0) ^ 2 * x 1 := rfl
/-- `Optimization.example1Fun` is smooth (`ContDiff ℝ ⊤`). -/
theorem example1Fun_contDiff : ContDiff ℝ ⊤ example1Fun := by
  let g₀ := EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)
  let g₁ := EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)
  change ContDiff ℝ ⊤ (fun x ↦ (g₀ x) ^ 2 * g₁ x); fun_prop

private lemma example1_scalar_derivs :
    (∀ x v : EuclideanSpace ℝ (Fin 2), HasDerivAt (fun t : ℝ ↦ example1Fun (x + t • v))
      (2 * x 0 * x 1 * v 0 + (x 0) ^ 2 * v 1) 0) ∧
    (∀ x v₁ v₂ : EuclideanSpace ℝ (Fin 2), HasDerivAt (fun t : ℝ ↦
        2 * (x + t • v₁) 0 * (x + t • v₁) 1 * v₂ 0 + ((x + t • v₁) 0) ^ 2 * v₂ 1)
      (2 * x 1 * v₁ 0 * v₂ 0 + 2 * x 0 * v₁ 1 * v₂ 0 + 2 * x 0 * v₁ 0 * v₂ 1) 0) ∧
    (∀ x v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2), HasDerivAt (fun t : ℝ ↦
        2 * (x + t • v₀) 1 * v₁ 0 * v₂ 0 + 2 * (x + t • v₀) 0 * v₁ 1 * v₂ 0 +
          2 * (x + t • v₀) 0 * v₁ 0 * v₂ 1)
      (2 * v₀ 1 * v₁ 0 * v₂ 0 + 2 * v₀ 0 * v₁ 1 * v₂ 0 + 2 * v₀ 0 * v₁ 0 * v₂ 1) 0) := by
  refine ⟨fun x v ↦ ?_, fun x v₁ v₂ ↦ ?_, fun x v₀ v₁ v₂ ↦ ?_⟩
  · change HasDerivAt (fun t : ℝ ↦ ((x + t • v) 0) ^ 2 * (x + t • v) 1) _ 0
    exact ((hasDerivAt_seg_coord x v 0).pow 2 |>.mul (hasDerivAt_seg_coord x v 1)).congr_deriv
      (by simp only [zero_smul, add_zero, Nat.cast_ofNat, Pi.pow_apply]; ring)
  · have h0 := hasDerivAt_seg_coord x v₁ 0; have h1 := hasDerivAt_seg_coord x v₁ 1
    exact (((((h0.const_mul 2).mul h1).mul_const (v₂ 0))).add
      ((h0.pow 2).mul_const (v₂ 1))).congr_deriv
      (by simp only [zero_smul, add_zero, Nat.cast_ofNat]; ring)
  · have h0 := hasDerivAt_seg_coord x v₀ 0; have h1 := hasDerivAt_seg_coord x v₀ 1
    exact ((((h1.const_mul 2).mul_const (v₁ 0)).mul_const (v₂ 0)).add
      (((h0.const_mul 2).mul_const (v₁ 1)).mul_const (v₂ 0))).add
      (((h0.const_mul 2).mul_const (v₁ 0)).mul_const (v₂ 1))

/-- Explicit global gradient of `Optimization.example1Fun`. -/
theorem gradient_example1Fun_eq (x : EuclideanSpace ℝ (Fin 2)) :
    gradient example1Fun x = WithLp.toLp 2 ![2 * x 0 * x 1, (x 0) ^ 2] := by
  have h1 := (fderiv_and_second_of_scalar_derivs (example1Fun_contDiff.of_le le_top)
    example1_scalar_derivs.1 example1_scalar_derivs.2.1).1
  ext i
  have hinner : ⟪gradient example1Fun x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      2 * x 0 * x 1 * (EuclideanSpace.single i (1 : ℝ)) 0 +
        (x 0) ^ 2 * (EuclideanSpace.single i (1 : ℝ)) 1 := by rw [inner_gradient_left, h1]
  rw [EuclideanSpace.inner_single_right] at hinner; fin_cases i <;> simpa using hinner

/-- Explicit domain-restricted gradient of `Optimization.example1Fun` on `example1Box`. -/
theorem gradientWithin_example1Fun_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ example1Box) :
    gradientWithin example1Fun example1Box x = WithLp.toLp 2 ![2 * x 0 * x 1, (x 0) ^ 2] := by
  rw [TauCeti.gradientWithin_eq_gradient (example1Fun_contDiff.differentiable (by simp) x)
    (example1Box.uniqueDiffOn example1Box_isStrict x hx), gradient_example1Fun_eq]

/-- At `0 ∈ example1Box`, `gradientWithin example1Fun example1Box 0 = 0`. -/
theorem gradientWithin_example1Fun_zero : gradientWithin example1Fun example1Box 0 = 0 := by
  rw [gradientWithin_example1Fun_eq example1Box_zero_mem]; ext i; fin_cases i <;> simp

/-- Explicit coordinate Hessian matrix entries of `Optimization.example1Fun` on `example1Box`. -/
theorem hessianMatrixWithin_example1Fun_apply {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ example1Box) (i j : Fin 2) :
    TauCeti.hessianMatrixWithin example1Fun example1Box x i j =
      match i, j with | 0, 0 => 2 * x 1 | 0, 1 => 2 * x 0 | 1, 0 => 2 * x 0 | 1, 1 => 0 := by
  have h2 := (fderiv_and_second_of_scalar_derivs (example1Fun_contDiff.of_le le_top)
    example1_scalar_derivs.1 example1_scalar_derivs.2.1).2
  have hfd := (fderivWithin_two_eq_fderiv (example1Fun_contDiff.of_le le_top)
    (example1Box.uniqueDiffOn example1Box_isStrict) hx).2
  rw [hessianMatrixWithin_apply_eq_fderivWithin
    (example1Box.uniqueDiffOn example1Box_isStrict x hx), hfd, h2]
  fin_cases i <;> fin_cases j <;> simp

/-- At the midpoint `0` of `Optimization.example1Box`, the Hessian matrix vanishes. -/
theorem hessianMatrixWithin_example1Fun_zero :
    TauCeti.hessianMatrixWithin example1Fun example1Box 0 = 0 := by
  ext i j; rw [hessianMatrixWithin_example1Fun_apply example1Box_zero_mem i j]
  fin_cases i <;> fin_cases j <;> simp

/-- Constant third-derivative upper bound tensor `U` for `Optimization.example1Fun`. -/
def example1ThirdDerivBound : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun i j k ↦ if i.1 + j.1 + k.1 = 1 then 2 else 0

/-- Exact Frobenius norm of `Optimization.example1ThirdDerivBound`: `2 * Real.sqrt 3`. -/
theorem example1ThirdDerivBound_frobenius :
    frobeniusThirdDerivBound example1ThirdDerivBound = 2 * Real.sqrt 3 := by
  rw [frobeniusThirdDerivBound_def, show (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      (example1ThirdDerivBound i j k) ^ 2) = 12 by
    simp only [Fin.sum_univ_two, example1ThirdDerivBound]; norm_num,
    show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Lipschitz-Hessian property `HasLipschitzHessianOn (2 * Real.sqrt 3) example1Fun example1Box`.
-/
theorem example1Fun_hasLipschitzHessianOn :
    TauCeti.HasLipschitzHessianOn (2 * Real.sqrt 3) example1Fun
      (example1Box : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [← example1ThirdDerivBound_frobenius]
  refine hasLipschitzHessianOn_of_thirdDeriv_bound example1Box_isStrict
    (example1Fun_contDiff.of_le le_top).contDiffOn example1ThirdDerivBound fun z hz i j k ↦ ?_
  have hf3 : ContDiff ℝ 3 example1Fun := example1Fun_contDiff.of_le le_top
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (example1Box.uniqueDiffOn example1Box_isStrict)
      hf3.contDiffAt hz, iteratedFDeriv_three_of_scalar_derivs hf3 example1_scalar_derivs.1
      example1_scalar_derivs.2.1 example1_scalar_derivs.2.2]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [example1ThirdDerivBound]

/-- Closed-form cubic underestimator of `Optimization.example1Fun` on `Optimization.example1Box`
at midpoint `0` with `Θ = 2 * Real.sqrt 3`. -/
theorem example1_cubicUnderestimator_eq (y : EuclideanSpace ℝ (Fin 2)) :
    cubicUnderestimator example1Fun example1Box (2 * Real.sqrt 3) 0 y =
      -(Real.sqrt 3 / 3) * ((y 0) ^ 2 + (y 1) ^ 2) ^ (3 / 2 : ℝ) := by
  have hhess0 : TauCeti.hessianOperatorWithin example1Fun example1Box 0 = 0 := by
    rw [← TauCeti.toEuclideanCLM_hessianMatrixWithin_eq, hessianMatrixWithin_example1Fun_zero,
      map_zero]
  have hpow : ‖y‖ ^ 3 = ((y 0) ^ 2 + (y 1) ^ 2) ^ (3 / 2 : ℝ) := by
    rw [show ‖y‖ = Real.sqrt ((y 0) ^ 2 + (y 1) ^ 2) by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs],
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [cubicUnderestimator_def, sub_zero, show example1Fun 0 = 0 by simp [example1Fun_def],
    gradientWithin_example1Fun_zero, inner_zero_left, add_zero, hhess0, zero_apply,
    inner_zero_left, mul_zero, add_zero, hpow]; ring

/-- Pointwise underestimation `cubicUnderestimator ≤ example1Fun` on `Optimization.example1Box`. -/
theorem example1_isValidUnderestimator {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ example1Box) :
    cubicUnderestimator example1Fun example1Box (2 * Real.sqrt 3) 0 y ≤ example1Fun y :=
  cubicUnderestimator_le example1Box_isStrict example1Fun_hasLipschitzHessianOn le_rfl
    example1Box_zero_mem hy

/-- Edge-concavity of `cubicUnderestimator example1Fun example1Box (2 * Real.sqrt 3) 0` on
`Optimization.example1Box`. -/
theorem example1_isEdgeConcave : IsEdgeConcaveOn example1Box.lower example1Box.upper
    (cubicUnderestimator example1Fun example1Box (2 * Real.sqrt 3) 0) :=
  isEdgeConcaveOn_cubicUnderestimator_of_diag_nonpos (by positivity) fun i ↦ by
    rw [hessianMatrixWithin_example1Fun_zero]; simp

/-- Exact value of `Optimization.cecuVertexLowerBound` on `Optimization.example1Fun` over
`Optimization.example1Box`: `-(2 * Real.sqrt 6 / 3)`. -/
theorem example1_cecuVertexLowerBound_eq :
    cecuVertexLowerBound example1Fun example1Box (2 * Real.sqrt 3) = -(2 * Real.sqrt 6 / 3) := by
  have hdiag : ∀ i : Fin 2, TauCeti.hessianMatrixWithin example1Fun example1Box 0 i i ≤ 0 :=
    fun i ↦ by rw [hessianMatrixWithin_example1Fun_zero]; simp
  have hthresh := paperEdgeConcaveThetaThreshold_eq_of_diag_nonpos
    (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 3) example1Fun example1Box 0 hdiag
  have hvert : ∀ v ∈ example1Box.vertexFinset,
      cubicUnderestimator example1Fun example1Box (2 * Real.sqrt 3) 0 v =
        -(2 * Real.sqrt 6 / 3) := fun v hv ↦ by
    have hv_coord := Hyperbox.mem_vertexFinset_iff.mp hv
    have hv0 : (v 0) ^ 2 = 1 := by rcases hv_coord 0 with h | h <;> simp [example1Box, h]
    have hv1 : (v 1) ^ 2 = 1 := by rcases hv_coord 1 with h | h <;> simp [example1Box, h]
    have h2_rpow : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) by norm_num, Real.rpow_mul (by norm_num),
        ← Real.sqrt_eq_rpow, Real.rpow_natCast]
      calc (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
        _ = 2 * Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num)]
    rw [example1_cubicUnderestimator_eq, hv0, hv1, one_add_one_eq_two, h2_rpow]
    have h6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num) 2]; norm_num
    calc -(Real.sqrt 3 / 3) * (2 * Real.sqrt 2) = -(2 * (Real.sqrt 3 * Real.sqrt 2) / 3) := by ring
      _ = -(2 * Real.sqrt 6 / 3) := by rw [h6]
  rw [cecuVertexLowerBound_def, example1Box_midpoint, hthresh]
  obtain ⟨v, hv⟩ := example1Box.vertexFinset_nonempty
  exact le_antisymm ((Finset.inf'_le _ hv).trans (hvert v hv).le)
    (Finset.le_inf' _ _ fun w hw ↦ (hvert w hw).ge)

end Example1

/-! ### Section 6: Data Profiles -/

section DataProfile

/-- Fraction of benchmark instances in `problems` whose effort is at most `ζ`, with `⊤` modeling
unsolved instances. -/
def dataProfile {ι : Type*} (problems : Finset ι) (effort : ι → WithTop ℝ) (ζ : ℝ) : ℝ := by
  classical
  exact ((problems.filter (fun p ↦ effort p ≤ (ζ : WithTop ℝ))).card : ℝ) / (problems.card : ℝ)

/-- Definitional unfolding of `Optimization.dataProfile`. -/
theorem dataProfile_def {ι : Type*} (problems : Finset ι) (effort : ι → WithTop ℝ) (ζ : ℝ) :
    dataProfile problems effort ζ = by
      classical
      exact ((problems.filter (fun p ↦ effort p ≤ (ζ : WithTop ℝ))).card : ℝ) /
        (problems.card : ℝ) := rfl

/-- On an empty problem suite, `Optimization.dataProfile` is `0`. -/
@[simp] theorem dataProfile_eq_zero_of_empty {ι : Type*} (effort : ι → WithTop ℝ) (ζ : ℝ) :
    dataProfile (∅ : Finset ι) effort ζ = 0 := by
  classical
  simp [dataProfile]
/-- On a nonempty suite, if every problem finishes within `ζ`, `Optimization.dataProfile` is `1`. -/
theorem dataProfile_eq_one_of_forall_le {ι : Type*} {problems : Finset ι} (hP : problems.Nonempty)
    {effort : ι → WithTop ℝ} {ζ : ℝ} (hall : ∀ p ∈ problems, effort p ≤ (ζ : WithTop ℝ)) :
    dataProfile problems effort ζ = 1 := by
  classical
  rw [dataProfile_def, Finset.filter_true_of_mem hall]
  exact div_self (Nat.cast_pos.mpr hP.card_pos).ne'
/-- Nonnegativity of `Optimization.dataProfile`. -/
theorem dataProfile_nonneg {ι : Type*} (problems : Finset ι) (effort : ι → WithTop ℝ) (ζ : ℝ) :
    0 ≤ dataProfile problems effort ζ := by
  classical
  rw [dataProfile_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-- Upper bound `dataProfile ≤ 1`. -/
theorem dataProfile_le_one {ι : Type*} (problems : Finset ι) (effort : ι → WithTop ℝ) (ζ : ℝ) :
    dataProfile problems effort ζ ≤ 1 := by
  classical
  rw [dataProfile_def]
  rcases problems.eq_empty_or_nonempty with rfl | hP
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hP.card_pos)).mpr
      (Nat.cast_le.mpr (Finset.card_filter_le _ _))
/-- Monotonicity of `Optimization.dataProfile` in the budget `ζ`. -/
theorem dataProfile_mono {ι : Type*} (problems : Finset ι) (effort : ι → WithTop ℝ)
    {ζ₁ ζ₂ : ℝ} (hζ : ζ₁ ≤ ζ₂) :
    dataProfile problems effort ζ₁ ≤ dataProfile problems effort ζ₂ := by
  classical
  rw [dataProfile_def, dataProfile_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_))
    (Nat.cast_nonneg _)
  rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.trans (WithTop.coe_le_coe.mpr hζ)⟩

/-- Unsolved-ceiling bound: if `problems` is nonempty and some `p ∈ problems` has `effort p = ⊤`,
then `dataProfile problems effort ζ ≤ 1 - 1 / (problems.card : ℝ)`. -/
theorem dataProfile_le_of_exists_unsolved {ι : Type*} {problems : Finset ι}
    (hP : problems.Nonempty) (effort : ι → WithTop ℝ) (ζ : ℝ)
    (huns : ∃ p ∈ problems, effort p = ⊤) :
    dataProfile problems effort ζ ≤ 1 - 1 / (problems.card : ℝ) := by
  classical
  obtain ⟨p, hp, heff⟩ := huns; rw [dataProfile_def]
  have hsub : problems.filter (fun q ↦ effort q ≤ (ζ : WithTop ℝ)) ⊆ problems.erase p := by
    intro q hq; rw [Finset.mem_filter] at hq; refine Finset.mem_erase.mpr ⟨?_, hq.1⟩
    rintro rfl; have hle := hq.2; rw [heff] at hle; exact WithTop.coe_ne_top (top_unique hle)
  have hcard_real : ((problems.filter (fun q ↦ effort q ≤ (ζ : WithTop ℝ))).card : ℝ) ≤
      (problems.card : ℝ) - 1 := by
    have hc : ((problems.filter (fun q ↦ effort q ≤ (ζ : WithTop ℝ))).card : ℝ) ≤
        ((problems.card - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by
      simpa [Finset.card_erase_of_mem hp] using Finset.card_le_card hsub)
    rwa [Nat.cast_sub hP.card_pos, Nat.cast_one] at hc
  have hpos : (0 : ℝ) < problems.card := Nat.cast_pos.mpr hP.card_pos
  calc ((problems.filter (fun q ↦ effort q ≤ (ζ : WithTop ℝ))).card : ℝ) / (problems.card : ℝ)
      ≤ ((problems.card : ℝ) - 1) / (problems.card : ℝ) :=
        div_le_div_of_nonneg_right hcard_real hpos.le
    _ = 1 - 1 / (problems.card : ℝ) := by field_simp [hpos.ne']

end DataProfile
end Optimization
end
