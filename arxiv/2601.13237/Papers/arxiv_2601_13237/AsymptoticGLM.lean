module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Vladimirov, "Discover the GLM and
   pseudo-Lagrangian equations of fluid dynamics on four pages", arXiv:2601.13237 (v1),
   https://arxiv.org/abs/2601.13237. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_13237/README.md.
-/

public import Papers.arxiv_2601_13237.GLMTheory
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Asymptotic Closure, Linearized Waves, and Quadratic GLM Equations

Formalizes Section 5 (*"How to solve the GLM equations?"*) of V. A. Vladimirov, *"Discover the GLM
and pseudo-Lagrangian equations of fluid dynamics on four pages"* (`arXiv:2601.13237v1`):
- Prescribed-displacement closure (`PrescribedWaveGLMSystem`), turning `\eqref{Euler=GLM}` and
  `\eqref{cont-av}` into a closed four-equation system for `ū` and `⟨p^*_{,i}⟩` (vortex/kinematic
  dynamo formulation).
- Weak-wave and weak-mean-flow asymptotic scaling `ξ̃ = O(ε)`, `p^* = O(ε)`, `ū = O(ε²)` as `ε → 0`
  (`WeakWaveScaling`, `\eqref{weak}`).
- Derivation of the `O(ε)` linearized evolution equations `ξ̃_{i,tt} = -p^*_{,i}` and `ξ̃_{i,i} = 0`
  up to `O(ε²)` residuals (`linearised_momentum_residual_isBigO`,
  `linearised_continuity_dt_residual_isBigO`, `LinearisedGLMEqs`, `\eqref{linearised}`), together
  with potential acceleration (`linearised_accel_curl_free`) and harmonic modified pressure
  (`linearised_pressure_harmonic`).
- Neumann-type `3 × 3` matrix inverse bound `((1 + M ε)⁻¹ - 1)_{mi} = O(ε)`
  (`matrix_inv_one_add_sub_one_isBigO`), `O(ε³)` asymptotic derivation of the quadratic GLM
  continuity equation `ū_{i,i} = ⟨ξ̃_{k,i} D̄ ξ̃_{i,k}⟩` (`quadratic_glmContinuity_residual_isBigO`,
  `QuadraticGLMEqs`, `\eqref{quadratic}`), and `O(ε⁴)` reduction of `Π̄_i` to `Ū_i`
  (`glmPseudomomentum_sub_glmBarU_isBigO`).
- Physical-coordinate reconstruction (`\eqref{split}`–`\eqref{mat-der1}`) and small-amplitude
  approximations `x(x̄, t) - x̄ = O(ε)`, `η^ξ + ξ̃ = 0`, and `u^ξ - (ū + ∂_t ξ̃) = O(ε³)`
  (`actualFromDisp_sub_self_isBigO`, `eta_pullback_add_xi_eq_zero`,
  `uPull_sub_uBar_add_partialT_isBigO`).

## Main declarations

* `PrescribedWaveGLMSystem`: coupled GLM momentum and continuity system for prescribed `ξ̃`.
* `WeakWaveScaling`: `O(ε)` / `O(ε²)` asymptotic scaling hypotheses (`\eqref{weak}`).
* `LinearisedGLMEqs`, `linearised_momentum_residual_isBigO`,
  `linearised_continuity_dt_residual_isBigO`, `linearised_accel_curl_free`,
  `linearised_pressure_harmonic`: `O(ε)` linearized wave equations and potential-flow consequences
  (`\eqref{linearised}`).
* `matrix_inv_one_add_sub_one_isBigO`, `QuadraticGLMEqs`,
  `quadratic_glmContinuity_residual_isBigO`, `glmPseudomomentum_sub_glmBarU_isBigO`: `O(ε²)`
  quadratic GLM equations (`\eqref{quadratic}`) and `O(ε³)` / `O(ε⁴)` remainder bounds.
* `actualFromDisp_sub_self_isBigO`, `eta_pullback_add_xi_eq_zero`,
  `uPull_sub_uBar_add_partialT_isBigO`: physical-coordinate reconstruction approximations.

## Source correspondence

* `main.tex` (`arXiv:2601.13237v1`), Section 5:
  - Prescribed-`ξ̃` closure (lines 439–443): `PrescribedWaveGLMSystem`.
  - `\label{weak}`: `WeakWaveScaling`.
  - `\label{linearised}`: `LinearisedGLMEqs`, `linearised_momentum_residual_isBigO`,
    `linearised_continuity_dt_residual_isBigO`, `linearised_accel_curl_free`,
    `linearised_pressure_harmonic`.
  - `\label{quadratic}`: `matrix_inv_one_add_sub_one_isBigO`, `QuadraticGLMEqs`,
    `quadratic_glmContinuity_residual_isBigO`, `glmPseudomomentum_sub_glmBarU_isBigO`.
  - Physical-variable return (lines 464–466): `actualFromDisp_sub_self_isBigO`,
    `eta_pullback_add_xi_eq_zero`, `uPull_sub_uBar_add_partialT_isBigO`.
-/

public section

open PaperLib
open MeasureTheory Filter Asymptotics
open scoped Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2601_13237

/-! ### Prescribed-displacement closure of the GLM equations -/

/-- Coupled exact GLM system (`\eqref{Euler=GLM}`, `\eqref{cont-av}`) for unknown mean velocity
`ū` and mean modified-pressure gradient `⟨p^*_{,i}⟩` when the zero-mean wave displacement field `ξ̃`
is prescribed (vortex/kinematic dynamo closure, Section 5). -/
def PrescribedWaveGLMSystem {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (xi : Ω → VectorField) (uBar : VectorField) (pStar : Ω → ScalarField)
    (xbar : Coord3) (t : ℝ) : Prop :=
  ensembleAvgVec μ xi xbar t = 0 ∧
    GLMMomentumEqs μ uBar xi pStar xbar t ∧
    GLMContinuityInvEqs μ uBar xi xbar t

theorem prescribedWaveGLMSystem_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (xi : Ω → VectorField) (uBar : VectorField) (pStar : Ω → ScalarField)
    (xbar : Coord3) (t : ℝ) :
    PrescribedWaveGLMSystem μ xi uBar pStar xbar t ↔
      ensembleAvgVec μ xi xbar t = 0 ∧
        GLMMomentumEqs μ uBar xi pStar xbar t ∧
        GLMContinuityInvEqs μ uBar xi xbar t :=
  Iff.rfl

/-! ### Weak-wave and weak-mean-flow asymptotic scaling (`\eqref{weak}`) -/

private theorem isBigO_eps_mul_eps {f g : ℝ → ℝ}
    (hf : f =O[𝓝 (0 : ℝ)] fun ε ↦ ε) (hg : g =O[𝓝 (0 : ℝ)] fun ε ↦ ε) :
    (fun ε ↦ f ε * g ε) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 2 := by
  simpa only [sq] using hf.mul hg

private theorem isBigO_eps_sq_mul_eps {f g : ℝ → ℝ}
    (hf : f =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 2) (hg : g =O[𝓝 (0 : ℝ)] fun ε ↦ ε) :
    (fun ε ↦ f ε * g ε) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 3 := by
  refine (hf.mul hg).congr_right fun ε ↦ ?_
  ring

private theorem isBigO_eps_mul_eps_sq {f g : ℝ → ℝ}
    (hf : f =O[𝓝 (0 : ℝ)] fun ε ↦ ε) (hg : g =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 2) :
    (fun ε ↦ f ε * g ε) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 3 := by
  refine (hf.mul hg).congr_right fun ε ↦ ?_
  ring

private theorem isBigO_eps_sq_mul_eps_sq {f g : ℝ → ℝ}
    (hf : f =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 2) (hg : g =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 2) :
    (fun ε ↦ f ε * g ε) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 := by
  refine (hf.mul hg).congr_right fun ε ↦ ?_
  ring

private theorem isBigO_eps_pow_le {m n : ℕ} (hmn : m ≤ n) :
    (fun ε : ℝ ↦ ε ^ n) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ m := by
  refine IsBigO.of_bound 1 ?_
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
  filter_upwards [hball] with ε hε
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
  have hle1 : |ε| ≤ 1 := hε.le
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg ε) m) (pow_le_one₀ (abs_nonneg ε) hle1)

private theorem isBigO_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ a ∈ s, f a =O[𝓝 (0 : ℝ)] g) :
    (fun ε ↦ ∑ a ∈ s, f a ε) =O[𝓝 (0 : ℝ)] g := by
  have hsum : (∑ a ∈ s, f a) =O[𝓝 (0 : ℝ)] g := IsBigO.sum hf
  refine hsum.congr_left fun ε ↦ ?_
  rw [Finset.sum_apply]

/-- Pointwise weak-wave and weak-mean-flow asymptotic scaling at `(xbar, t)` as `ε → 0`
(`\eqref{weak}`): `ξ̃` and its derivatives up to second order, `η^ξ` derivatives, and `p^*`
(with its gradient) have amplitude `O(ε)`, while `ū` and its first space-time derivatives have
amplitude `O(ε²)`. -/
structure WeakWaveScaling (uBar : ℝ → VectorField) (xi eta : ℝ → VectorField)
    (pStar : ℝ → ScalarField) (xbar : Coord3) (t : ℝ) : Prop where
  xi_bigO : ∀ i : Fin 3, (fun ε ↦ xi ε xbar t i) =O[𝓝 0] fun ε ↦ ε
  xi_dt_bigO : ∀ i : Fin 3,
    (fun ε ↦ partialT (fun y s ↦ xi ε y s i) xbar t) =O[𝓝 0] fun ε ↦ ε
  xi_dx_bigO : ∀ i k : Fin 3,
    (fun ε ↦ partialX k (fun y s ↦ xi ε y s i) xbar t) =O[𝓝 0] fun ε ↦ ε
  xi_dtt_bigO : ∀ i : Fin 3,
    (fun ε ↦ partialT (fun y s ↦ partialT (fun z r ↦ xi ε z r i) y s) xbar t) =O[𝓝 0] fun ε ↦ ε
  xi_dtx_bigO : ∀ i k : Fin 3,
    (fun ε ↦ partialT (fun y s ↦ partialX k (fun z r ↦ xi ε z r i) y s) xbar t) =O[𝓝 0] fun ε ↦ ε
  xi_dxt_bigO : ∀ i k : Fin 3,
    (fun ε ↦ partialX k (fun y s ↦ partialT (fun z r ↦ xi ε z r i) y s) xbar t) =O[𝓝 0] fun ε ↦ ε
  xi_dxx_bigO : ∀ i k m : Fin 3,
    (fun ε ↦ partialX k (fun y s ↦ partialX m (fun z r ↦ xi ε z r i) y s) xbar t) =O[𝓝 0]
      fun ε ↦ ε
  eta_dx_bigO : ∀ k i : Fin 3,
    (fun ε ↦ xiPullback (xi ε) (etaMatrixEntry (eta ε) k i) xbar t) =O[𝓝 0] fun ε ↦ ε
  pStar_bigO : (fun ε ↦ pStar ε xbar t) =O[𝓝 0] fun ε ↦ ε
  pStar_dx_bigO : ∀ i : Fin 3, (fun ε ↦ partialX i (pStar ε) xbar t) =O[𝓝 0] fun ε ↦ ε
  uBar_bigO : ∀ i : Fin 3, (fun ε ↦ uBar ε xbar t i) =O[𝓝 0] fun ε ↦ ε ^ 2
  uBar_dt_bigO : ∀ i : Fin 3,
    (fun ε ↦ partialT (fun y s ↦ uBar ε y s i) xbar t) =O[𝓝 0] fun ε ↦ ε ^ 2
  uBar_dx_bigO : ∀ i k : Fin 3,
    (fun ε ↦ partialX k (fun y s ↦ uBar ε y s i) xbar t) =O[𝓝 0] fun ε ↦ ε ^ 2

namespace WeakWaveScaling

/-- Under `WeakWaveScaling`, `D̄ ξ̃_i - ∂_t ξ̃_i = ū_k ∂_k ξ̃_i = O(ε³)`. -/
theorem materialDeriv_xi_sub_partialT_isBigO {uBar : ℝ → VectorField}
    {xi eta : ℝ → VectorField} {pStar : ℝ → ScalarField} {xbar : Coord3} {t : ℝ}
    (hw : WeakWaveScaling uBar xi eta pStar xbar t) (i : Fin 3) :
    (fun ε ↦ materialDeriv (uBar ε) (fun y s ↦ xi ε y s i) xbar t -
      partialT (fun y s ↦ xi ε y s i) xbar t) =O[𝓝 0] fun ε ↦ ε ^ 3 := by
  have hdiff : (fun ε ↦ materialDeriv (uBar ε) (fun y s ↦ xi ε y s i) xbar t -
      partialT (fun y s ↦ xi ε y s i) xbar t) =
      fun ε ↦ ∑ k : Fin 3, uBar ε xbar t k * partialX k (fun y s ↦ xi ε y s i) xbar t := by
    funext ε
    rw [materialDeriv_def]
    ring
  rw [hdiff]
  exact isBigO_finset_sum Finset.univ fun k _ ↦
    isBigO_eps_sq_mul_eps (hw.uBar_bigO k) (hw.xi_dx_bigO i k)

/-- Under `WeakWaveScaling`, `D̄ ξ̃_i = O(ε)`. -/
theorem materialDeriv_xi_isBigO {uBar : ℝ → VectorField}
    {xi eta : ℝ → VectorField} {pStar : ℝ → ScalarField} {xbar : Coord3} {t : ℝ}
    (hw : WeakWaveScaling uBar xi eta pStar xbar t) (i : Fin 3) :
    (fun ε ↦ materialDeriv (uBar ε) (fun y s ↦ xi ε y s i) xbar t) =O[𝓝 0] fun ε ↦ ε := by
  have hrem := (hw.materialDeriv_xi_sub_partialT_isBigO i).trans
    ((isBigO_eps_pow_le (m := 1) (n := 3) (by norm_num)).congr_right pow_one)
  exact (hrem.add (hw.xi_dt_bigO i)).congr_left fun _ ↦ sub_add_cancel _ _

/-- Under `WeakWaveScaling`, `D̄ ξ̃_{i,k} - ∂_t ξ̃_{i,k} = ū_m ∂_m ξ̃_{i,k} = O(ε³)`. -/
theorem materialDeriv_xi_dx_sub_partialT_isBigO {uBar : ℝ → VectorField}
    {xi eta : ℝ → VectorField} {pStar : ℝ → ScalarField} {xbar : Coord3} {t : ℝ}
    (hw : WeakWaveScaling uBar xi eta pStar xbar t) (i k : Fin 3) :
    (fun ε ↦ materialDeriv (uBar ε) (fun y s ↦ partialX k (fun z r ↦ xi ε z r i) y s) xbar t -
      partialT (fun y s ↦ partialX k (fun z r ↦ xi ε z r i) y s) xbar t) =O[𝓝 0]
      fun ε ↦ ε ^ 3 := by
  have hdiff : (fun ε ↦
      materialDeriv (uBar ε) (fun y s ↦ partialX k (fun z r ↦ xi ε z r i) y s) xbar t -
        partialT (fun y s ↦ partialX k (fun z r ↦ xi ε z r i) y s) xbar t) =
      fun ε ↦ ∑ m : Fin 3,
        uBar ε xbar t m *
          partialX m (fun y s ↦ partialX k (fun z r ↦ xi ε z r i) y s) xbar t := by
    funext ε
    rw [materialDeriv_def]
    ring
  rw [hdiff]
  exact isBigO_finset_sum Finset.univ fun m _ ↦
    isBigO_eps_sq_mul_eps (hw.uBar_bigO m) (hw.xi_dxx_bigO i m k)

/-- Under `WeakWaveScaling`, `D̄ ξ̃_{i,k} = O(ε)`. -/
theorem materialDeriv_xi_dx_isBigO {uBar : ℝ → VectorField}
    {xi eta : ℝ → VectorField} {pStar : ℝ → ScalarField} {xbar : Coord3} {t : ℝ}
    (hw : WeakWaveScaling uBar xi eta pStar xbar t) (i k : Fin 3) :
    (fun ε ↦ materialDeriv (uBar ε) (fun y s ↦ partialX k (fun z r ↦ xi ε z r i) y s) xbar t)
      =O[𝓝 0] fun ε ↦ ε := by
  have hrem := (hw.materialDeriv_xi_dx_sub_partialT_isBigO i k).trans
    ((isBigO_eps_pow_le (m := 1) (n := 3) (by norm_num)).congr_right pow_one)
  exact (hrem.add (hw.xi_dtx_bigO i k)).congr_left fun _ ↦ sub_add_cancel _ _

/-- Under `WeakWaveScaling`, `D̄ ū_i = O(ε²)`. -/
theorem materialDeriv_uBar_isBigO {uBar : ℝ → VectorField}
    {xi eta : ℝ → VectorField} {pStar : ℝ → ScalarField} {xbar : Coord3} {t : ℝ}
    (hw : WeakWaveScaling uBar xi eta pStar xbar t) (i : Fin 3) :
    (fun ε ↦ materialDeriv (uBar ε) (fun y s ↦ uBar ε y s i) xbar t) =O[𝓝 0] fun ε ↦ ε ^ 2 := by
  have hfn : (fun ε ↦ materialDeriv (uBar ε) (fun y s ↦ uBar ε y s i) xbar t) =
      fun ε ↦ partialT (fun y s ↦ uBar ε y s i) xbar t +
        ∑ k : Fin 3, uBar ε xbar t k * partialX k (fun y s ↦ uBar ε y s i) xbar t := by
    funext ε
    rw [materialDeriv_def]
  rw [hfn]
  refine (hw.uBar_dt_bigO i).add (isBigO_finset_sum Finset.univ fun k _ ↦ ?_)
  exact (isBigO_eps_sq_mul_eps_sq (hw.uBar_bigO k) (hw.uBar_dx_bigO i k)).trans
    (isBigO_eps_pow_le (m := 2) (n := 4) (by norm_num))

/-- Under `WeakWaveScaling`, `Π_i = -ξ̃_{k,i} D̄ ξ̃_k = O(ε²)`. -/
theorem pseudomomentum_isBigO {uBar : ℝ → VectorField}
    {xi eta : ℝ → VectorField} {pStar : ℝ → ScalarField} {xbar : Coord3} {t : ℝ}
    (hw : WeakWaveScaling uBar xi eta pStar xbar t) (i : Fin 3) :
    (fun ε ↦ pseudomomentum (uBar ε) (xi ε) xbar t i) =O[𝓝 0] fun ε ↦ ε ^ 2 := by
  have hfn : (fun ε ↦ pseudomomentum (uBar ε) (xi ε) xbar t i) =
      fun ε ↦ -∑ k : Fin 3,
        partialX i (fun y s ↦ xi ε y s k) xbar t *
          materialDeriv (uBar ε) (fun y s ↦ xi ε y s k) xbar t := by
    funext ε
    rw [pseudomomentum_apply]
  rw [hfn]
  exact (isBigO_finset_sum Finset.univ fun k _ ↦
    isBigO_eps_mul_eps (hw.xi_dx_bigO k i) (hw.materialDeriv_xi_isBigO k)).neg_left

end WeakWaveScaling

/-! ### `O(ε)` linearized evolution equations (`\eqref{linearised}`) -/

/-- Exact `O(ε)` linearized wave equations (`\eqref{linearised}`):
`ξ̃_{i,tt} = -p^*_{,i}` for all `i` and `ξ̃_{i,i} = 0`. -/
def LinearisedGLMEqs (xi : VectorField) (pStar : ScalarField) (xbar : Coord3) (t : ℝ) : Prop :=
  (∀ i : Fin 3,
    partialT (fun y s ↦ partialT (fun z r ↦ xi z r i) y s) xbar t = -partialX i pStar xbar t) ∧
  ∑ i : Fin 3, partialX i (fun y s ↦ xi y s i) xbar t = 0

theorem linearisedGLMEqs_iff (xi : VectorField) (pStar : ScalarField) (xbar : Coord3) (t : ℝ) :
    LinearisedGLMEqs xi pStar xbar t ↔
      (∀ i : Fin 3,
        partialT (fun y s ↦ partialT (fun z r ↦ xi z r i) y s) xbar t =
          -partialX i pStar xbar t) ∧
      ∑ i : Fin 3, partialX i (fun y s ↦ xi y s i) xbar t = 0 :=
  Iff.rfl

/-- Asymptotic derivation of the `O(ε)` linearized continuity equation (`\eqref{linearised}`,
second equation) from the exact semi-Lagrangian continuity equation `\eqref{cont-A}` under
`WeakWaveScaling`: `∂_t(ξ̃_{i,i}) = O(ε²)`. -/
theorem linearised_continuity_dt_residual_isBigO
    {uBar xi eta : ℝ → VectorField} {pStar : ℝ → ScalarField} {xbar : Coord3} {t : ℝ}
    (hw : WeakWaveScaling uBar xi eta pStar xbar t)
    (hCont : ∀ᶠ ε in 𝓝 0, SemiLagrangianContinuityEqs (uBar ε) (xi ε) (eta ε) xbar t) :
    (fun ε ↦ ∑ i : Fin 3,
      partialT (fun y s ↦ partialX i (fun z r ↦ xi ε z r i) y s) xbar t) =O[𝓝 0]
      fun ε ↦ ε ^ 2 := by
  have hev : (fun ε ↦ ∑ i : Fin 3,
      partialT (fun y s ↦ partialX i (fun z r ↦ xi ε z r i) y s) xbar t) =ᶠ[𝓝 0]
      fun ε ↦ -(∑ i : Fin 3, partialX i (fun y s ↦ uBar ε y s i) xbar t) -
        (∑ i : Fin 3,
          (materialDeriv (uBar ε) (fun y s ↦ partialX i (fun z r ↦ xi ε z r i) y s) xbar t -
            partialT (fun y s ↦ partialX i (fun z r ↦ xi ε z r i) y s) xbar t)) -
        ∑ k : Fin 3, ∑ i : Fin 3,
          xiPullback (xi ε) (etaMatrixEntry (eta ε) k i) xbar t *
            materialDeriv (uBar ε) (fun y s ↦ partialX k (fun z r ↦ xi ε z r i) y s) xbar t := by
    filter_upwards [hCont] with ε hε
    have hc := (semiLagrangianContinuityEqs_iff (uBar ε) (xi ε) (eta ε) xbar t).mp hε
    rw [Finset.sum_sub_distrib]
    linarith
  have h1 : (fun ε ↦ -(∑ i : Fin 3, partialX i (fun y s ↦ uBar ε y s i) xbar t)) =O[𝓝 0]
      fun ε ↦ ε ^ 2 :=
    (isBigO_finset_sum Finset.univ fun i _ ↦ hw.uBar_dx_bigO i i).neg_left
  have h2 : (fun ε ↦ ∑ i : Fin 3,
      (materialDeriv (uBar ε) (fun y s ↦ partialX i (fun z r ↦ xi ε z r i) y s) xbar t -
        partialT (fun y s ↦ partialX i (fun z r ↦ xi ε z r i) y s) xbar t)) =O[𝓝 0]
      fun ε ↦ ε ^ 2 :=
    (isBigO_finset_sum Finset.univ fun i _ ↦ hw.materialDeriv_xi_dx_sub_partialT_isBigO i i).trans
      (isBigO_eps_pow_le (m := 2) (n := 3) (by norm_num))
  have h3 : (fun ε ↦ ∑ k : Fin 3, ∑ i : Fin 3,
      xiPullback (xi ε) (etaMatrixEntry (eta ε) k i) xbar t *
        materialDeriv (uBar ε) (fun y s ↦ partialX k (fun z r ↦ xi ε z r i) y s) xbar t)
      =O[𝓝 0] fun ε ↦ ε ^ 2 :=
    isBigO_finset_sum Finset.univ fun k _ ↦ isBigO_finset_sum Finset.univ fun i _ ↦
      isBigO_eps_mul_eps (hw.eta_dx_bigO k i) (hw.materialDeriv_xi_dx_isBigO i k)
  exact ((h1.sub h2).sub h3).congr' hev.symm EventuallyEq.rfl

/-- Asymptotic derivation of the `O(ε)` linearized momentum equation (`\eqref{linearised}`, first
equation) from `RepairedSemiLagrangianMomentumEqs` (`\eqref{Euler-full}`) under `WeakWaveScaling`:
`ξ̃_{i,tt} + p^*_{,i} = O(ε²)`. -/
theorem linearised_momentum_residual_isBigO
    {uBar xi eta : ℝ → VectorField} {pStar : ℝ → ScalarField} {xbar : Coord3} {t : ℝ}
    (hw : WeakWaveScaling uBar xi eta pStar xbar t)
    (hMom : ∀ᶠ ε in 𝓝 0, RepairedSemiLagrangianMomentumEqs (uBar ε) (xi ε) (pStar ε) xbar t)
    (hD2_sub : ∀ i : Fin 3,
      (fun ε ↦ materialDeriv (uBar ε)
        (fun y s ↦ materialDeriv (uBar ε) (fun z r ↦ xi ε z r i) y s) xbar t -
          partialT (fun y s ↦ partialT (fun z r ↦ xi ε z r i) y s) xbar t) =O[𝓝 0] fun ε ↦ ε ^ 2)
    (hDPi_bigO : ∀ i : Fin 3,
      (fun ε ↦ materialDeriv (uBar ε)
        (fun y s ↦ uBar ε y s i - pseudomomentum (uBar ε) (xi ε) y s i) xbar t) =O[𝓝 0]
        fun ε ↦ ε ^ 2)
    (hGrad_bigO : ∀ i : Fin 3,
      (fun ε ↦ partialX i (fun y s ↦ ∑ k : Fin 3, uBar ε y s k *
        materialDeriv (uBar ε) (fun z r ↦ xi ε z r k) y s) xbar t) =O[𝓝 0] fun ε ↦ ε ^ 2)
    (i : Fin 3) :
    (fun ε ↦ partialT (fun y s ↦ partialT (fun z r ↦ xi ε z r i) y s) xbar t +
      partialX i (pStar ε) xbar t) =O[𝓝 0] fun ε ↦ ε ^ 2 := by
  have hev : (fun ε ↦ partialT (fun y s ↦ partialT (fun z r ↦ xi ε z r i) y s) xbar t +
      partialX i (pStar ε) xbar t) =ᶠ[𝓝 0]
      fun ε ↦ -(materialDeriv (uBar ε)
          (fun y s ↦ materialDeriv (uBar ε) (fun z r ↦ xi ε z r i) y s) xbar t -
            partialT (fun y s ↦ partialT (fun z r ↦ xi ε z r i) y s) xbar t) -
        (∑ k : Fin 3, partialX i (fun y s ↦ xi ε y s k) xbar t *
          materialDeriv (uBar ε) (fun y s ↦ uBar ε y s k) xbar t) -
        materialDeriv (uBar ε)
          (fun y s ↦ uBar ε y s i - pseudomomentum (uBar ε) (xi ε) y s i) xbar t -
        (∑ k : Fin 3, partialX i (fun y s ↦ uBar ε y s k) xbar t *
          (uBar ε xbar t k - pseudomomentum (uBar ε) (xi ε) xbar t k)) -
        partialX i (fun y s ↦ ∑ k : Fin 3, uBar ε y s k *
          materialDeriv (uBar ε) (fun z r ↦ xi ε z r k) y s) xbar t := by
    filter_upwards [hMom] with ε hε
    have hm := (repairedSemiLagrangianMomentumEqs_iff (uBar ε) (xi ε) (pStar ε) xbar t).mp hε i
    linarith
  have ht2 : (fun ε ↦ ∑ k : Fin 3, partialX i (fun y s ↦ xi ε y s k) xbar t *
      materialDeriv (uBar ε) (fun y s ↦ uBar ε y s k) xbar t) =O[𝓝 0] fun ε ↦ ε ^ 2 :=
    (isBigO_finset_sum Finset.univ fun k _ ↦
      isBigO_eps_mul_eps_sq (hw.xi_dx_bigO k i) (hw.materialDeriv_uBar_isBigO k)).trans
      (isBigO_eps_pow_le (m := 2) (n := 3) (by norm_num))
  have ht4 : (fun ε ↦ ∑ k : Fin 3, partialX i (fun y s ↦ uBar ε y s k) xbar t *
      (uBar ε xbar t k - pseudomomentum (uBar ε) (xi ε) xbar t k)) =O[𝓝 0] fun ε ↦ ε ^ 2 :=
    (isBigO_finset_sum Finset.univ fun k _ ↦ isBigO_eps_sq_mul_eps_sq (hw.uBar_dx_bigO k i)
      ((hw.uBar_bigO k).sub (hw.pseudomomentum_isBigO k))).trans
      (isBigO_eps_pow_le (m := 2) (n := 4) (by norm_num))
  exact (((((hD2_sub i).neg_left.sub ht2).sub (hDPi_bigO i)).sub ht4).sub (hGrad_bigO i)).congr'
    hev.symm EventuallyEq.rfl

/-- Section 5 observation on `\eqref{linearised}`: when `p^*` is spatially `C²`, any solution of
`LinearisedGLMEqs` has irrotational (potential) acceleration `∂_j ξ̃_{i,tt} = ∂_i ξ̃_{j,tt}`. -/
theorem linearised_accel_curl_free {xi : VectorField} {pStar : ScalarField}
    {xbar : Coord3} {t : ℝ}
    (hLin : ∀ᶠ y in 𝓝 xbar, LinearisedGLMEqs xi pStar y t)
    (hpStar : ContDiffAt ℝ 2 (fun y ↦ pStar y t) xbar) (i j : Fin 3) :
    partialX j (fun y s ↦ partialT (fun z r ↦ partialT (fun w τ ↦ xi w τ i) z r) y s) xbar t =
      partialX i (fun y s ↦ partialT (fun z r ↦ partialT (fun w τ ↦ xi w τ j) z r) y s) xbar t := by
  have hev_i : (fun y ↦ partialT (fun z r ↦ partialT (fun w τ ↦ xi w τ i) z r) y t) =ᶠ[𝓝 xbar]
      fun y ↦ -partialX i pStar y t :=
    hLin.mono fun y hy ↦ hy.1 i
  have hev_j : (fun y ↦ partialT (fun z r ↦ partialT (fun w τ ↦ xi w τ j) z r) y t) =ᶠ[𝓝 xbar]
      fun y ↦ -partialX j pStar y t :=
    hLin.mono fun y hy ↦ hy.1 j
  rw [partialX_def, Curvilinear.partialDeriv_congr_eventuallyEq hev_i j,
    partialX_def, Curvilinear.partialDeriv_congr_eventuallyEq hev_j i,
    Curvilinear.partialDeriv_neg, Curvilinear.partialDeriv_neg]
  congr 1
  simp only [partialX_def]
  exact Curvilinear.partialDeriv_comm hpStar j i

/-- Section 5 observation on `\eqref{linearised}`: when `ξ̃` and `p^*` are smooth so spatial and
temporal derivatives commute, `LinearisedGLMEqs` implies that `p^*` is harmonic (`Δ p^* = 0`),
confirming that the homogeneous incompressible Euler model supports only potential solutions at
order `O(ε)`. -/
theorem linearised_pressure_harmonic {xi : VectorField} {pStar : ScalarField}
    {xbar : Coord3} {t : ℝ}
    (hLin : ∀ᶠ q in 𝓝 (xbar, t), LinearisedGLMEqs xi pStar q.1 q.2)
    (hdiff1 : ∀ i : Fin 3, ∀ᶠ s in 𝓝 t,
      DifferentiableAt ℝ (fun r ↦ partialX i (fun w τ ↦ xi w τ i) xbar r) s)
    (hdiff2 : ∀ i : Fin 3,
      DifferentiableAt ℝ
        (fun s ↦ partialT (fun z r ↦ partialX i (fun w τ ↦ xi w τ i) z r) xbar s) t)
    (hcomm : ∀ i : Fin 3,
      partialX i (fun y s ↦ partialT (fun z r ↦ partialT (fun w τ ↦ xi w τ i) z r) y s) xbar t =
        partialT (fun y s ↦ partialT (fun z r ↦ partialX i (fun w τ ↦ xi w τ i) z r) y s) xbar t) :
    ∑ i : Fin 3, partialX i (fun y s ↦ partialX i pStar y s) xbar t = 0 := by
  have hx_cont : ContinuousAt (fun y : Coord3 ↦ (y, t)) xbar :=
    continuousAt_id.prodMk continuousAt_const
  have ht_cont : ContinuousAt (fun s : ℝ ↦ (xbar, s)) t :=
    continuousAt_const.prodMk continuousAt_id
  have hterm : ∀ i : Fin 3,
      partialX i (fun y s ↦ partialX i pStar y s) xbar t =
        -partialT (fun y s ↦ partialT (fun z r ↦ partialX i (fun w τ ↦ xi w τ i) z r) y s)
          xbar t := by
    intro i
    have hev_x : (fun y ↦ partialX i pStar y t) =ᶠ[𝓝 xbar]
        fun y ↦ -partialT (fun z r ↦ partialT (fun w τ ↦ xi w τ i) z r) y t := by
      filter_upwards [hx_cont.eventually hLin] with y hy
      linarith [hy.1 i]
    rw [partialX_def, Curvilinear.partialDeriv_congr_eventuallyEq hev_x i,
      Curvilinear.partialDeriv_neg, ← partialX_def, hcomm i]
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib, neg_eq_zero]
  have hdiv_zero : ∀ᶠ s in 𝓝 t,
      ∑ i : Fin 3, partialX i (fun w τ ↦ xi w τ i) xbar s = 0 :=
    ht_cont.eventually (hLin.mono fun q hq ↦ hq.2)
  have hdt_zero : ∀ᶠ s in 𝓝 t,
      partialT (fun z r ↦ ∑ i : Fin 3, partialX i (fun w τ ↦ xi w τ i) z r) xbar s = 0 := by
    have hev_nhds : ∀ᶠ s in 𝓝 t,
        ∀ᶠ r in 𝓝 s, ∑ i : Fin 3, partialX i (fun w τ ↦ xi w τ i) xbar r = 0 :=
      eventually_nhds_iff.mpr <| by
        rcases eventually_nhds_iff.mp hdiv_zero with ⟨U, hU_zero, hU_open, htU⟩
        exact ⟨U, fun s hs ↦ Filter.eventually_of_mem (hU_open.mem_nhds hs) hU_zero, hU_open, htU⟩
    filter_upwards [hev_nhds] with s hs
    rw [partialT_def]
    have heq : (fun r ↦ ∑ i : Fin 3, partialX i (fun w τ ↦ xi w τ i) xbar r) =ᶠ[𝓝 s]
        fun _ ↦ 0 := hs
    rw [heq.deriv_eq, deriv_const]
  have hdt_sum_ev : (fun s ↦ ∑ i : Fin 3,
      partialT (fun z r ↦ partialX i (fun w τ ↦ xi w τ i) z r) xbar s) =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [eventually_all.mpr hdiff1, hdt_zero] with s hs_diff hs_zero
    rw [← partialT_finset_sum Finset.univ
      (φ := fun i z r ↦ partialX i (fun w τ ↦ xi w τ i) z r) (fun i _ ↦ hs_diff i), hs_zero]
  have hdtt :
      partialT (fun y s ↦ ∑ i : Fin 3,
        partialT (fun z r ↦ partialX i (fun w τ ↦ xi w τ i) z r) y s) xbar t = 0 := by
    rw [partialT_def, hdt_sum_ev.deriv_eq, deriv_const]
  rw [← partialT_finset_sum Finset.univ
    (φ := fun i y s ↦ partialT (fun z r ↦ partialX i (fun w τ ↦ xi w τ i) z r) y s)
    (fun i _ ↦ hdiff2 i), hdtt]

/-! ### `O(ε²)` quadratic GLM equations (`\eqref{quadratic}`) -/

/-- First-order Neumann bound for `3 × 3` matrices: if every entry of `M ε` is `O(ε)` as `ε → 0`,
then `(1 + M ε)` is eventually invertible and `((1 + M ε)⁻¹ - 1)_{mi} = O(ε)`. -/
theorem matrix_inv_one_add_sub_one_isBigO {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ i j : Fin 3, (fun ε ↦ M ε i j) =O[𝓝 0] fun ε ↦ ε) (m i : Fin 3) :
    (fun ε ↦ ((1 + M ε)⁻¹ - 1) m i) =O[𝓝 0] fun ε ↦ ε := by
  have hM_tendsto : ∀ a b : Fin 3, Tendsto (fun ε ↦ M ε a b) (𝓝 0) (𝓝 0) :=
    fun a b ↦ (hM a b).trans_tendsto (continuous_id.tendsto 0)
  have hA_tendsto : ∀ a b : Fin 3,
      Tendsto (fun ε ↦ (1 + M ε) a b) (𝓝 0) (𝓝 ((1 : Matrix (Fin 3) (Fin 3) ℝ) a b)) := by
    intro a b
    simpa only [Matrix.add_apply, add_zero] using tendsto_const_nhds.add (hM_tendsto a b)
  have hdet_tendsto : Tendsto (fun ε ↦ (1 + M ε).det) (𝓝 0) (𝓝 1) := by
    have hdet1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := Matrix.det_one
    rw [← hdet1]
    simp only [Matrix.det_apply']
    refine tendsto_finsetSum _ fun σ _ ↦ ?_
    exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun j _ ↦ hA_tendsto (σ j) j)
  have hdet_ge : ∀ᶠ ε in 𝓝 (0 : ℝ), (1 / 2 : ℝ) ≤ |(1 + M ε).det| := by
    have hball : Metric.ball (1 : ℝ) (1 / 2) ∈ 𝓝 (1 : ℝ) :=
      Metric.ball_mem_nhds 1 (by norm_num)
    filter_upwards [hdet_tendsto.eventually hball] with ε hε
    rw [Real.dist_eq] at hε
    have hpos : (1 / 2 : ℝ) < (1 + M ε).det := by linarith [abs_lt.mp hε]
    exact le_trans hpos.le (le_abs_self _)
  have hadj_tendsto : ∀ a b : Fin 3,
      Tendsto (fun ε ↦ (1 + M ε).adjugate a b) (𝓝 0)
        (𝓝 ((1 : Matrix (Fin 3) (Fin 3) ℝ).adjugate a b)) := by
    intro a b
    simp only [Matrix.adjugate_apply, Matrix.det_apply']
    refine tendsto_finsetSum _ fun σ _ ↦ ?_
    refine tendsto_const_nhds.mul (tendsto_finsetProd _ fun j _ ↦ ?_)
    by_cases hjb : σ j = b
    · simp only [hjb, Matrix.updateRow_self]
      exact tendsto_const_nhds
    · simp only [Matrix.updateRow_ne hjb]
      exact hA_tendsto (σ j) j
  have hinv_bigO : ∀ a b : Fin 3,
      (fun ε ↦ (1 + M ε)⁻¹ a b) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) := by
    intro a b
    have hadj_bigO : (fun ε ↦ (1 + M ε).adjugate a b) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
      (hadj_tendsto a b).isBigO_one ℝ
    rcases hadj_bigO.bound with ⟨C, hC⟩
    refine IsBigO.of_bound (2 * max C 0) ?_
    filter_upwards [hdet_ge, hC] with ε hdet hCe
    have hdet_ne : (1 + M ε).det ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hdet
      linarith
    have hinv_eq : (1 + M ε)⁻¹ a b = (1 + M ε).adjugate a b / (1 + M ε).det := by
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]
    rw [hinv_eq, Real.norm_eq_abs, abs_div, Real.norm_eq_abs, abs_one, mul_one]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hCe
    have hC_le : |(1 + M ε).adjugate a b| ≤ max C 0 := hCe.trans (le_max_left C 0)
    have hpos_det : 0 < |(1 + M ε).det| := lt_of_lt_of_le (by norm_num) hdet
    rw [div_le_iff₀ hpos_det]
    calc
      |(1 + M ε).adjugate a b| ≤ max C 0 := hC_le
      _ = 2 * max C 0 * (1 / 2) := by ring
      _ ≤ 2 * max C 0 * |(1 + M ε).det| :=
        mul_le_mul_of_nonneg_left hdet (mul_nonneg (by norm_num) (le_max_right C 0))
  have hev_id : (fun ε ↦ ((1 + M ε)⁻¹ - 1) m i) =ᶠ[𝓝 0]
      fun ε ↦ -∑ k : Fin 3, (1 + M ε)⁻¹ m k * M ε k i := by
    filter_upwards [hdet_ge] with ε hdet
    have hdet_ne : (1 + M ε).det ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hdet
      linarith
    have hmul : (1 + M ε)⁻¹ * (1 + M ε) = 1 :=
      Matrix.nonsing_inv_mul (1 + M ε) (isUnit_iff_ne_zero.mpr hdet_ne)
    rw [Matrix.mul_add, Matrix.mul_one] at hmul
    have hentry := congrFun (congrFun hmul m) i
    rw [Matrix.add_apply, Matrix.mul_apply] at hentry
    rw [Matrix.sub_apply]
    linarith
  have hsum_bigO : (fun ε ↦ -∑ k : Fin 3, (1 + M ε)⁻¹ m k * M ε k i) =O[𝓝 0] fun ε ↦ ε := by
    refine (isBigO_finset_sum Finset.univ fun k _ ↦ ?_).neg_left
    exact ((hinv_bigO m k).mul (hM k i)).congr_right fun ε ↦ one_mul ε
  exact hsum_bigO.congr' hev_id.symm EventuallyEq.rfl

/-- Coupled `O(ε²)` quadratic GLM governing equations (`\eqref{quadratic}`):
exact GLM momentum `D̄ (ū_i - Π̄_i) + ū_{k,i} (ū_k - Π̄_k) = -⟨p^*_{,i}⟩` paired with the quadratic
GLM continuity equation `ū_{i,i} = ⟨ξ̃_{k,i} D̄ ξ̃_{i,k}⟩`. -/
def QuadraticGLMEqs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (uBar : VectorField) (xi : Ω → VectorField) (pStar : Ω → ScalarField)
    (xbar : Coord3) (t : ℝ) : Prop :=
  GLMMomentumEqs μ uBar xi pStar xbar t ∧
    ∑ i : Fin 3, partialX i (fun y s ↦ uBar y s i) xbar t =
      ensembleAvg μ (fun ω y s ↦
        ∑ k : Fin 3, ∑ i : Fin 3,
          partialX i (fun z r ↦ xi ω z r k) y s *
            materialDeriv uBar (fun z r ↦ partialX k (fun w τ ↦ xi ω w τ i) z r) y s) xbar t

theorem quadraticGLMEqs_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (uBar : VectorField) (xi : Ω → VectorField) (pStar : Ω → ScalarField)
    (xbar : Coord3) (t : ℝ) :
    QuadraticGLMEqs μ uBar xi pStar xbar t ↔
      GLMMomentumEqs μ uBar xi pStar xbar t ∧
        ∑ i : Fin 3, partialX i (fun y s ↦ uBar y s i) xbar t =
          ensembleAvg μ (fun ω y s ↦
            ∑ k : Fin 3, ∑ i : Fin 3,
              partialX i (fun z r ↦ xi ω z r k) y s *
                materialDeriv uBar (fun z r ↦ partialX k (fun w τ ↦ xi ω w τ i) z r) y s) xbar t :=
  Iff.rfl

/-- Asymptotic derivation of the `O(ε²)` quadratic GLM continuity equation (`\eqref{quadratic}`,
second equation) from the exact `GLMContinuityInvEqs` (`\eqref{cont-av}`): when the pointwise
cubic remainder `(D̄ ξ̃_{i,k}) ξ̃_{k,m} ((I + ∇ξ̃)⁻¹ - I)_{mi}` is dominated by `C(ω) |ε|³` with
integrable `C`, `ū_{i,i} - ⟨ξ̃_{k,i} D̄ ξ̃_{i,k}⟩ = O(ε³)`. -/
theorem quadratic_glmContinuity_residual_isBigO {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {uBar : ℝ → VectorField} {xi : ℝ → Ω → VectorField}
    {C : Ω → ℝ} {xbar : Coord3} {t : ℝ}
    (hCont : ∀ᶠ ε in 𝓝 0, GLMContinuityInvEqs μ (uBar ε) (xi ε) xbar t)
    (hInt_exact : ∀ᶠ ε in 𝓝 0, Integrable (fun ω ↦
      ∑ k : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3,
        materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) xbar t *
          partialX m (fun z r ↦ xi ε ω z r k) xbar t *
          (spatialJacobian (actualFromDisp (xi ε ω)) xbar t)⁻¹ m i) μ)
    (hInt_quad : ∀ᶠ ε in 𝓝 0, Integrable (fun ω ↦
      ∑ k : Fin 3, ∑ i : Fin 3,
        partialX i (fun z r ↦ xi ε ω z r k) xbar t *
          materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) xbar t) μ)
    (hC_int : Integrable C μ)
    (hRem_bound : ∀ᶠ ε in 𝓝 0, ∀ᵐ ω ∂μ,
      |∑ k : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3,
        materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) xbar t *
          partialX m (fun z r ↦ xi ε ω z r k) xbar t *
          ((spatialJacobian (actualFromDisp (xi ε ω)) xbar t)⁻¹ - 1) m i| ≤
        C ω * |ε| ^ 3) :
    (fun ε ↦ (∑ i : Fin 3, partialX i (fun y s ↦ uBar ε y s i) xbar t) -
      ensembleAvg μ (fun ω y s ↦
        ∑ k : Fin 3, ∑ i : Fin 3,
          partialX i (fun z r ↦ xi ε ω z r k) y s *
            materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) y s)
        xbar t) =O[𝓝 0] fun ε ↦ ε ^ 3 := by
  refine IsBigO.of_bound (∫ ω, C ω ∂μ) ?_
  filter_upwards [hCont, hInt_exact, hInt_quad, hRem_bound] with ε hC_eq hIe hIq hRb
  rw [glmContinuityInvEqs_iff] at hC_eq
  have hpoint : ∀ ω,
      (∑ k : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3,
          materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) xbar t *
            partialX m (fun z r ↦ xi ε ω z r k) xbar t *
            (spatialJacobian (actualFromDisp (xi ε ω)) xbar t)⁻¹ m i) -
        (∑ k : Fin 3, ∑ i : Fin 3,
          partialX i (fun z r ↦ xi ε ω z r k) xbar t *
            materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) xbar t) =
        ∑ k : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3,
          materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) xbar t *
            partialX m (fun z r ↦ xi ε ω z r k) xbar t *
            ((spatialJacobian (actualFromDisp (xi ε ω)) xbar t)⁻¹ - 1) m i := by
    intro ω
    have hsplit : ∀ k i : Fin 3,
        (∑ m : Fin 3,
            materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) xbar t *
              partialX m (fun z r ↦ xi ε ω z r k) xbar t *
              (spatialJacobian (actualFromDisp (xi ε ω)) xbar t)⁻¹ m i) -
          partialX i (fun z r ↦ xi ε ω z r k) xbar t *
            materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) xbar t =
          ∑ m : Fin 3,
            materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) xbar t *
              partialX m (fun z r ↦ xi ε ω z r k) xbar t *
              ((spatialJacobian (actualFromDisp (xi ε ω)) xbar t)⁻¹ - 1) m i := by
      intro k i
      have hone : partialX i (fun z r ↦ xi ε ω z r k) xbar t *
          materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) xbar t =
          ∑ m : Fin 3,
            materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) xbar t *
              partialX m (fun z r ↦ xi ε ω z r k) xbar t *
              (1 : Matrix (Fin 3) (Fin 3) ℝ) m i := by
        simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        ring
      rw [hone, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.sub_apply]
      ring
    simp_rw [← Finset.sum_sub_distrib, hsplit]
  have hdiff_eq :
      (∑ i : Fin 3, partialX i (fun y s ↦ uBar ε y s i) xbar t) -
        ensembleAvg μ (fun ω y s ↦
          ∑ k : Fin 3, ∑ i : Fin 3,
            partialX i (fun z r ↦ xi ε ω z r k) y s *
              materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) y s)
          xbar t =
        ∫ ω, (∑ k : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3,
          materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) xbar t *
            partialX m (fun z r ↦ xi ε ω z r k) xbar t *
            ((spatialJacobian (actualFromDisp (xi ε ω)) xbar t)⁻¹ - 1) m i) ∂μ := by
    rw [hC_eq, ensembleAvg_apply, ensembleAvg_apply, ← integral_sub hIe hIq]
    exact integral_congr_ae (Eventually.of_forall hpoint)
  have hRem_int : Integrable (fun ω ↦
      ∑ k : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3,
        materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) xbar t *
          partialX m (fun z r ↦ xi ε ω z r k) xbar t *
          ((spatialJacobian (actualFromDisp (xi ε ω)) xbar t)⁻¹ - 1) m i) μ := by
    have hfun : (fun ω ↦ ∑ k : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3,
        materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) xbar t *
          partialX m (fun z r ↦ xi ε ω z r k) xbar t *
          ((spatialJacobian (actualFromDisp (xi ε ω)) xbar t)⁻¹ - 1) m i) =
        fun ω ↦ (∑ k : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3,
          materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) xbar t *
            partialX m (fun z r ↦ xi ε ω z r k) xbar t *
            (spatialJacobian (actualFromDisp (xi ε ω)) xbar t)⁻¹ m i) -
          ∑ k : Fin 3, ∑ i : Fin 3,
            partialX i (fun z r ↦ xi ε ω z r k) xbar t *
              materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) xbar t :=
      funext fun ω ↦ (hpoint ω).symm
    rw [hfun]
    simpa only [sub_eq_add_neg] using hIe.fun_add hIq.fun_neg
  rw [hdiff_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  calc
    |∫ ω, (∑ k : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3,
        materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) xbar t *
          partialX m (fun z r ↦ xi ε ω z r k) xbar t *
          ((spatialJacobian (actualFromDisp (xi ε ω)) xbar t)⁻¹ - 1) m i) ∂μ|
        ≤ ∫ ω, |∑ k : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3,
            materialDeriv (uBar ε) (fun z r ↦ partialX k (fun w τ ↦ xi ε ω w τ i) z r) xbar t *
              partialX m (fun z r ↦ xi ε ω z r k) xbar t *
              ((spatialJacobian (actualFromDisp (xi ε ω)) xbar t)⁻¹ - 1) m i| ∂μ :=
          abs_integral_le_integral_abs
    _ ≤ ∫ ω, C ω * |ε| ^ 3 ∂μ :=
          integral_mono_ae hRem_int.abs (hC_int.mul_const (|ε| ^ 3)) hRb
    _ = (∫ ω, C ω ∂μ) * |ε| ^ 3 := integral_mul_const (|ε| ^ 3) C

/-- Under `ū = O(ε²)` and `Ā_{ik} = O(ε²)`, the difference `Π̄_i - Ū_i = ∑_k Ā_{ik} ū_k` in
`\eqref{Euler=GLM}` is `O(ε⁴)`, so `Π̄_i` agrees with `Ū_i = -⟨ξ̃_{m,i} ξ̃_{m,t}⟩` throughout the
`O(ε²)` regime (`\eqref{quadratic}`). -/
theorem glmPseudomomentum_sub_glmBarU_isBigO {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {uBar : ℝ → VectorField} {xi : ℝ → Ω → VectorField}
    {xbar : Coord3} {t : ℝ} (i : Fin 3)
    (hUT_int : ∀ᶠ ε in 𝓝 0, ∀ m : Fin 3, Integrable
      (fun ω ↦ partialX i (fun z r ↦ xi ε ω z r m) xbar t *
        partialT (fun z r ↦ xi ε ω z r m) xbar t) μ)
    (hXX_int : ∀ᶠ ε in 𝓝 0, ∀ m k : Fin 3, Integrable
      (fun ω ↦ partialX i (fun z r ↦ xi ε ω z r m) xbar t *
        partialX k (fun z r ↦ xi ε ω z r m) xbar t) μ)
    (hBarA_bigO : ∀ k : Fin 3,
      (fun ε ↦ glmBarA μ (xi ε) xbar t i k) =O[𝓝 0] fun ε ↦ ε ^ 2)
    (huBar_bigO : ∀ k : Fin 3, (fun ε ↦ uBar ε xbar t k) =O[𝓝 0] fun ε ↦ ε ^ 2) :
    (fun ε ↦ glmPseudomomentum μ (uBar ε) (xi ε) xbar t i -
      glmBarU μ (xi ε) xbar t i) =O[𝓝 0] fun ε ↦ ε ^ 4 := by
  have hev : (fun ε ↦ glmPseudomomentum μ (uBar ε) (xi ε) xbar t i -
      glmBarU μ (xi ε) xbar t i) =ᶠ[𝓝 0]
      fun ε ↦ ∑ k : Fin 3, glmBarA μ (xi ε) xbar t i k * uBar ε xbar t k := by
    filter_upwards [hUT_int, hXX_int] with ε hUT hXX
    linarith [glmPseudomomentum_eq_barU_add_barA (uBar := uBar ε) i hUT hXX]
  exact (isBigO_finset_sum Finset.univ fun k _ ↦
    isBigO_eps_sq_mul_eps_sq (hBarA_bigO k) (huBar_bigO k)).congr' hev.symm EventuallyEq.rfl

/-! ### Physical-coordinate reconstruction (`\eqref{split}`–`\eqref{mat-der1}`) -/

/-- Small-amplitude coordinate approximation `x(x̄, t) - x̄ = O(ε)` (`x̄ ≃ x` in Section 5). -/
theorem actualFromDisp_sub_self_isBigO {uBar xi eta : ℝ → VectorField}
    {pStar : ℝ → ScalarField} {xbar : Coord3} {t : ℝ}
    (hw : WeakWaveScaling uBar xi eta pStar xbar t) (i : Fin 3) :
    (fun ε ↦ actualFromDisp (xi ε) xbar t i - xbar i) =O[𝓝 0] fun ε ↦ ε := by
  have hfn : (fun ε ↦ actualFromDisp (xi ε) xbar t i - xbar i) = fun ε ↦ xi ε xbar t i := by
    funext ε
    simp [actualFromDisp_apply]
  rw [hfn]
  exact hw.xi_bigO i

/-- Exact reciprocity `η^ξ + ξ̃ = 0` (`\eqref{split-1}`), justifying `η^ξ ≃ -ξ̃` in Section 5. -/
theorem eta_pullback_add_xi_eq_zero {xi eta : VectorField} {xbar : Coord3} {t : ℝ}
    (hLeft : refFromDisp eta (actualFromDisp xi xbar t) t = xbar) :
    xiPullbackVec xi eta xbar t + xi xbar t = 0 := by
  rw [xiPullbackVec_apply, eta_pullback_eq_neg_xi hLeft, neg_add_cancel]

/-- Small-amplitude physical velocity reconstruction `u^ξ - (ū + ∂_t ξ̃) = O(ε³)` from
`\eqref{mat-der1}` under `WeakWaveScaling`. -/
theorem uPull_sub_uBar_add_partialT_isBigO {uBar uPull xi eta : ℝ → VectorField}
    {pStar : ℝ → ScalarField} {xbar : Coord3} {t : ℝ}
    (hw : WeakWaveScaling uBar xi eta pStar xbar t)
    (huPull_eq : ∀ᶠ ε in 𝓝 0,
      uPull ε xbar t = uBar ε xbar t +
        WithLp.toLp 2 fun k ↦ materialDeriv (uBar ε) (fun y s ↦ xi ε y s k) xbar t)
    (i : Fin 3) :
    (fun ε ↦ uPull ε xbar t i -
      (uBar ε xbar t i + partialT (fun y s ↦ xi ε y s i) xbar t)) =O[𝓝 0] fun ε ↦ ε ^ 3 := by
  have hev : (fun ε ↦ uPull ε xbar t i -
      (uBar ε xbar t i + partialT (fun y s ↦ xi ε y s i) xbar t)) =ᶠ[𝓝 0]
      fun ε ↦ materialDeriv (uBar ε) (fun y s ↦ xi ε y s i) xbar t -
        partialT (fun y s ↦ xi ε y s i) xbar t := by
    filter_upwards [huPull_eq] with ε hε
    have hi := congrArg (fun v : Coord3 ↦ v i) hε
    simp only [PiLp.add_apply] at hi
    linarith
  exact (hw.materialDeriv_xi_sub_partialT_isBigO i).congr' hev.symm EventuallyEq.rfl

end Papers.arxiv_2601_13237
