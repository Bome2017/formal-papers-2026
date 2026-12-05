module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oren Bassik, Alexander Demin, Alexey
   Ovchinnikov, "Practical Algebraic Parameter Estimation for Noisy Data via Gaussian Process
   Regression", arXiv:2609.30451 (v1), https://arxiv.org/abs/2609.30451. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GaussianProcess.RationalQuadratic
public import PaperLib.Statistics.GaussianProcess.SquaredExponential
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Papers.arxiv_2609_30451.GPRDerivatives
public import Papers.arxiv_2609_30451.LocalErrorBound

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Differential-Algebraic Parameter Estimation Examples and End-to-End GPR Error Bounds

This module formalizes the state-space formulation, shooting and validation pipeline definitions,
end-to-end GPR-coupled fixed-design error bounds, differential-algebraic toy ODE example with
concrete SE and RQ Gaussian Process Regression non-vacuity witnesses, and controlled CSTR example:

1. **State-Space ODE & Pipeline Formulations**:
   `IsStateSpaceTrajectory`, exponentially warped shooting points `warpedShootingPoint` with
   endpoint and monotonicity guarantees, and the trajectory sum-of-squared-errors objective
   `trajectorySSE`.
2. **End-to-End GPR-Coupled Fixed-Design Corollaries**:
   `fixed_design_local_error_bound_gpr`, `fixed_design_local_error_bound_mvPolynomial_gpr`, and
   `hasLaw_sensitivity_algebraic_error_gpr`, specializing the fixed-design local error bound and
   linearized Gaussian law directly to stacked GPR derivative estimators.
3. **Differential-Algebraic Toy ODE Example**:
   the 5-equation square system `toyDaeSystem`, unique root recovery
   `mvPolynomialSquareEval_toyDaeSystem_iff` and `mvPolynomialSquareEval_toyDaeSystem_exact_iff`,
   partial Jacobians and sensitivity matrix (`det J_z = 2`), the analytic solution `toyOdeSol`,
   an explicit-radius (`ρ = 1 / 4`, `C = 6`) local root recovery theorem, and joint non-vacuity
   witnesses instantiating `fixed_design_local_error_bound_mvPolynomial_gpr` for both
   `squaredExpKernel` and `rationalQuadKernel` with a global `C^∞` polynomial prior mean
   `toyPriorMean` yielding zero reconstruction bias while differing from `toyOdeSol`.
4. **Controlled CSTR Example**:
   the known sinusoidal input `cstrInput` with closed-form `iteratedDeriv`, measured output
   `cstrOutput`, heat balance `cstrHeatBalance`, three-state ODE right-hand sides, and exact
   latent-factor scaling invariance `cstrHeatBalance_scale_invariant`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* `\label{eq:x_state_dynamics}`, `\label{eq:y_output}` (`main.tex:146-153`):
  `IsStateSpaceTrajectory`.
* `\label{step:multi-time-points}`, `\label{method:step7}` (`main.tex:317-328`):
  `warpedShootingPoint`, `trajectorySSE`.
* `\label{ssec:diff_alg_approach}` (`main.tex:160-209`): `toyDaeSystem`, `toyDaeData`,
  `toyDaeRoot`, `toyDaeProj`, `mvPolynomialSquareEval_toyDaeSystem_iff`,
  `mvPolynomialSquareEval_toyDaeSystem_exact_iff`, `jacobianZ_toyDaeSystem`,
  `det_jacobianZ_toyDaeSystem`, `jacobianD_toyDaeSystem`, `sensitivityMatrix_toyDaeSystem`,
  `toyOdeSol`, `toyPriorMean`, `toyDae_squaredExp_gpr_nonvacuity`,
  `toyDae_rationalQuad_gpr_nonvacuity`.
* `\label{thm:fixed-design-local}`, `\label{eq:fixed-design-linear-law}` (`main.tex:419-499`):
  `fixed_design_local_error_bound_gpr`, `fixed_design_local_error_bound_mvPolynomial_gpr`,
  `hasLaw_sensitivity_algebraic_error_gpr`.
* `\label{sec:examples}` (`main.tex:571-631`): `cstrInput`, `cstrOutput`, `cstrHeatBalance`,
  `cstrConcentrationRhs`, `cstrTempRhs`, `cstrArrheniusRhs`, `cstrHeatBalance_scale_invariant`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Matrix
open scoped NNReal ContDiff Topology Matrix.Norms.Operator

namespace Papers.arxiv_2609_30451

/-! ### State-space ODE & pipeline formulations -/

/-- State-space ODE trajectory predicate: `x` solves $x'(t) = f(x(t), u(t), p)$ within `s` and
`y` matches $y(t) = g(x(t), u(t), p)$ on `s`. -/
def IsStateSpaceTrajectory {X U P Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → U → P → X) (g : X → U → P → Y)
    (u : ℝ → U) (p : P) (s : Set ℝ) (x : ℝ → X) (y : ℝ → Y) : Prop :=
  (∀ t ∈ s, HasDerivWithinAt x (f (x t) (u t) p) s t) ∧
    (∀ t ∈ s, y t = g (x t) (u t) p)

/-- Unfolding characterization of `IsStateSpaceTrajectory`. -/
theorem isStateSpaceTrajectory_iff {X U P Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → U → P → X) (g : X → U → P → Y)
    (u : ℝ → U) (p : P) (s : Set ℝ) (x : ℝ → X) (y : ℝ → Y) :
    IsStateSpaceTrajectory f g u p s x y ↔
      (∀ t ∈ s, HasDerivWithinAt x (f (x t) (u t) p) s t) ∧
        (∀ t ∈ s, y t = g (x t) (u t) p) := by rfl

/-- Exponentially warped shooting point $t_{\min} + \frac{e^{3 r / 19} - 1}{e^3 - 1}
(t_{\max} - t_{\min})$ for 0-based index $r \in \{0, \dots, 19\}$. -/
noncomputable def warpedShootingPoint (tMin tMax : ℝ) (r : ℕ) : ℝ :=
  tMin + (Real.exp (3 * ((r : ℝ) / 19)) - 1) / (Real.exp 3 - 1) * (tMax - tMin)

/-- Unfolding equation for `warpedShootingPoint`. -/
theorem warpedShootingPoint_def (tMin tMax : ℝ) (r : ℕ) :
    warpedShootingPoint tMin tMax r =
      tMin + (Real.exp (3 * ((r : ℝ) / 19)) - 1) / (Real.exp 3 - 1) * (tMax - tMin) := by rfl

/-- At initial index `r = 0`, `warpedShootingPoint` equals `tMin`. -/
@[simp]
theorem warpedShootingPoint_zero (tMin tMax : ℝ) :
    warpedShootingPoint tMin tMax 0 = tMin := by
  simp [warpedShootingPoint_def]

/-- At terminal index `r = 19`, `warpedShootingPoint` equals `tMax`. -/
@[simp]
theorem warpedShootingPoint_nineteen (tMin tMax : ℝ) :
    warpedShootingPoint tMin tMax 19 = tMax := by
  rw [warpedShootingPoint_def]
  have hexp : Real.exp 3 - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < Real.exp 3 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  rw [show 3 * (((19 : ℕ) : ℝ) / 19) = 3 by norm_num, div_self hexp]
  ring

/-- When `tMin ≤ tMax`, `warpedShootingPoint tMin tMax` is monotone in the index `r`. -/
theorem warpedShootingPoint_mono {tMin tMax : ℝ} (ht : tMin ≤ tMax) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    warpedShootingPoint tMin tMax r₁ ≤ warpedShootingPoint tMin tMax r₂ := by
  rw [warpedShootingPoint_def, warpedShootingPoint_def]
  have hden : 0 < Real.exp 3 - 1 := by
    have hgt : (1 : ℝ) < Real.exp 3 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have hdiff : 0 ≤ tMax - tMin := sub_nonneg.mpr ht
  have hr_cast : (r₁ : ℝ) ≤ (r₂ : ℝ) := Nat.cast_le.mpr hr
  have hexp_le : Real.exp (3 * ((r₁ : ℝ) / 19)) ≤ Real.exp (3 * ((r₂ : ℝ) / 19)) :=
    Real.exp_le_exp.mpr (by gcongr)
  gcongr

/-- For `tMin ≤ tMax` and `r ≤ 19`, `warpedShootingPoint tMin tMax r` lies in `[tMin, tMax]`. -/
theorem warpedShootingPoint_mem_Icc {tMin tMax : ℝ} (ht : tMin ≤ tMax) {r : ℕ} (hr : r ≤ 19) :
    warpedShootingPoint tMin tMax r ∈ Set.Icc tMin tMax :=
  ⟨le_trans (by simp) (warpedShootingPoint_mono ht (Nat.zero_le r)),
    le_trans (warpedShootingPoint_mono ht hr) (by simp)⟩

/-- Trajectory sum of squared errors
$\sum_{\ell=1}^m \sum_{j=1}^N (y_{\ell, \mathrm{model}}(t_j) - y_{\ell, \mathrm{data}}(t_j))^2$.
-/
def trajectorySSE {m N : ℕ} (yModel : Fin m → ℝ → ℝ) (tGrid : Fin N → ℝ)
    (yData : Fin m → Fin N → ℝ) : ℝ :=
  ∑ l : Fin m, ∑ j : Fin N, (yModel l (tGrid j) - yData l j) ^ 2

/-- Unfolding equation for `trajectorySSE`. -/
theorem trajectorySSE_def {m N : ℕ} (yModel : Fin m → ℝ → ℝ) (tGrid : Fin N → ℝ)
    (yData : Fin m → Fin N → ℝ) :
    trajectorySSE yModel tGrid yData =
      ∑ l : Fin m, ∑ j : Fin N, (yModel l (tGrid j) - yData l j) ^ 2 := by rfl

/-- `trajectorySSE` is always nonnegative. -/
theorem trajectorySSE_nonneg {m N : ℕ} (yModel : Fin m → ℝ → ℝ) (tGrid : Fin N → ℝ)
    (yData : Fin m → Fin N → ℝ) :
    0 ≤ trajectorySSE yModel tGrid yData := by
  rw [trajectorySSE_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `trajectorySSE` vanishes if and only if the simulated outputs match the data at every
output channel and grid time. -/
theorem trajectorySSE_eq_zero_iff {m N : ℕ} (yModel : Fin m → ℝ → ℝ) (tGrid : Fin N → ℝ)
    (yData : Fin m → Fin N → ℝ) :
    trajectorySSE yModel tGrid yData = 0 ↔
      ∀ (l : Fin m) (j : Fin N), yModel l (tGrid j) = yData l j := by
  rw [trajectorySSE_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left]
  refine ⟨fun h l j ↦ ?_, fun h l ↦ Finset.sum_eq_zero fun j _ ↦ by simp [h l j]⟩
  have hl := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp (h l) j
    (Finset.mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hl)

/-! ### End-to-end GPR-coupled fixed-design local error corollaries -/

/-- End-to-end GPR-coupled fixed-design local error bound: combining
`fixed_design_local_error_bound` with `gprStackedDerivEst_error_decomp` yields a neighborhood
`V` of `zStar` and constants `ρ, C > 0` depending only on `F`, `(zStar, exactDerivVec f queries)`,
and `P` such that any smooth fixed GPR fit with confidence radius `rδ < ρ` recovers a unique root
`zHat ∈ V` satisfying the parameter-and-state bound with probability at least `1 - δ`. -/
theorem fixed_design_local_error_bound_gpr {nz m q np : ℕ} [NeZero q]
    (F : (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ))
    (zStar : Fin nz → ℝ) (P : Matrix (Fin np) (Fin nz) ℝ)
    (f : Fin m → ℝ → ℝ) (queries : Fin q → Fin m × ℕ × ℝ)
    (hF : ContDiff ℝ (2 : ℕ∞ω) F)
    (hroot : F (zStar, exactDerivVec f queries) = 0)
    (hJz : IsUnit (jacobianZ F zStar (exactDerivVec f queries))) :
    ∃ (V : Set (Fin nz → ℝ)) (ρ C : ℝ),
      IsOpen V ∧ zStar ∈ V ∧ 0 < ρ ∧ 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
        {n : Fin m → ℕ} (mPrior : Fin m → ℝ → ℝ) (k : Fin m → ℝ → ℝ → ℝ)
        (ts : ∀ i, Fin (n i) → ℝ) (σGP σε : Fin m → ℝ)
        (_hm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i))
        (_hk : ∀ i r, ContDiff ℝ (⊤ : ℕ∞) (k i (ts i r)))
        {ε : Ω → EuclideanSpace ℝ (ObsIdx n)},
        HasLaw ε (multivariateGaussian 0 (indepObsCov σε)) μ →
        ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        let d := exactDerivVec f queries
        let b := gprReconstructionBias f mPrior k ts σGP queries
        let W := gprStackedWeightMatrix k ts σGP queries
        let SigmaD := gprDerivCov W (indepObsCov σε)
        let dHat : Ω → Fin q → ℝ := fun om ↦
          gprStackedDerivEst mPrior k ts σGP queries (noiseFreeObs f ts + (ε om).ofLp)
        let rδ : ℝ := fixedDesignRadius b SigmaD δ
        rδ < ρ →
        1 - δ ≤ μ.real {om |
          ‖dHat om - d‖ ≤ rδ ∧
          (∃! zHat, zHat ∈ V ∧ F (zHat, dHat om) = 0) ∧
          ∀ zHat ∈ V, F (zHat, dHat om) = 0 →
            ‖P *ᵥ (zHat - zStar)‖ ≤
              ‖sensitivityMatrix F zStar d P‖ * rδ + C * rδ ^ 2} := by
  obtain ⟨V, ρ, C, hV_open, hzStar_V, hρ_pos, hC_pos, hbound⟩ :=
    fixed_design_local_error_bound F zStar (exactDerivVec f queries) P hF hroot hJz
  refine ⟨V, ρ, C, hV_open, hzStar_V, hρ_pos, hC_pos, ?_⟩
  intro Ω _ μ n mPrior k ts σGP σε hm hk ε hε δ hδ0 hδ1 d b W SigmaD dHat rδ hrδ
  have hinner := hbound μ b W (posSemidef_indepObsCov σε) hε hδ0 hδ1
    (by simpa only [rδ, SigmaD, gprDerivCov_def] using hrδ)
  have hdHat_eq : ∀ om : Ω, dHat om = d + b + W *ᵥ (ε om).ofLp := fun om ↦ by
    have hdecomp := gprStackedDerivEst_error_decomp f ts σGP queries (ε om).ofLp hm hk
    dsimp only [dHat, d, b, W]
    rw [sub_eq_iff_eq_add.mp hdecomp]; abel
  have hevent_eq :
      {om | ‖dHat om - d‖ ≤ rδ ∧
        (∃! zHat, zHat ∈ V ∧ F (zHat, dHat om) = 0) ∧
        ∀ zHat ∈ V, F (zHat, dHat om) = 0 →
          ‖P *ᵥ (zHat - zStar)‖ ≤
            ‖sensitivityMatrix F zStar d P‖ * rδ + C * rδ ^ 2} =
      {om | ‖(d + b + W *ᵥ (ε om).ofLp) - d‖ ≤ fixedDesignRadius b (W * indepObsCov σε * Wᵀ) δ ∧
        (∃! zHat, zHat ∈ V ∧ F (zHat, d + b + W *ᵥ (ε om).ofLp) = 0) ∧
        ∀ zHat ∈ V, F (zHat, d + b + W *ᵥ (ε om).ofLp) = 0 →
          ‖P *ᵥ (zHat - zStar)‖ ≤
            ‖sensitivityMatrix F zStar d P‖ *
              fixedDesignRadius b (W * indepObsCov σε * Wᵀ) δ +
            C * fixedDesignRadius b (W * indepObsCov σε * Wᵀ) δ ^ 2} := by
    ext om
    simp only [Set.mem_ofPred_eq, hdHat_eq, rδ, SigmaD, gprDerivCov_def]
  rw [hevent_eq]
  exact hinner

/-- End-to-end GPR-coupled fixed-design local error bound specialized to square multivariate
polynomial systems `sys`. -/
theorem fixed_design_local_error_bound_mvPolynomial_gpr {nz m q np : ℕ} [NeZero q]
    (sys : Fin nz → MvPolynomial (Fin nz ⊕ Fin q) ℝ)
    (zStar : Fin nz → ℝ) (P : Matrix (Fin np) (Fin nz) ℝ)
    (f : Fin m → ℝ → ℝ) (queries : Fin q → Fin m × ℕ × ℝ)
    (hroot : mvPolynomialSquareEval sys (zStar, exactDerivVec f queries) = 0)
    (hJz : IsUnit (jacobianZ (mvPolynomialSquareEval sys) zStar (exactDerivVec f queries))) :
    ∃ (V : Set (Fin nz → ℝ)) (ρ C : ℝ),
      IsOpen V ∧ zStar ∈ V ∧ 0 < ρ ∧ 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
        {n : Fin m → ℕ} (mPrior : Fin m → ℝ → ℝ) (k : Fin m → ℝ → ℝ → ℝ)
        (ts : ∀ i, Fin (n i) → ℝ) (σGP σε : Fin m → ℝ)
        (_hm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i))
        (_hk : ∀ i r, ContDiff ℝ (⊤ : ℕ∞) (k i (ts i r)))
        {ε : Ω → EuclideanSpace ℝ (ObsIdx n)},
        HasLaw ε (multivariateGaussian 0 (indepObsCov σε)) μ →
        ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        let d := exactDerivVec f queries
        let b := gprReconstructionBias f mPrior k ts σGP queries
        let W := gprStackedWeightMatrix k ts σGP queries
        let SigmaD := gprDerivCov W (indepObsCov σε)
        let dHat : Ω → Fin q → ℝ := fun om ↦
          gprStackedDerivEst mPrior k ts σGP queries (noiseFreeObs f ts + (ε om).ofLp)
        let rδ : ℝ := fixedDesignRadius b SigmaD δ
        rδ < ρ →
        1 - δ ≤ μ.real {om |
          ‖dHat om - d‖ ≤ rδ ∧
          (∃! zHat, zHat ∈ V ∧ mvPolynomialSquareEval sys (zHat, dHat om) = 0) ∧
          ∀ zHat ∈ V, mvPolynomialSquareEval sys (zHat, dHat om) = 0 →
            ‖P *ᵥ (zHat - zStar)‖ ≤
              ‖sensitivityMatrix (mvPolynomialSquareEval sys) zStar d P‖ * rδ + C * rδ ^ 2} :=
  fixed_design_local_error_bound_gpr (mvPolynomialSquareEval sys) zStar P f queries
    (contDiff_mvPolynomialSquareEval sys) hroot hJz

/-- Exact joint multivariate Gaussian law $\mathcal{N}(S \boldsymbol{b}, S \Sigma_d S^\top)$ of
the first-order error $S(\widehat{\boldsymbol{d}}(Y^\star + \epsilon) - \boldsymbol{d})$
for the stacked GPR derivative estimator. -/
theorem hasLaw_sensitivity_algebraic_error_gpr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nz m q np : ℕ} {n : Fin m → ℕ}
    (F : (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ))
    (zStar : Fin nz → ℝ) (P : Matrix (Fin np) (Fin nz) ℝ)
    (f : Fin m → ℝ → ℝ) (mPrior : Fin m → ℝ → ℝ) (k : Fin m → ℝ → ℝ → ℝ)
    (ts : ∀ i, Fin (n i) → ℝ) (σGP σε : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ)
    {ε : Ω → EuclideanSpace ℝ (ObsIdx n)}
    (hm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i))
    (hk : ∀ i r, ContDiff ℝ (⊤ : ℕ∞) (k i (ts i r)))
    (hε : HasLaw ε (multivariateGaussian 0 (indepObsCov σε)) μ) :
    let d := exactDerivVec f queries
    let b := gprReconstructionBias f mPrior k ts σGP queries
    let W := gprStackedWeightMatrix k ts σGP queries
    let S := sensitivityMatrix F zStar d P
    let SigmaD := gprDerivCov W (indepObsCov σε)
    HasLaw
      (fun om ↦ WithLp.toLp 2 (S *ᵥ (gprStackedDerivEst mPrior k ts σGP queries
        (noiseFreeObs f ts + (ε om).ofLp) - d)))
      (multivariateGaussian (WithLp.toLp 2 (S *ᵥ b)) (S * SigmaD * Sᵀ)) μ := by
  intro d b W S SigmaD
  have hbase := hasLaw_sensitivity_algebraic_error F zStar d b P W (posSemidef_indepObsCov σε) hε
  have hfun :
      (fun om ↦ WithLp.toLp 2 (S *ᵥ (gprStackedDerivEst mPrior k ts σGP queries
        (noiseFreeObs f ts + (ε om).ofLp) - d))) =
      fun om ↦ WithLp.toLp 2 (S *ᵥ ((d + b + W *ᵥ (ε om).ofLp) - d)) := by
    funext om; congr 2
    rw [gprStackedDerivEst_error_decomp f ts σGP queries (ε om).ofLp hm hk]; abel
  rw [hfun]
  simpa only [SigmaD, gprDerivCov_def] using hbase

/-! ### Differential-algebraic toy ODE example -/

/-- Five-equation polynomial system for the Riccati toy ODE $x' = a x^2 + b, \; y = x$ in
unknowns $\boldsymbol{z} = (a, b, x_0, x'_0, x''_0)$ (`Sum.inl`) and output derivative data
$\boldsymbol{d} = (y_0, y'_0, y''_0)$ (`Sum.inr`). -/
noncomputable def toyDaeSystem : Fin 5 → MvPolynomial (Fin 5 ⊕ Fin 3) ℝ :=
  ![MvPolynomial.X (.inr 0) - MvPolynomial.X (.inl 2),
    MvPolynomial.X (.inr 1) - MvPolynomial.X (.inl 3),
    MvPolynomial.X (.inr 2) - MvPolynomial.X (.inl 4),
    MvPolynomial.X (.inl 3) -
      (MvPolynomial.X (.inl 0) * MvPolynomial.X (.inl 2) ^ 2 + MvPolynomial.X (.inl 1)),
    MvPolynomial.X (.inl 4) -
      2 * MvPolynomial.X (.inl 0) * MvPolynomial.X (.inl 2) * MvPolynomial.X (.inl 3)]

/-- Unfolding equation for `toyDaeSystem`. -/
theorem toyDaeSystem_def :
    toyDaeSystem =
      ![MvPolynomial.X (.inr 0) - MvPolynomial.X (.inl 2),
        MvPolynomial.X (.inr 1) - MvPolynomial.X (.inl 3),
        MvPolynomial.X (.inr 2) - MvPolynomial.X (.inl 4),
        MvPolynomial.X (.inl 3) -
          (MvPolynomial.X (.inl 0) * MvPolynomial.X (.inl 2) ^ 2 + MvPolynomial.X (.inl 1)),
        MvPolynomial.X (.inl 4) -
          2 * MvPolynomial.X (.inl 0) * MvPolynomial.X (.inl 2) * MvPolynomial.X (.inl 3)] := by
  rfl

/-- Exact output derivative data $(y_0, y'_0, y''_0) = (1, 1, 6/5)$ at $t = 0$. -/
noncomputable def toyDaeData : Fin 3 → ℝ := ![1, 1, 6 / 5]

/-- Unfolding equation for `toyDaeData`. -/
theorem toyDaeData_def : toyDaeData = ![1, 1, 6 / 5] := by rfl

/-- Coordinatewise evaluation of `toyDaeData`. -/
@[simp]
theorem toyDaeData_apply (i : Fin 3) : toyDaeData i = (![1, 1, 6 / 5] : Fin 3 → ℝ) i := by rfl

/-- Exact algebraic root $\boldsymbol{z}^\star = (3/5, 2/5, 1, 1, 6/5)$ corresponding to
$(a, b, x_0) = (0.60, 0.40, 1.00)$. -/
noncomputable def toyDaeRoot : Fin 5 → ℝ := ![3 / 5, 2 / 5, 1, 1, 6 / 5]

/-- Unfolding equation for `toyDaeRoot`. -/
theorem toyDaeRoot_def : toyDaeRoot = ![3 / 5, 2 / 5, 1, 1, 6 / 5] := by rfl

/-- Coordinatewise evaluation of `toyDaeRoot`. -/
@[simp]
theorem toyDaeRoot_apply (i : Fin 5) :
    toyDaeRoot i = (![3 / 5, 2 / 5, 1, 1, 6 / 5] : Fin 5 → ℝ) i := by rfl

/-- Projection matrix $P \in \mathbb{R}^{3 \times 5}$ extracting $(a, b, x_0)$ from
$(a, b, x_0, x'_0, x''_0)$. -/
def toyDaeProj : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

/-- Unfolding equation for `toyDaeProj`. -/
theorem toyDaeProj_def :
    toyDaeProj = Matrix.of fun (i : Fin 3) (j : Fin 5) ↦ if i.1 = j.1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `toyDaeProj`. -/
@[simp]
theorem toyDaeProj_apply (i : Fin 3) (j : Fin 5) :
    toyDaeProj i j = if i.1 = j.1 then 1 else 0 := by rfl

/-- Action of `toyDaeProj` on a state-parameter vector `z : Fin 5 → ℝ`. -/
@[simp]
theorem toyDaeProj_mulVec (z : Fin 5 → ℝ) :
    toyDaeProj *ᵥ z = ![z 0, z 1, z 2] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]

private theorem mvPolynomialSquareEval_toyDaeSystem_coords (z : Fin 5 → ℝ) (d : Fin 3 → ℝ) :
    (mvPolynomialSquareEval toyDaeSystem (z, d) 0 = d 0 - z 2) ∧
    (mvPolynomialSquareEval toyDaeSystem (z, d) 1 = d 1 - z 3) ∧
    (mvPolynomialSquareEval toyDaeSystem (z, d) 2 = d 2 - z 4) ∧
    (mvPolynomialSquareEval toyDaeSystem (z, d) 3 = z 3 - (z 0 * z 2 ^ 2 + z 1)) ∧
    (mvPolynomialSquareEval toyDaeSystem (z, d) 4 = z 4 - 2 * z 0 * z 2 * z 3) := by
  simp [mvPolynomialSquareEval_apply, toyDaeSystem_def, map_sub, map_add, map_mul, map_pow,
    map_ofNat]

/-- Closed-form global solution characterization for `toyDaeSystem`: whenever `d 0 ≠ 0` and
`d 1 ≠ 0`, `mvPolynomialSquareEval toyDaeSystem (z, d) = 0` has a unique root in `Fin 5 → ℝ`. -/
theorem mvPolynomialSquareEval_toyDaeSystem_iff (z : Fin 5 → ℝ) {d : Fin 3 → ℝ}
    (hd0 : d 0 ≠ 0) (hd1 : d 1 ≠ 0) :
    mvPolynomialSquareEval toyDaeSystem (z, d) = 0 ↔
      z = ![d 2 / (2 * d 0 * d 1), d 1 - d 0 * d 2 / (2 * d 1), d 0, d 1, d 2] := by
  have ⟨h0, h1, h2, h3, h4⟩ := mvPolynomialSquareEval_toyDaeSystem_coords z d
  rw [funext_iff]
  simp only [Pi.zero_apply]
  constructor
  · intro h
    have hz2 : z 2 = d 0 := by linarith [h0.symm.trans (h 0)]
    have hz3 : z 3 = d 1 := by linarith [h1.symm.trans (h 1)]
    have hz4 : z 4 = d 2 := by linarith [h2.symm.trans (h 2)]
    have hz0 : z 0 = d 2 / (2 * d 0 * d 1) := by
      have h4' : z 4 - 2 * z 0 * z 2 * z 3 = 0 := h4.symm.trans (h 4)
      rw [hz2, hz3, hz4] at h4'
      exact eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero two_ne_zero hd0) hd1) (by linarith)
    have hz1 : z 1 = d 1 - d 0 * d 2 / (2 * d 1) := by
      have h3' : z 3 - (z 0 * z 2 ^ 2 + z 1) = 0 := h3.symm.trans (h 3)
      rw [hz0, hz2, hz3] at h3'
      have : z 1 = d 1 - d 2 / (2 * d 0 * d 1) * d 0 ^ 2 := by linarith
      rw [this]; field_simp [hd0, hd1]
    ext i; fin_cases i <;> simp [hz0, hz1, hz2, hz3, hz4]
  · rintro rfl i
    have hc := mvPolynomialSquareEval_toyDaeSystem_coords
      ![d 2 / (2 * d 0 * d 1), d 1 - d 0 * d 2 / (2 * d 1), d 0, d 1, d 2] d
    fin_cases i
    · exact hc.1.trans (by simp)
    · exact hc.2.1.trans (by simp)
    · exact hc.2.2.1.trans (by simp)
    · exact hc.2.2.2.1.trans (by simp; field_simp [hd0, hd1]; ring)
    · exact hc.2.2.2.2.trans (by simp; field_simp [hd0, hd1]; ring)

/-- Exact root uniqueness at `toyDaeData`: `z = toyDaeRoot` is the unique root of
`toyDaeSystem` at `(y₀, y'₀, y''₀) = (1, 1, 6/5)`. -/
theorem mvPolynomialSquareEval_toyDaeSystem_exact_iff (z : Fin 5 → ℝ) :
    mvPolynomialSquareEval toyDaeSystem (z, toyDaeData) = 0 ↔ z = toyDaeRoot := by
  rw [mvPolynomialSquareEval_toyDaeSystem_iff z (by simp) (by simp)]
  have hvec :
      ![toyDaeData 2 / (2 * toyDaeData 0 * toyDaeData 1),
        toyDaeData 1 - toyDaeData 0 * toyDaeData 2 / (2 * toyDaeData 1),
        toyDaeData 0, toyDaeData 1, toyDaeData 2] = toyDaeRoot := by
    ext i; fin_cases i <;> simp <;> norm_num
  rw [hvec]

/-- Verification that `toyDaeRoot` solves `toyDaeSystem` at `toyDaeData`. -/
theorem mvPolynomialSquareEval_toyDaeSystem_root :
    mvPolynomialSquareEval toyDaeSystem (toyDaeRoot, toyDaeData) = 0 :=
  (mvPolynomialSquareEval_toyDaeSystem_exact_iff toyDaeRoot).mpr rfl

private theorem hasFDerivAt_toyDae_z :
    let p : Fin 5 → (Fin 5 → ℝ) →L[ℝ] ℝ :=
      ![-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2),
        -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 3),
        -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 4),
        ContinuousLinearMap.proj 3 -
          (ContinuousLinearMap.proj 0 + (6 / 5 : ℝ) • ContinuousLinearMap.proj 2 +
            ContinuousLinearMap.proj 1),
        ContinuousLinearMap.proj 4 -
          ((2 : ℝ) • ContinuousLinearMap.proj 0 + (6 / 5 : ℝ) • ContinuousLinearMap.proj 2 +
            (6 / 5 : ℝ) • ContinuousLinearMap.proj 3)]
    HasFDerivAt (fun z ↦ mvPolynomialSquareEval toyDaeSystem (z, toyDaeData))
      (ContinuousLinearMap.pi p) toyDaeRoot := by
  intro p
  rw [hasFDerivAt_pi]
  intro i
  have hproj : ∀ k : Fin 5, HasFDerivAt (fun z : Fin 5 → ℝ ↦ z k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k) toyDaeRoot :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k).hasFDerivAt
  have hfun_eq : ∀ z, mvPolynomialSquareEval toyDaeSystem (z, toyDaeData) i =
      (![fun z ↦ toyDaeData 0 - z 2, fun z ↦ toyDaeData 1 - z 3, fun z ↦ toyDaeData 2 - z 4,
        fun z ↦ z 3 - (z 0 * z 2 ^ 2 + z 1),
        fun z ↦ z 4 - 2 * z 0 * z 2 * z 3] : Fin 5 → (Fin 5 → ℝ) → ℝ) i z := fun z ↦ by
    have hc := mvPolynomialSquareEval_toyDaeSystem_coords z toyDaeData
    fin_cases i
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2.1
    · exact hc.2.2.2.2
  simp_rw [hfun_eq]
  fin_cases i
  · simpa [p] using (hasFDerivAt_const (toyDaeData 0) toyDaeRoot).fun_sub (hproj 2)
  · simpa [p] using (hasFDerivAt_const (toyDaeData 1) toyDaeRoot).fun_sub (hproj 3)
  · simpa [p] using (hasFDerivAt_const (toyDaeData 2) toyDaeRoot).fun_sub (hproj 4)
  · dsimp [p]
    have hmul := (hproj 0).fun_mul (HasFDerivAt.pow (hproj 2) 2)
    have hsub := (hproj 3).fun_sub (hmul.fun_add (hproj 1))
    convert hsub using 1
    ext v; simp [toyDaeRoot_apply]; norm_num; ring
  · dsimp [p]
    have hmul := ((HasFDerivAt.const_mul (hproj 0) 2).fun_mul (hproj 2)).fun_mul (hproj 3)
    have hsub := (hproj 4).fun_sub hmul
    convert hsub using 1
    ext v; simp [toyDaeRoot_apply]; norm_num; ring

/-- Exact partial Jacobian $J_z = \partial_{\boldsymbol z} F(\boldsymbol z^\star, \boldsymbol d)$
for `toyDaeSystem` at `(toyDaeRoot, toyDaeData)`. -/
theorem jacobianZ_toyDaeSystem :
    jacobianZ (mvPolynomialSquareEval toyDaeSystem) toyDaeRoot toyDaeData =
      ![![0, 0, -1, 0, 0],
        ![0, 0, 0, -1, 0],
        ![0, 0, 0, 0, -1],
        ![-1, -1, -(6 / 5), 1, 0],
        ![-2, 0, -(6 / 5), -(6 / 5), 1]] := by
  ext i j
  rw [jacobianZ_apply, hasFDerivAt_toyDae_z.fderiv]
  fin_cases i <;> fin_cases j <;> simp

/-- The determinant of `jacobianZ` for `toyDaeSystem` at `(toyDaeRoot, toyDaeData)` is `2`. -/
theorem det_jacobianZ_toyDaeSystem :
    (jacobianZ (mvPolynomialSquareEval toyDaeSystem) toyDaeRoot toyDaeData).det = 2 := by
  rw [jacobianZ_toyDaeSystem]
  let A : Matrix (Fin 5) (Fin 5) ℝ :=
    ![![0, 0, -1, 0, 0], ![0, 0, 0, -1, 0], ![0, 0, 0, 0, -1],
      ![-1, -1, -(6 / 5), 1, 0], ![-2, 0, -(6 / 5), -(6 / 5), 1]]
  change A.det = 2
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp [A, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove]
  dsimp [Matrix.submatrix, Fin.succ, Fin.succAbove]
  norm_num

/-- `jacobianZ` for `toyDaeSystem` at `(toyDaeRoot, toyDaeData)` is nonsingular (`IsUnit`). -/
theorem isUnit_jacobianZ_toyDaeSystem :
    IsUnit (jacobianZ (mvPolynomialSquareEval toyDaeSystem) toyDaeRoot toyDaeData) := by
  rw [isUnit_jacobianZ_iff_det_ne_zero, det_jacobianZ_toyDaeSystem]; norm_num

private theorem hasFDerivAt_toyDae_d :
    let q : Fin 5 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 2, 0, 0]
    HasFDerivAt (fun d' ↦ mvPolynomialSquareEval toyDaeSystem (toyDaeRoot, d'))
      (ContinuousLinearMap.pi q) toyDaeData := by
  intro q
  rw [hasFDerivAt_pi]
  intro i
  have hproj : ∀ k : Fin 3, HasFDerivAt (fun d' : Fin 3 → ℝ ↦ d' k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) toyDaeData :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt
  have hfun_eq : ∀ d', mvPolynomialSquareEval toyDaeSystem (toyDaeRoot, d') i =
      (![fun d' ↦ d' 0 - toyDaeRoot 2, fun d' ↦ d' 1 - toyDaeRoot 3,
        fun d' ↦ d' 2 - toyDaeRoot 4,
        fun _ ↦ toyDaeRoot 3 - (toyDaeRoot 0 * toyDaeRoot 2 ^ 2 + toyDaeRoot 1),
        fun _ ↦ toyDaeRoot 4 - 2 * toyDaeRoot 0 * toyDaeRoot 2 * toyDaeRoot 3] :
          Fin 5 → (Fin 3 → ℝ) → ℝ) i d' := fun d' ↦ by
    have hc := mvPolynomialSquareEval_toyDaeSystem_coords toyDaeRoot d'
    fin_cases i
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2.1
    · exact hc.2.2.2.2
  simp_rw [hfun_eq]
  fin_cases i
  · simpa [q] using (hproj 0).fun_sub (hasFDerivAt_const (toyDaeRoot 2) toyDaeData)
  · simpa [q] using (hproj 1).fun_sub (hasFDerivAt_const (toyDaeRoot 3) toyDaeData)
  · simpa [q] using (hproj 2).fun_sub (hasFDerivAt_const (toyDaeRoot 4) toyDaeData)
  · simpa [q] using hasFDerivAt_const _ toyDaeData
  · simpa [q] using hasFDerivAt_const _ toyDaeData

/-- Exact partial Jacobian $J_d = \partial_{\boldsymbol d} F(\boldsymbol z^\star, \boldsymbol d)$
for `toyDaeSystem` at `(toyDaeRoot, toyDaeData)`. -/
theorem jacobianD_toyDaeSystem :
    jacobianD (mvPolynomialSquareEval toyDaeSystem) toyDaeRoot toyDaeData =
      ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0], ![0, 0, 0]] := by
  ext i j
  rw [jacobianD_apply, hasFDerivAt_toyDae_d.fderiv]
  fin_cases i <;> fin_cases j <;> simp

/-- Exact first-order sensitivity matrix $S = -P J_z^{-1} J_d$ for `toyDaeSystem` at
`(toyDaeRoot, toyDaeData)`. -/
theorem sensitivityMatrix_toyDaeSystem :
    sensitivityMatrix (mvPolynomialSquareEval toyDaeSystem) toyDaeRoot toyDaeData toyDaeProj =
      ![![-(3 / 5), -(3 / 5), 1 / 2],
        ![-(3 / 5), 8 / 5, -(1 / 2)],
        ![1, 0, 0]] := by
  let JzInv : Matrix (Fin 5) (Fin 5) ℝ :=
    ![![3 / 5, 3 / 5, -(1 / 2), 0, -(1 / 2)],
      ![3 / 5, -(8 / 5), 1 / 2, -1, 1 / 2],
      ![-1, 0, 0, 0, 0], ![0, -1, 0, 0, 0], ![0, 0, -1, 0, 0]]
  have hmul :
      jacobianZ (mvPolynomialSquareEval toyDaeSystem) toyDaeRoot toyDaeData * JzInv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_five, jacobianZ_toyDaeSystem]
    fin_cases i <;> fin_cases j <;> (dsimp [JzInv]; norm_num)
  rw [sensitivityMatrix_def, Matrix.inv_eq_right_inv hmul]
  ext i j
  rw [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_five]
  simp only [Matrix.mul_apply, Fin.sum_univ_five, jacobianD_toyDaeSystem, toyDaeProj_apply]
  fin_cases i <;> fin_cases j <;> (dsimp [JzInv]; norm_num)

/-- Row-sum $\ell^\infty$ operator norm $\|S\|_\infty = 27 / 10$ of the sensitivity matrix for
`toyDaeSystem`. -/
theorem linfty_opNorm_sensitivityMatrix_toyDaeSystem :
    ‖sensitivityMatrix (mvPolynomialSquareEval toyDaeSystem)
      toyDaeRoot toyDaeData toyDaeProj‖ = 27 / 10 := by
  rw [Matrix.linfty_opNorm_def, sensitivityMatrix_toyDaeSystem]
  have hsup : ((Finset.univ : Finset (Fin 3)).sup fun i ↦
      ∑ j : Fin 3, ‖(![![-(3 / 5), -(3 / 5), 1 / 2], ![-(3 / 5), 8 / 5, -(1 / 2)],
        ![(1 : ℝ), 0, 0]] : Matrix (Fin 3) (Fin 3) ℝ) i j‖₊) = (27 / 10 : ℝ≥0) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe]; push_cast; rw [Fin.sum_univ_three]
      fin_cases i <;> (dsimp; norm_num)
    · refine le_trans ?_ (Finset.le_sup (f := fun i : Fin 3 ↦
          ∑ j : Fin 3, ‖(![![-(3 / 5), -(3 / 5), 1 / 2], ![-(3 / 5), 8 / 5, -(1 / 2)],
            ![(1 : ℝ), 0, 0]] : Matrix (Fin 3) (Fin 3) ℝ) i j‖₊) (Finset.mem_univ 1))
      rw [← NNReal.coe_le_coe]; push_cast; rw [Fin.sum_univ_three]; dsimp; norm_num
  rw [hsup]; norm_num

/-- Analytic solution $x(t) = \sqrt{\frac{2}{3}} \tan\!\left(\sqrt{\frac{6}{25}}\, t +
\arctan\sqrt{\frac{3}{2}}\right)$ to $x' = \frac{3}{5} x^2 + \frac{2}{5}, \; x(0) = 1$. -/
noncomputable def toyOdeSol (t : ℝ) : ℝ :=
  Real.sqrt (2 / 3) * Real.tan (Real.sqrt (6 / 25) * t + Real.arctan (Real.sqrt (3 / 2)))

/-- Unfolding equation for `toyOdeSol`. -/
theorem toyOdeSol_def (t : ℝ) :
    toyOdeSol t = Real.sqrt (2 / 3) *
      Real.tan (Real.sqrt (6 / 25) * t + Real.arctan (Real.sqrt (3 / 2))) := by rfl

/-- For `t ∈ [-1, 1]`, the tangent argument in `toyOdeSol` lies strictly inside `(-π/2, π/2)`. -/
theorem toyOdeSol_arg_mem_Ioo {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sqrt (6 / 25) * t + Real.arctan (Real.sqrt (3 / 2)) ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have harctan_pos : 0 < Real.arctan (Real.sqrt (3 / 2)) :=
    Real.arctan_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have harctan_lt : Real.arctan (Real.sqrt (3 / 2)) < Real.pi / 3 := by
    have htan3 : Real.arctan (Real.sqrt 3) = Real.pi / 3 := by
      rw [← Real.tan_pi_div_three]; exact Real.arctan_tan (by linarith) (by linarith)
    rw [← htan3]
    exact Real.arctan_lt_arctan_iff.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hslope_pos : 0 < Real.sqrt (6 / 25) := Real.sqrt_pos.mpr (by norm_num)
  have hslope_lt : Real.sqrt (6 / 25) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> nlinarith [ht.1, ht.2]

/-- On `[-1, 1]`, `toyOdeSol` satisfies the Riccati ODE
$x'(t) = \frac{3}{5} x(t)^2 + \frac{2}{5}$. -/
theorem hasDerivAt_toyOdeSol {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt toyOdeSol (3 / 5 * toyOdeSol t ^ 2 + 2 / 5) t := by
  have hmem := toyOdeSol_arg_mem_Ioo ht
  have hcos_ne : Real.cos (Real.sqrt (6 / 25) * t + Real.arctan (Real.sqrt (3 / 2))) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo hmem).ne'
  have harg : HasDerivAt (fun x : ℝ ↦ Real.sqrt (6 / 25) * x + Real.arctan (Real.sqrt (3 / 2)))
      (Real.sqrt (6 / 25)) t := by
    simpa using (HasDerivAt.const_mul (Real.sqrt (6 / 25)) (hasDerivAt_id' t)).fun_add
      (hasDerivAt_const t (Real.arctan (Real.sqrt (3 / 2))))
  have htan := HasDerivAt.comp t (Real.hasDerivAt_tan_of_mem_Ioo hmem) harg
  have hsol : HasDerivAt toyOdeSol
      (Real.sqrt (2 / 3) * ((1 / Real.cos (Real.sqrt (6 / 25) * t +
        Real.arctan (Real.sqrt (3 / 2))) ^ 2) * Real.sqrt (6 / 25))) t :=
    HasDerivAt.const_mul (Real.sqrt (2 / 3)) htan
  have hsec : 1 / Real.cos (Real.sqrt (6 / 25) * t + Real.arctan (Real.sqrt (3 / 2))) ^ 2 =
      1 + Real.tan (Real.sqrt (6 / 25) * t + Real.arctan (Real.sqrt (3 / 2))) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    have hcs := Real.cos_sq_add_sin_sq (Real.sqrt (6 / 25) * t + Real.arctan (Real.sqrt (3 / 2)))
    field_simp [hcos_ne]; linarith
  have hprod : Real.sqrt (2 / 3) * Real.sqrt (6 / 25) = 2 / 5 := by
    rw [← Real.sqrt_mul (by norm_num), show (2 / 3 : ℝ) * (6 / 25) = (2 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsq23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  refine hsol.congr_deriv ?_
  rw [hsec, toyOdeSol_def]
  calc
    Real.sqrt (2 / 3) *
        ((1 + Real.tan (Real.sqrt (6 / 25) * t + Real.arctan (Real.sqrt (3 / 2))) ^ 2) *
          Real.sqrt (6 / 25))
        = (Real.sqrt (2 / 3) * Real.sqrt (6 / 25)) *
            (1 + Real.tan (Real.sqrt (6 / 25) * t + Real.arctan (Real.sqrt (3 / 2))) ^ 2) := by
          ring
    _ = 2 / 5 *
          (1 + Real.tan (Real.sqrt (6 / 25) * t + Real.arctan (Real.sqrt (3 / 2))) ^ 2) := by
          rw [hprod]
    _ = 3 / 5 * (Real.sqrt (2 / 3) *
          Real.tan (Real.sqrt (6 / 25) * t + Real.arctan (Real.sqrt (3 / 2)))) ^ 2 + 2 / 5 := by
          rw [mul_pow, hsq23]; ring

/-- On the open interval `(-1/2, 1/2)`, `toyOdeSol` satisfies `HasDerivAt` for the Riccati ODE. -/
theorem hasDerivAt_toyOdeSol_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    HasDerivAt toyOdeSol (3 / 5 * toyOdeSol t ^ 2 + 2 / 5) t :=
  hasDerivAt_toyOdeSol ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- `toyOdeSol` forms a state-space trajectory of $x' = a x^2 + b, \; y = x$ on `(-1/2, 1/2)`
with $(a, b) = (3/5, 2/5)$. -/
theorem isStateSpaceTrajectory_toyOdeSol :
    IsStateSpaceTrajectory (fun x (_ : Unit) (p : ℝ × ℝ) ↦ p.1 * x ^ 2 + p.2)
      (fun x _ _ ↦ x) (fun _ ↦ ()) (3 / 5, 2 / 5)
      (Set.Ioo (-(1 / 2) : ℝ) (1 / 2)) toyOdeSol toyOdeSol :=
  ⟨fun _ ht ↦ (hasDerivAt_toyOdeSol_Ioo ht).hasDerivWithinAt, fun _ _ ↦ rfl⟩

/-- Exact initial value `toyOdeSol 0 = 1`. -/
@[simp]
theorem toyOdeSol_zero : toyOdeSol 0 = 1 := by
  rw [toyOdeSol_def, mul_zero, zero_add, Real.tan_arctan, ← Real.sqrt_mul (by norm_num)]
  norm_num

/-- Exact first derivative `deriv toyOdeSol 0 = 1`. -/
@[simp]
theorem deriv_toyOdeSol_zero : deriv toyOdeSol 0 = 1 := by
  rw [(hasDerivAt_toyOdeSol (by norm_num)).deriv, toyOdeSol_zero]; norm_num

/-- Exact second derivative `deriv^[2] toyOdeSol 0 = 6 / 5`. -/
@[simp]
theorem iteratedDeriv_two_toyOdeSol_zero : deriv^[2] toyOdeSol 0 = 6 / 5 := by
  have hev : deriv toyOdeSol =ᶠ[𝓝 (0 : ℝ)] fun t ↦ 3 / 5 * toyOdeSol t ^ 2 + 2 / 5 := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-(1 / 2)) (1 / 2) by norm_num)]
      with t ht using (hasDerivAt_toyOdeSol_Ioo ht).deriv
  have h0 : HasDerivAt toyOdeSol 1 0 :=
    (hasDerivAt_toyOdeSol (by norm_num)).congr_deriv (by rw [toyOdeSol_zero]; norm_num)
  have hsq : HasDerivAt (fun t : ℝ ↦ toyOdeSol t ^ 2) 2 0 := by
    convert h0.fun_mul h0 using 1
    · ext t; ring
    · norm_num
  have hg := ((HasDerivAt.const_mul (3 / 5) hsq).fun_add (hasDerivAt_const 0 (2 / 5))).congr_deriv
    (show 3 / 5 * (2 : ℝ) + 0 = 6 / 5 by norm_num)
  change deriv (deriv toyOdeSol) 0 = 6 / 5
  rw [hev.deriv_eq, hg.deriv]

/-- Explicit four-point sampling grid $t_s = (0, 1/3, 2/3, 1)$ for the Riccati toy ODE. -/
noncomputable def toyDaeGrid : Fin 4 → ℝ := ![0, 1 / 3, 2 / 3, 1]

/-- Unfolding equation for `toyDaeGrid`. -/
theorem toyDaeGrid_def : toyDaeGrid = ![0, 1 / 3, 2 / 3, 1] := by rfl

/-- Coordinatewise evaluation of `toyDaeGrid`. -/
@[simp]
theorem toyDaeGrid_apply (r : Fin 4) : toyDaeGrid r = (![0, 1 / 3, 2 / 3, 1] : Fin 4 → ℝ) r := by
  rfl

/-- Query list `[(0, 0, 0), (0, 1, 0), (0, 2, 0)]` requesting $y(0), y'(0), y''(0)$. -/
def toyDaeQueries : Fin 3 → Fin 1 × ℕ × ℝ := ![(0, 0, 0), (0, 1, 0), (0, 2, 0)]

/-- Unfolding equation for `toyDaeQueries`. -/
theorem toyDaeQueries_def : toyDaeQueries = ![(0, 0, 0), (0, 1, 0), (0, 2, 0)] := by rfl

/-- Exact derivative vector of `toyOdeSol` at `toyDaeQueries` equals `toyDaeData`. -/
@[simp]
theorem exactDerivVec_toyOdeSol_eq :
    exactDerivVec (fun _ : Fin 1 ↦ toyOdeSol) toyDaeQueries = toyDaeData := by
  ext idx
  fin_cases idx <;> simp [exactDerivVec_apply, toyDaeQueries_def]

/-! #### Explicit-radius (`ρ = 1 / 4`, `C = 6`) local root recovery on `toyDaeSystem` -/

private theorem abs_sub_le_norm {k : ℕ} (u v : Fin k → ℝ) (i : Fin k) :
    |u i - v i| ≤ ‖u - v‖ := by
  simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (u - v) i

private theorem abs_sum8_le (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℝ) :
    |a₁ + a₂ + a₃ + a₄ + a₅ - a₆ - a₇ - a₈| ≤
      |a₁| + |a₂| + |a₃| + |a₄| + |a₅| + |a₆| + |a₇| + |a₈| :=
  calc
    |a₁ + a₂ + a₃ + a₄ + a₅ - a₆ - a₇ - a₈|
        ≤ |a₁ + a₂ + a₃ + a₄ + a₅ - a₆ - a₇| + |a₈| := abs_sub _ _
    _ ≤ |a₁ + a₂ + a₃ + a₄ + a₅ - a₆| + |a₇| + |a₈| := by
          linarith [abs_sub (a₁ + a₂ + a₃ + a₄ + a₅ - a₆) a₇]
    _ ≤ |a₁ + a₂ + a₃ + a₄ + a₅| + |a₆| + |a₇| + |a₈| := by
          linarith [abs_sub (a₁ + a₂ + a₃ + a₄ + a₅) a₆]
    _ ≤ |a₁| + |a₂| + |a₃| + |a₄| + |a₅| + |a₆| + |a₇| + |a₈| := by
          linarith [abs_add_le (a₁ + a₂ + a₃ + a₄) a₅, abs_add_le (a₁ + a₂ + a₃) a₄,
            abs_add_le (a₁ + a₂) a₃, abs_add_le a₁ a₂]

private theorem abs_sum4_le (a₁ a₂ a₃ a₄ : ℝ) :
    |a₁ - a₂ + a₃ - a₄| ≤ |a₁| + |a₂| + |a₃| + |a₄| :=
  calc
    |a₁ - a₂ + a₃ - a₄| ≤ |a₁ - a₂ + a₃| + |a₄| := abs_sub _ _
    _ ≤ |a₁ - a₂| + |a₃| + |a₄| := by linarith [abs_add_le (a₁ - a₂) a₃]
    _ ≤ |a₁| + |a₂| + |a₃| + |a₄| := by linarith [abs_sub a₁ a₂]

/-- Deterministic explicit-radius (`ρ = 1 / 4`, `C = 6`) local root recovery and quadratic Taylor
remainder bound for `toyDaeSystem` around `toyDaeData`. -/
theorem toyDaeSystem_explicit_local_root_bound {d' : Fin 3 → ℝ}
    (hd' : d' ∈ Metric.closedBall toyDaeData (1 / 4)) :
    (∃! zHat, mvPolynomialSquareEval toyDaeSystem (zHat, d') = 0) ∧
    (∀ zHat, mvPolynomialSquareEval toyDaeSystem (zHat, d') = 0 →
      ‖toyDaeProj *ᵥ (zHat - toyDaeRoot) -
        sensitivityMatrix (mvPolynomialSquareEval toyDaeSystem)
          toyDaeRoot toyDaeData toyDaeProj *ᵥ (d' - toyDaeData)‖ ≤ 6 * ‖d' - toyDaeData‖ ^ 2) ∧
    (∀ zHat, mvPolynomialSquareEval toyDaeSystem (zHat, d') = 0 →
      ‖toyDaeProj *ᵥ (zHat - toyDaeRoot)‖ ≤
        ‖sensitivityMatrix (mvPolynomialSquareEval toyDaeSystem)
          toyDaeRoot toyDaeData toyDaeProj‖ * ‖d' - toyDaeData‖ +
        6 * ‖d' - toyDaeData‖ ^ 2) := by
  set r : ℝ := ‖d' - toyDaeData‖
  have hr_le : r ≤ 1 / 4 := by simpa [r, Metric.mem_closedBall, dist_eq_norm] using hd'
  have hr_nn : 0 ≤ r := norm_nonneg _
  set e₀ : ℝ := d' 0 - 1
  set e₁ : ℝ := d' 1 - 1
  set e₂ : ℝ := d' 2 - 6 / 5
  have he₀ : |e₀| ≤ r := by simpa [e₀] using abs_sub_le_norm d' toyDaeData 0
  have he₁ : |e₁| ≤ r := by simpa [e₁] using abs_sub_le_norm d' toyDaeData 1
  have he₂ : |e₂| ≤ r := by simpa [e₂] using abs_sub_le_norm d' toyDaeData 2
  have hd0_ge : (3 / 4 : ℝ) ≤ d' 0 := by linarith [(abs_le.mp he₀).1]
  have hd1_ge : (3 / 4 : ℝ) ≤ d' 1 := by linarith [(abs_le.mp he₁).1]
  have hd0_ne : d' 0 ≠ 0 := by linarith
  have hd1_ne : d' 1 ≠ 0 := by linarith
  let zSol : Fin 5 → ℝ :=
    ![d' 2 / (2 * d' 0 * d' 1), d' 1 - d' 0 * d' 2 / (2 * d' 1), d' 0, d' 1, d' 2]
  have huniq : ∃! zHat, mvPolynomialSquareEval toyDaeSystem (zHat, d') = 0 :=
    ⟨zSol, (mvPolynomialSquareEval_toyDaeSystem_iff zSol hd0_ne hd1_ne).mpr rfl,
      fun z hz ↦ (mvPolynomialSquareEval_toyDaeSystem_iff z hd0_ne hd1_ne).mp hz⟩
  let Smat : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![-(3 / 5), -(3 / 5), 1 / 2], ![-(3 / 5), 8 / 5, -(1 / 2)], ![1, 0, 0]]
  have he01 : |e₀ * e₁| ≤ r ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul he₀ he₁ (abs_nonneg _) hr_nn
  have he02 : |e₀ * e₂| ≤ r ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul he₀ he₂ (abs_nonneg _) hr_nn
  have he12 : |e₁ * e₂| ≤ r ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul he₁ he₂ (abs_nonneg _) hr_nn
  have he0sq : |e₀ ^ 2| ≤ r ^ 2 := by
    rw [abs_pow, sq, sq]; exact mul_le_mul he₀ he₀ (abs_nonneg _) hr_nn
  have he1sq : |e₁ ^ 2| ≤ r ^ 2 := by
    rw [abs_pow, sq, sq]; exact mul_le_mul he₁ he₁ (abs_nonneg _) hr_nn
  have hd0_eq : d' 0 = 1 + e₀ := by dsimp [e₀]; ring
  have hd1_eq : d' 1 = 1 + e₁ := by dsimp [e₁]; ring
  have hd2_eq : d' 2 = 6 / 5 + e₂ := by dsimp [e₂]; ring
  have hrem_sol :
      ‖toyDaeProj *ᵥ (zSol - toyDaeRoot) -
        sensitivityMatrix (mvPolynomialSquareEval toyDaeSystem)
          toyDaeRoot toyDaeData toyDaeProj *ᵥ (d' - toyDaeData)‖ ≤ 6 * r ^ 2 := by
    rw [norm_pi_eq_sup'_abs]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [Matrix.mulVec_sub, toyDaeProj_mulVec, toyDaeProj_mulVec, sensitivityMatrix_toyDaeSystem]
    change |((![zSol 0, zSol 1, zSol 2] - ![toyDaeRoot 0, toyDaeRoot 1, toyDaeRoot 2]) -
      Smat *ᵥ (d' - toyDaeData)) i| ≤ 6 * r ^ 2
    fin_cases i
    · dsimp
      have hdiff : zSol 0 - toyDaeRoot 0 - (Smat *ᵥ (d' - toyDaeData)) 0 =
          (6 * e₀ ^ 2 + 6 * e₀ * e₁ + 6 * e₁ ^ 2 + 6 * e₀ ^ 2 * e₁ + 6 * e₀ * e₁ ^ 2 -
            5 * e₀ * e₂ - 5 * e₁ * e₂ - 5 * e₀ * e₁ * e₂) / (10 * d' 0 * d' 1) := by
        simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Matrix.cons_val_one, Matrix.cons_val, toyDaeData_apply,
          toyDaeRoot_apply, zSol, Smat]
        rw [hd0_eq, hd1_eq, hd2_eq]
        field_simp [show (1 + e₀) ≠ 0 by linarith, show (1 + e₁) ≠ 0 by linarith]; ring
      rw [hdiff, abs_div]
      have hden_ge : (45 / 8 : ℝ) ≤ |10 * d' 0 * d' 1| := by
        rw [abs_of_pos (by positivity)]; nlinarith
      have he001 : |e₀ ^ 2 * e₁| ≤ (1 / 4 : ℝ) * r ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul he0sq (he₁.trans hr_le) (abs_nonneg _) (by positivity)).trans_eq
          (by ring)
      have he011 : |e₀ * e₁ ^ 2| ≤ (1 / 4 : ℝ) * r ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul (he₀.trans hr_le) he1sq (abs_nonneg _) (by norm_num)).trans_eq
          (by ring)
      have he012 : |e₀ * e₁ * e₂| ≤ (1 / 4 : ℝ) * r ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul he01 (he₂.trans hr_le) (abs_nonneg _) (by positivity)).trans_eq
          (by ring)
      have hnum_le :
          |6 * e₀ ^ 2 + 6 * e₀ * e₁ + 6 * e₁ ^ 2 + 6 * e₀ ^ 2 * e₁ + 6 * e₀ * e₁ ^ 2 -
            5 * e₀ * e₂ - 5 * e₁ * e₂ - 5 * e₀ * e₁ * e₂| ≤ (129 / 4 : ℝ) * r ^ 2 := by
        have htri := abs_sum8_le (6 * e₀ ^ 2) (6 * (e₀ * e₁)) (6 * e₁ ^ 2) (6 * (e₀ ^ 2 * e₁))
          (6 * (e₀ * e₁ ^ 2)) (5 * (e₀ * e₂)) (5 * (e₁ * e₂)) (5 * (e₀ * e₁ * e₂))
        have htri' :
            |6 * e₀ ^ 2 + 6 * e₀ * e₁ + 6 * e₁ ^ 2 + 6 * e₀ ^ 2 * e₁ + 6 * e₀ * e₁ ^ 2 -
              5 * e₀ * e₂ - 5 * e₁ * e₂ - 5 * e₀ * e₁ * e₂| ≤
              6 * |e₀ ^ 2| + 6 * |e₀ * e₁| + 6 * |e₁ ^ 2| + 6 * |e₀ ^ 2 * e₁| +
                6 * |e₀ * e₁ ^ 2| + 5 * |e₀ * e₂| + 5 * |e₁ * e₂| + 5 * |e₀ * e₁ * e₂| := by
          simpa only [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
            abs_of_pos (by norm_num : (0 : ℝ) < 5)] using htri
        linarith
      exact (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans
        (by nlinarith [sq_nonneg r])
    · dsimp
      have hdiff : zSol 1 - toyDaeRoot 1 - (Smat *ᵥ (d' - toyDaeData)) 1 =
          (6 * e₀ * e₁ - 6 * e₁ ^ 2 + 5 * e₁ * e₂ - 5 * e₀ * e₂) / (10 * d' 1) := by
        simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three, Matrix.cons_val, toyDaeData_apply, toyDaeRoot_apply,
          zSol, Smat]
        rw [hd0_eq, hd1_eq, hd2_eq]; field_simp [show (1 + e₁) ≠ 0 by linarith]; ring
      rw [hdiff, abs_div]
      have hden_ge : (15 / 2 : ℝ) ≤ |10 * d' 1| := by rw [abs_of_pos (by positivity)]; linarith
      have hnum_le : |6 * e₀ * e₁ - 6 * e₁ ^ 2 + 5 * e₁ * e₂ - 5 * e₀ * e₂| ≤ 22 * r ^ 2 := by
        have htri := abs_sum4_le (6 * (e₀ * e₁)) (6 * e₁ ^ 2) (5 * (e₁ * e₂)) (5 * (e₀ * e₂))
        have htri' : |6 * e₀ * e₁ - 6 * e₁ ^ 2 + 5 * e₁ * e₂ - 5 * e₀ * e₂| ≤
            6 * |e₀ * e₁| + 6 * |e₁ ^ 2| + 5 * |e₁ * e₂| + 5 * |e₀ * e₂| := by
          simpa only [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
            abs_of_pos (by norm_num : (0 : ℝ) < 5)] using htri
        linarith
      exact (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans
        (by nlinarith [sq_nonneg r])
    · dsimp
      have hdiff : zSol 2 - toyDaeRoot 2 - (Smat *ᵥ (d' - toyDaeData)) 2 = 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, zSol, Smat]
      rw [hdiff, abs_zero]; positivity
  refine ⟨huniq, fun zHat hzHat ↦ ?_, fun zHat hzHat ↦ ?_⟩
  · have hz_eq : zHat = zSol :=
      (mvPolynomialSquareEval_toyDaeSystem_iff zHat hd0_ne hd1_ne).mp hzHat
    rw [hz_eq]; exact hrem_sol
  · have hz_eq : zHat = zSol :=
      (mvPolynomialSquareEval_toyDaeSystem_iff zHat hd0_ne hd1_ne).mp hzHat
    rw [hz_eq]
    set S := sensitivityMatrix (mvPolynomialSquareEval toyDaeSystem) toyDaeRoot toyDaeData
      toyDaeProj
    calc
      ‖toyDaeProj *ᵥ (zSol - toyDaeRoot)‖
          = ‖S *ᵥ (d' - toyDaeData) +
              (toyDaeProj *ᵥ (zSol - toyDaeRoot) - S *ᵥ (d' - toyDaeData))‖ := by congr 1; abel
      _ ≤ ‖S *ᵥ (d' - toyDaeData)‖ +
            ‖toyDaeProj *ᵥ (zSol - toyDaeRoot) - S *ᵥ (d' - toyDaeData)‖ := norm_add_le _ _
      _ ≤ ‖S‖ * r + 6 * r ^ 2 :=
            add_le_add (Matrix.linfty_opNorm_mulVec S (d' - toyDaeData)) hrem_sol

/-- Probabilistic explicit-radius (`ρ = 1 / 4`, `C = 6`, no existential `ρ`) GPR local error bound
for `toyDaeSystem`. -/
theorem toyDaeSystem_explicit_local_error_bound_gpr {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω)
    {n : Fin 1 → ℕ} (mPrior : Fin 1 → ℝ → ℝ) (k : Fin 1 → ℝ → ℝ → ℝ)
    (ts : ∀ i, Fin (n i) → ℝ) (σGP σε : Fin 1 → ℝ)
    (hm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i))
    (hk : ∀ i r, ContDiff ℝ (⊤ : ℕ∞) (k i (ts i r)))
    {ε : Ω → EuclideanSpace ℝ (ObsIdx n)}
    (hε : HasLaw ε (multivariateGaussian 0 (indepObsCov σε)) μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrδ : fixedDesignRadius
      (gprReconstructionBias (fun _ ↦ toyOdeSol) mPrior k ts σGP toyDaeQueries)
      (gprDerivCov (gprStackedWeightMatrix k ts σGP toyDaeQueries) (indepObsCov σε)) δ ≤
      1 / 4) :
    let f : Fin 1 → ℝ → ℝ := fun _ ↦ toyOdeSol
    let b := gprReconstructionBias f mPrior k ts σGP toyDaeQueries
    let W := gprStackedWeightMatrix k ts σGP toyDaeQueries
    let SigmaD := gprDerivCov W (indepObsCov σε)
    let dHat : Ω → Fin 3 → ℝ := fun om ↦
      gprStackedDerivEst mPrior k ts σGP toyDaeQueries (noiseFreeObs f ts + (ε om).ofLp)
    let rδ : ℝ := fixedDesignRadius b SigmaD δ
    1 - δ ≤ μ.real {om |
      ‖dHat om - toyDaeData‖ ≤ rδ ∧
      (∃! zHat, mvPolynomialSquareEval toyDaeSystem (zHat, dHat om) = 0) ∧
      ∀ zHat, mvPolynomialSquareEval toyDaeSystem (zHat, dHat om) = 0 →
        ‖toyDaeProj *ᵥ (zHat - toyDaeRoot)‖ ≤
          ‖sensitivityMatrix (mvPolynomialSquareEval toyDaeSystem)
            toyDaeRoot toyDaeData toyDaeProj‖ * rδ + 6 * rδ ^ 2} := by
  let _ : IsProbabilityMeasure μ := hε.isProbabilityMeasure
  intro f b W SigmaD dHat rδ
  have hprob := deriv_error_linfty_prob_ge toyDaeData b W (posSemidef_indepObsCov σε) hε hδ0 hδ1
  have hdHat_eq : ∀ om : Ω, dHat om = toyDaeData + b + W *ᵥ (ε om).ofLp := fun om ↦ by
    have hdecomp := gprStackedDerivEst_error_decomp f ts σGP toyDaeQueries (ε om).ofLp hm hk
    rw [exactDerivVec_toyOdeSol_eq] at hdecomp
    dsimp only [dHat, b, W]
    rw [sub_eq_iff_eq_add.mp hdecomp]; abel
  refine hprob.trans (measureReal_mono fun om hom ↦ ?_)
  have hom' : ‖dHat om - toyDaeData‖ ≤ rδ := by
    have hmem : ‖(toyDaeData + b + W *ᵥ (ε om).ofLp) - toyDaeData‖ ≤
        fixedDesignRadius b (W * indepObsCov σε * Wᵀ) δ := Set.mem_ofPred_eq.mp hom
    simpa only [hdHat_eq om, rδ, SigmaD, gprDerivCov_def] using hmem
  have hball : dHat om ∈ Metric.closedBall toyDaeData (1 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hom'.trans hrδ
  obtain ⟨huniq, _, hbound⟩ := toyDaeSystem_explicit_local_root_bound hball
  refine ⟨hom', huniq, fun zHat hzHat ↦ ?_⟩
  have hS_nn : 0 ≤ ‖sensitivityMatrix (mvPolynomialSquareEval toyDaeSystem)
        toyDaeRoot toyDaeData toyDaeProj‖ := norm_nonneg _
  have hnorm_nn : 0 ≤ ‖dHat om - toyDaeData‖ := norm_nonneg _
  exact (hbound zHat hzHat).trans (by gcongr)

/-! #### Global $C^\infty$ polynomial prior mean and SE/RQ GPR non-vacuity witnesses -/

/-- Explicit degree-5 polynomial prior mean matching `toyOdeSol` on the 4-point grid `toyDaeGrid`
and matching $x^{(j)}(0)$ for $j = 0, 1, 2$. -/
noncomputable def toyPriorMean (t : ℝ) : ℝ :=
  let u₁ : ℝ := 27 * (toyOdeSol (1 / 3) - (1 + 1 / 3 + 3 / 5 * (1 / 3) ^ 2))
  let u₂ : ℝ := 27 / 8 * (toyOdeSol (2 / 3) - (1 + 2 / 3 + 3 / 5 * (2 / 3) ^ 2))
  let u₃ : ℝ := toyOdeSol 1 - (1 + 1 + 3 / 5 * 1 ^ 2)
  let c₃ : ℝ := 3 * u₁ - 3 * u₂ + u₃
  let c₄ : ℝ := -(15 / 2) * u₁ + 12 * u₂ - 9 / 2 * u₃
  let c₅ : ℝ := 9 / 2 * u₁ - 9 * u₂ + 9 / 2 * u₃
  1 + t + 3 / 5 * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5

/-- Unfolding equation for `toyPriorMean`. -/
theorem toyPriorMean_def (t : ℝ) :
    toyPriorMean t =
      let u₁ : ℝ := 27 * (toyOdeSol (1 / 3) - (1 + 1 / 3 + 3 / 5 * (1 / 3) ^ 2))
      let u₂ : ℝ := 27 / 8 * (toyOdeSol (2 / 3) - (1 + 2 / 3 + 3 / 5 * (2 / 3) ^ 2))
      let u₃ : ℝ := toyOdeSol 1 - (1 + 1 + 3 / 5 * 1 ^ 2)
      let c₃ : ℝ := 3 * u₁ - 3 * u₂ + u₃
      let c₄ : ℝ := -(15 / 2) * u₁ + 12 * u₂ - 9 / 2 * u₃
      let c₅ : ℝ := 9 / 2 * u₁ - 9 * u₂ + 9 / 2 * u₃
      1 + t + 3 / 5 * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 := by rfl

private theorem toyPriorMean_eq_poly :
    ∃ c₃ c₄ c₅ : ℝ, ∀ t : ℝ,
      toyPriorMean t = 1 + t + 3 / 5 * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 :=
  ⟨_, _, _, fun _ ↦ rfl⟩

/-- `toyPriorMean` is globally smooth (`ContDiff ℝ (⊤ : ℕ∞)`). -/
theorem contDiff_toyPriorMean : ContDiff ℝ (⊤ : ℕ∞) toyPriorMean := by
  rcases toyPriorMean_eq_poly with ⟨c₃, c₄, c₅, hpoly⟩
  rw [funext hpoly]; fun_prop

/-- `toyPriorMean` matches `toyOdeSol` at `t = 0`. -/
@[simp]
theorem toyPriorMean_zero : toyPriorMean 0 = 1 := by simp [toyPriorMean_def]

private theorem hasDerivAt_poly5 (c₃ c₄ c₅ t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 + x + 3 / 5 * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 + c₅ * x ^ 5)
      (1 + 6 / 5 * t + 3 * c₃ * t ^ 2 + 4 * c₄ * t ^ 3 + 5 * c₅ * t ^ 4) t := by
  have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).fun_add
    (HasDerivAt.const_mul (3 / 5) (hasDerivAt_pow 2 t))
  have h3 := HasDerivAt.const_mul c₃ (hasDerivAt_pow 3 t)
  have h4 := HasDerivAt.const_mul c₄ (hasDerivAt_pow 4 t)
  have h5 := HasDerivAt.const_mul c₅ (hasDerivAt_pow 5 t)
  exact (((h1.fun_add h3).fun_add h4).fun_add h5).congr_deriv (by push_cast; ring)

/-- First derivative of `toyPriorMean` at `t = 0` equals `1`. -/
@[simp]
theorem deriv_toyPriorMean_zero : deriv toyPriorMean 0 = 1 := by
  rcases toyPriorMean_eq_poly with ⟨c₃, c₄, c₅, hpoly⟩
  rw [funext hpoly]; simpa using (hasDerivAt_poly5 c₃ c₄ c₅ 0).deriv

/-- Second derivative of `toyPriorMean` at `t = 0` equals `6 / 5`. -/
@[simp]
theorem iteratedDeriv_two_toyPriorMean_zero : deriv^[2] toyPriorMean 0 = 6 / 5 := by
  rcases toyPriorMean_eq_poly with ⟨c₃, c₄, c₅, hpoly⟩
  have hderiv : deriv toyPriorMean =
      fun t ↦ 1 + 6 / 5 * t + 3 * c₃ * t ^ 2 + 4 * c₄ * t ^ 3 + 5 * c₅ * t ^ 4 := by
    rw [funext hpoly]; exact funext fun t ↦ (hasDerivAt_poly5 c₃ c₄ c₅ t).deriv
  change deriv (deriv toyPriorMean) 0 = 6 / 5
  rw [hderiv]
  have hlin := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
    (HasDerivAt.const_mul (6 / 5) (hasDerivAt_id' (0 : ℝ)))
  have hp2 := HasDerivAt.const_mul (3 * c₃) (hasDerivAt_pow 2 (0 : ℝ))
  have hp3 := HasDerivAt.const_mul (4 * c₄) (hasDerivAt_pow 3 (0 : ℝ))
  have hp4 := HasDerivAt.const_mul (5 * c₅) (hasDerivAt_pow 4 (0 : ℝ))
  rw [((((hlin.fun_add hp2).fun_add hp3).fun_add hp4)).deriv]; norm_num

/-- `toyPriorMean` interpolates `toyOdeSol` exactly at every grid node in `toyDaeGrid`. -/
theorem toyPriorMean_eq_toyOdeSol_on_grid (r : Fin 4) :
    toyPriorMean (toyDaeGrid r) = toyOdeSol (toyDaeGrid r) := by
  fin_cases r
  · change toyPriorMean 0 = toyOdeSol 0; simp
  · change toyPriorMean (1 / 3) = toyOdeSol (1 / 3); simp only [toyPriorMean_def]; ring
  · change toyPriorMean (2 / 3) = toyOdeSol (2 / 3); simp only [toyPriorMean_def]; ring
  · change toyPriorMean 1 = toyOdeSol 1; simp only [toyPriorMean_def]; ring

/-- The global polynomial prior mean `toyPriorMean` is genuinely distinct from `toyOdeSol`. -/
theorem toyPriorMean_ne_toyOdeSol : toyPriorMean ≠ toyOdeSol := by
  intro heq
  rcases toyPriorMean_eq_poly with ⟨c₃, c₄, c₅, hpoly⟩
  let P : Polynomial ℝ :=
    Polynomial.C 1 + Polynomial.X + Polynomial.C (3 / 5) * Polynomial.X ^ 2 +
      Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₄ * Polynomial.X ^ 4 +
      Polynomial.C c₅ * Polynomial.X ^ 5
  have hP_eval : ∀ t, P.eval t = toyPriorMean t := fun t ↦ by rw [hpoly t]; simp [P]
  have hP_deriv : ∀ t, HasDerivAt (fun x ↦ P.eval x) (P.derivative.eval t) t := fun t ↦ by
    have heq1 : (fun x ↦ P.eval x) =
        fun x : ℝ ↦ 1 + x + 3 / 5 * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 + c₅ * x ^ 5 :=
      funext fun x ↦ (hP_eval x).trans (hpoly x)
    have hev : P.derivative.eval t =
        1 + 6 / 5 * t + 3 * c₃ * t ^ 2 + 4 * c₄ * t ^ 3 + 5 * c₅ * t ^ 4 := by simp [P]; ring
    rw [heq1, hev]; exact hasDerivAt_poly5 c₃ c₄ c₅ t
  have hode_eq : ∀ t ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2),
      P.derivative.eval t = (Polynomial.C (3 / 5) * P ^ 2 + Polynomial.C (2 / 5)).eval t := by
    intro t ht
    have hder2 : HasDerivAt (fun x ↦ P.eval x) (3 / 5 * toyOdeSol t ^ 2 + 2 / 5) t := by
      have hfun : (fun x ↦ P.eval x) = toyOdeSol :=
        funext fun x ↦ (hP_eval x).trans (congrFun heq x)
      rw [hfun]; exact hasDerivAt_toyOdeSol_Ioo ht
    rw [(hP_deriv t).unique hder2]; simp [hP_eval t, heq]
  have hpoly_eq : P.derivative = Polynomial.C (3 / 5) * P ^ 2 + Polynomial.C (2 / 5) :=
    Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.Ioo_infinite (by norm_num : (-(1 / 2) : ℝ) < 1 / 2)).mono hode_eq)
  have hcoeff2 : P.coeff 2 = 3 / 5 := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (by norm_num : 2 ≠ 0),
      Polynomial.coeff_X_of_ne_one (by norm_num : 2 ≠ 1), Polynomial.coeff_C_mul_X_pow]
    norm_num
  have hdeg2 : 2 ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff2]; norm_num)
  have hdeg_rhs :
      (Polynomial.C (3 / 5) * P ^ 2 + Polynomial.C (2 / 5)).natDegree = 2 * P.natDegree := by
    have hmul_deg : (Polynomial.C (3 / 5) * P ^ 2).natDegree = 2 * P.natDegree := by
      rw [Polynomial.natDegree_C_mul (by norm_num : (3 / 5 : ℝ) ≠ 0), Polynomial.natDegree_pow]
    have hlt : (Polynomial.C (2 / 5) : Polynomial ℝ).natDegree <
        (Polynomial.C (3 / 5) * P ^ 2).natDegree := by
      rw [hmul_deg, Polynomial.natDegree_C]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hmul_deg]
  have hdeg_lhs : P.derivative.natDegree ≤ P.natDegree - 1 := Polynomial.natDegree_derivative_le P
  have hdeg_eq := congrArg Polynomial.natDegree hpoly_eq
  rw [hdeg_rhs] at hdeg_eq; omega

/-- Because `toyPriorMean` matches `toyOdeSol` on `toyDaeGrid` and matches derivatives up to order
2 at `t = 0`, `gprReconstructionBias` vanishes identically for any smooth kernel `k` and nugget
`σGP`. -/
theorem gprReconstructionBias_toyPriorMean_eq_zero (k : Fin 1 → ℝ → ℝ → ℝ) (σGP : Fin 1 → ℝ)
    (hk : ∀ i r, ContDiff ℝ (⊤ : ℕ∞) (k i (toyDaeGrid r))) :
    gprReconstructionBias (fun _ ↦ toyOdeSol) (fun _ ↦ toyPriorMean) k (fun _ ↦ toyDaeGrid)
      σGP toyDaeQueries = 0 := by
  ext idx
  have hgrid : (fun r ↦ toyOdeSol (toyDaeGrid r)) - gprMeanVec toyPriorMean toyDaeGrid = 0 := by
    ext r
    rw [Pi.sub_apply, Pi.zero_apply, gprMeanVec_apply, toyPriorMean_eq_toyOdeSol_on_grid,
      sub_self]
  fin_cases idx
  · dsimp
    rw [gprReconstructionBias_apply_of_contDiff_infty (fun _ ↦ toyOdeSol) (fun _ ↦ toyDaeGrid)
      σGP toyDaeQueries (show toyDaeQueries 0 = (0, 0, 0) by simp [toyDaeQueries_def])
      (fun _ ↦ contDiff_toyPriorMean) hk, hgrid, dotProduct_zero]; simp
  · dsimp
    rw [gprReconstructionBias_apply_of_contDiff_infty (fun _ ↦ toyOdeSol) (fun _ ↦ toyDaeGrid)
      σGP toyDaeQueries (show toyDaeQueries 1 = (0, 1, 0) by simp [toyDaeQueries_def])
      (fun _ ↦ contDiff_toyPriorMean) hk, hgrid, dotProduct_zero]; simp
  · dsimp
    rw [gprReconstructionBias_apply_of_contDiff_infty (fun _ ↦ toyOdeSol) (fun _ ↦ toyDaeGrid)
      σGP toyDaeQueries (show toyDaeQueries 2 = (0, 2, 0) by simp [toyDaeQueries_def])
      (fun _ ↦ contDiff_toyPriorMean) hk, hgrid, dotProduct_zero]; simp

private theorem contDiff_squaredExpKernel_right (lam beta s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (squaredExpKernel lam beta s) := by
  have heq : squaredExpKernel lam beta s =
      fun t : ℝ ↦ lam * Real.exp (-((s - t) ^ 2) / (2 * beta ^ 2)) := by
    ext t; rw [squaredExpKernel_apply, Real.norm_eq_abs, sq_abs]
  rw [heq]; fun_prop

private theorem contDiff_rationalQuadKernel_right (lam : ℝ) {alpha beta : ℝ}
    (halpha : 0 < alpha) (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (rationalQuadKernel lam alpha beta s) := by
  have heq : rationalQuadKernel lam alpha beta s =
      fun t : ℝ ↦ lam * (1 + (s - t) ^ 2 / (2 * alpha * beta ^ 2)) ^ (-alpha) := by
    ext t; rw [rationalQuadKernel_apply, Real.norm_eq_abs, sq_abs]
  rw [heq]
  refine contDiff_const.mul (ContDiff.rpow_const_of_ne (by fun_prop) fun t ↦ ?_)
  have hnn : 0 ≤ (s - t) ^ 2 / (2 * alpha * beta ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
  linarith

private def ToyDaeGprNonvacuityFor (k : Fin 1 → ℝ → ℝ → ℝ) : Prop :=
  ∃ (V : Set (Fin 5 → ℝ)) (ρ C : ℝ) (σε σGP : Fin 1 → ℝ) (δ : ℝ),
    IsOpen V ∧ toyDaeRoot ∈ V ∧ 0 < ρ ∧ 0 < C ∧
    (∀ i, 0 < σε i) ∧ (∀ i, 0 < σGP i) ∧ 0 < δ ∧ δ < 1 ∧
    let ts : ∀ _ : Fin 1, Fin 4 → ℝ := fun _ ↦ toyDaeGrid
    let f : Fin 1 → ℝ → ℝ := fun _ ↦ toyOdeSol
    let mPrior : Fin 1 → ℝ → ℝ := fun _ ↦ toyPriorMean
    let queries := toyDaeQueries
    let b := gprReconstructionBias f mPrior k ts σGP queries
    let W := gprStackedWeightMatrix k ts σGP queries
    let rδ := fixedDesignRadius b (gprDerivCov W (indepObsCov σε)) δ
    let dHat : EuclideanSpace ℝ (ObsIdx (fun _ : Fin 1 ↦ 4)) → Fin 3 → ℝ :=
      fun om ↦ gprStackedDerivEst mPrior k ts σGP queries (noiseFreeObs f ts + (id om).ofLp)
    let μ : Measure (EuclideanSpace ℝ (ObsIdx (fun _ : Fin 1 ↦ 4))) :=
      ProbabilityTheory.multivariateGaussian 0 (indepObsCov σε)
    mvPolynomialSquareEval toyDaeSystem (toyDaeRoot, exactDerivVec f queries) = 0 ∧
    IsUnit (jacobianZ (mvPolynomialSquareEval toyDaeSystem) toyDaeRoot
      (exactDerivVec f queries)) ∧
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i)) ∧
    (∀ i r, ContDiff ℝ (⊤ : ℕ∞) (k i (ts i r))) ∧
    mPrior ≠ f ∧ b = 0 ∧
    HasLaw (id : EuclideanSpace ℝ (ObsIdx (fun _ : Fin 1 ↦ 4)) → _)
      (ProbabilityTheory.multivariateGaussian 0 (indepObsCov σε)) μ ∧
    rδ < ρ ∧
    1 - δ ≤ μ.real {om |
      ‖dHat om - exactDerivVec f queries‖ ≤ rδ ∧
      (∃! zHat, zHat ∈ V ∧ mvPolynomialSquareEval toyDaeSystem (zHat, dHat om) = 0) ∧
      ∀ zHat ∈ V, mvPolynomialSquareEval toyDaeSystem (zHat, dHat om) = 0 →
        ‖toyDaeProj *ᵥ (zHat - toyDaeRoot)‖ ≤
          ‖sensitivityMatrix (mvPolynomialSquareEval toyDaeSystem)
            toyDaeRoot (exactDerivVec f queries) toyDaeProj‖ * rδ + C * rδ ^ 2}

private theorem toyDae_gpr_nonvacuity_of_kernel (k : Fin 1 → ℝ → ℝ → ℝ)
    (hk : ∀ i r, ContDiff ℝ (⊤ : ℕ∞) (k i (toyDaeGrid r))) :
    ToyDaeGprNonvacuityFor k := by
  let f : Fin 1 → ℝ → ℝ := fun _ ↦ toyOdeSol
  let mPrior : Fin 1 → ℝ → ℝ := fun _ ↦ toyPriorMean
  let ts : ∀ _ : Fin 1, Fin 4 → ℝ := fun _ ↦ toyDaeGrid
  let queries := toyDaeQueries
  have hroot : mvPolynomialSquareEval toyDaeSystem (toyDaeRoot, exactDerivVec f queries) = 0 := by
    rw [exactDerivVec_toyOdeSol_eq]; exact mvPolynomialSquareEval_toyDaeSystem_root
  have hJz : IsUnit (jacobianZ (mvPolynomialSquareEval toyDaeSystem) toyDaeRoot
      (exactDerivVec f queries)) := by
    rw [exactDerivVec_toyOdeSol_eq]; exact isUnit_jacobianZ_toyDaeSystem
  obtain ⟨V, ρ, C, hV_open, hzStar_V, hρ_pos, hC_pos, hbound⟩ :=
    fixed_design_local_error_bound_mvPolynomial_gpr toyDaeSystem toyDaeRoot toyDaeProj f queries
      hroot hJz
  let σGP : Fin 1 → ℝ := fun _ ↦ 1
  let δ : ℝ := 1 / 2
  let W := gprStackedWeightMatrix k ts σGP queries
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun idx : Fin 3 ↦
    Real.sqrt (2 * (W * Wᵀ) idx idx * Real.log (2 * 3 / δ))
  have hM_nn : 0 ≤ M :=
    (Real.sqrt_nonneg _).trans (Finset.le_sup' (fun idx : Fin 3 ↦
      Real.sqrt (2 * (W * Wᵀ) idx idx * Real.log (2 * 3 / δ))) (Finset.mem_univ 0))
  let σε0 : ℝ := ρ / (2 * (M + 1))
  have hσε0_pos : 0 < σε0 := div_pos hρ_pos (by positivity)
  let σε : Fin 1 → ℝ := fun _ ↦ σε0
  have hm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i) := fun _ ↦ contDiff_toyPriorMean
  have hm_ne : mPrior ≠ f := fun h ↦ toyPriorMean_ne_toyOdeSol (congrFun h 0)
  have hb0 : gprReconstructionBias f mPrior k ts σGP queries = 0 :=
    gprReconstructionBias_toyPriorMean_eq_zero k σGP hk
  have hcov_eq : ∀ idx : Fin 3,
      gprDerivCov W (indepObsCov σε) idx idx = σε0 ^ 2 * (W * Wᵀ) idx idx := fun idx ↦ by
    rw [gprDerivCov_def, indepObsCov_eq_diagonal]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.mul_sum, σε]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrδ_lt :
      fixedDesignRadius (gprReconstructionBias f mPrior k ts σGP queries)
        (gprDerivCov W (indepObsCov σε)) δ < ρ := by
    rw [hb0, fixedDesignRadius_def]
    refine (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun idx _ ↦ ?_
    simp only [Pi.zero_apply, abs_zero, zero_add, hcov_eq idx, Nat.cast_ofNat]
    have hfactor :
        2 * (σε0 ^ 2 * (W * Wᵀ) idx idx) * Real.log (2 * 3 / δ) =
          σε0 ^ 2 * (2 * (W * Wᵀ) idx idx * Real.log (2 * 3 / δ)) := by ring
    rw [hfactor, Real.sqrt_mul (sq_nonneg σε0), Real.sqrt_sq hσε0_pos.le]
    have hidx_le : Real.sqrt (2 * (W * Wᵀ) idx idx * Real.log (2 * 3 / δ)) ≤ M :=
      Finset.le_sup' (fun j : Fin 3 ↦
        Real.sqrt (2 * (W * Wᵀ) j j * Real.log (2 * 3 / δ))) (Finset.mem_univ idx)
    calc
      σε0 * Real.sqrt (2 * (W * Wᵀ) idx idx * Real.log (2 * 3 / δ))
          ≤ σε0 * M := by gcongr
      _ = ρ * (M / (2 * (M + 1))) := by dsimp [σε0]; ring
      _ < ρ := by
          have hlt1 : M / (2 * (M + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
          nlinarith
  have hprob := hbound (ProbabilityTheory.multivariateGaussian 0 (indepObsCov σε))
    mPrior k ts σGP σε hm hk (ε := id) HasLaw.id (by norm_num [δ]) (by norm_num [δ]) hrδ_lt
  exact ⟨V, ρ, C, σε, σGP, δ, hV_open, hzStar_V, hρ_pos, hC_pos,
    fun _ ↦ hσε0_pos, fun _ ↦ zero_lt_one, by norm_num [δ], by norm_num [δ],
    hroot, hJz, hm, hk, hm_ne, hb0, HasLaw.id, hrδ_lt, hprob⟩

/-- Joint non-vacuity witness instantiating `fixed_design_local_error_bound_mvPolynomial_gpr`
for `squaredExpKernel 1 1` on `toyDaeSystem`, `toyDaeGrid`, `toyDaeQueries`, and `toyPriorMean`
with `σε > 0`, `σGP > 0`, `b = 0`, `mPrior ≠ f`, and positive probability
`1 - δ ≤ μ.real { ... }`. -/
theorem toyDae_squaredExp_gpr_nonvacuity :
    ∃ (V : Set (Fin 5 → ℝ)) (ρ C : ℝ) (σε σGP : Fin 1 → ℝ) (δ : ℝ),
      IsOpen V ∧ toyDaeRoot ∈ V ∧ 0 < ρ ∧ 0 < C ∧
      (∀ i, 0 < σε i) ∧ (∀ i, 0 < σGP i) ∧ 0 < δ ∧ δ < 1 ∧
      let k : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ PaperLib.ProbabilityTheory.squaredExpKernel 1 1
      let ts : ∀ _ : Fin 1, Fin 4 → ℝ := fun _ ↦ toyDaeGrid
      let f : Fin 1 → ℝ → ℝ := fun _ ↦ toyOdeSol
      let mPrior : Fin 1 → ℝ → ℝ := fun _ ↦ toyPriorMean
      let queries := toyDaeQueries
      let b := gprReconstructionBias f mPrior k ts σGP queries
      let W := gprStackedWeightMatrix k ts σGP queries
      let rδ := fixedDesignRadius b (gprDerivCov W (indepObsCov σε)) δ
      let dHat : EuclideanSpace ℝ (ObsIdx (fun _ : Fin 1 ↦ 4)) → Fin 3 → ℝ :=
        fun om ↦ gprStackedDerivEst mPrior k ts σGP queries (noiseFreeObs f ts + (id om).ofLp)
      let μ : Measure (EuclideanSpace ℝ (ObsIdx (fun _ : Fin 1 ↦ 4))) :=
        ProbabilityTheory.multivariateGaussian 0 (indepObsCov σε)
      mvPolynomialSquareEval toyDaeSystem (toyDaeRoot, exactDerivVec f queries) = 0 ∧
      IsUnit (jacobianZ (mvPolynomialSquareEval toyDaeSystem) toyDaeRoot
        (exactDerivVec f queries)) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i)) ∧
      (∀ i r, ContDiff ℝ (⊤ : ℕ∞) (k i (ts i r))) ∧
      mPrior ≠ f ∧ b = 0 ∧
      HasLaw (id : EuclideanSpace ℝ (ObsIdx (fun _ : Fin 1 ↦ 4)) → _)
        (ProbabilityTheory.multivariateGaussian 0 (indepObsCov σε)) μ ∧
      rδ < ρ ∧
      1 - δ ≤ μ.real {om |
        ‖dHat om - exactDerivVec f queries‖ ≤ rδ ∧
        (∃! zHat, zHat ∈ V ∧ mvPolynomialSquareEval toyDaeSystem (zHat, dHat om) = 0) ∧
        ∀ zHat ∈ V, mvPolynomialSquareEval toyDaeSystem (zHat, dHat om) = 0 →
          ‖toyDaeProj *ᵥ (zHat - toyDaeRoot)‖ ≤
            ‖sensitivityMatrix (mvPolynomialSquareEval toyDaeSystem)
              toyDaeRoot (exactDerivVec f queries) toyDaeProj‖ * rδ + C * rδ ^ 2} :=
  toyDae_gpr_nonvacuity_of_kernel (fun _ ↦ PaperLib.ProbabilityTheory.squaredExpKernel 1 1)
    fun _ r ↦ contDiff_squaredExpKernel_right 1 1 (toyDaeGrid r)

/-- Joint non-vacuity witness instantiating `fixed_design_local_error_bound_mvPolynomial_gpr`
for `rationalQuadKernel 1 1 1` on `toyDaeSystem`, `toyDaeGrid`, `toyDaeQueries`, and
`toyPriorMean` with `σε > 0`, `σGP > 0`, `b = 0`, `mPrior ≠ f`, and positive probability
`1 - δ ≤ μ.real { ... }`. -/
theorem toyDae_rationalQuad_gpr_nonvacuity :
    ∃ (V : Set (Fin 5 → ℝ)) (ρ C : ℝ) (σε σGP : Fin 1 → ℝ) (δ : ℝ),
      IsOpen V ∧ toyDaeRoot ∈ V ∧ 0 < ρ ∧ 0 < C ∧
      (∀ i, 0 < σε i) ∧ (∀ i, 0 < σGP i) ∧ 0 < δ ∧ δ < 1 ∧
      let k : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ ProbabilityTheory.rationalQuadKernel 1 1 1
      let ts : ∀ _ : Fin 1, Fin 4 → ℝ := fun _ ↦ toyDaeGrid
      let f : Fin 1 → ℝ → ℝ := fun _ ↦ toyOdeSol
      let mPrior : Fin 1 → ℝ → ℝ := fun _ ↦ toyPriorMean
      let queries := toyDaeQueries
      let b := gprReconstructionBias f mPrior k ts σGP queries
      let W := gprStackedWeightMatrix k ts σGP queries
      let rδ := fixedDesignRadius b (gprDerivCov W (indepObsCov σε)) δ
      let dHat : EuclideanSpace ℝ (ObsIdx (fun _ : Fin 1 ↦ 4)) → Fin 3 → ℝ :=
        fun om ↦ gprStackedDerivEst mPrior k ts σGP queries (noiseFreeObs f ts + (id om).ofLp)
      let μ : Measure (EuclideanSpace ℝ (ObsIdx (fun _ : Fin 1 ↦ 4))) :=
        ProbabilityTheory.multivariateGaussian 0 (indepObsCov σε)
      mvPolynomialSquareEval toyDaeSystem (toyDaeRoot, exactDerivVec f queries) = 0 ∧
      IsUnit (jacobianZ (mvPolynomialSquareEval toyDaeSystem) toyDaeRoot
        (exactDerivVec f queries)) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i)) ∧
      (∀ i r, ContDiff ℝ (⊤ : ℕ∞) (k i (ts i r))) ∧
      mPrior ≠ f ∧ b = 0 ∧
      HasLaw (id : EuclideanSpace ℝ (ObsIdx (fun _ : Fin 1 ↦ 4)) → _)
        (ProbabilityTheory.multivariateGaussian 0 (indepObsCov σε)) μ ∧
      rδ < ρ ∧
      1 - δ ≤ μ.real {om |
        ‖dHat om - exactDerivVec f queries‖ ≤ rδ ∧
        (∃! zHat, zHat ∈ V ∧ mvPolynomialSquareEval toyDaeSystem (zHat, dHat om) = 0) ∧
        ∀ zHat ∈ V, mvPolynomialSquareEval toyDaeSystem (zHat, dHat om) = 0 →
          ‖toyDaeProj *ᵥ (zHat - toyDaeRoot)‖ ≤
            ‖sensitivityMatrix (mvPolynomialSquareEval toyDaeSystem)
              toyDaeRoot (exactDerivVec f queries) toyDaeProj‖ * rδ + C * rδ ^ 2} :=
  toyDae_gpr_nonvacuity_of_kernel (fun _ ↦ ProbabilityTheory.rationalQuadKernel 1 1 1)
    fun _ r ↦ contDiff_rationalQuadKernel_right 1 zero_lt_one (toyDaeGrid r)

/-! ### Controlled CSTR example -/

/-- Known sinusoidal coolant input $u(t) = \sin(0.5 t)$ for the controlled CSTR model. -/
noncomputable def cstrInput (t : ℝ) : ℝ := Real.sin (t / 2)

/-- Unfolding equation for `cstrInput`. -/
theorem cstrInput_def : cstrInput = fun t ↦ Real.sin (t / 2) := by rfl

/-- Pointwise evaluation of `cstrInput`. -/
@[simp]
theorem cstrInput_apply (t : ℝ) : cstrInput t = Real.sin (t / 2) := by rfl

/-- `cstrInput` is globally smooth (`ContDiff ℝ (⊤ : ℕ∞)`). -/
theorem contDiff_cstrInput : ContDiff ℝ (⊤ : ℕ∞) cstrInput := by
  rw [cstrInput_def]; fun_prop

/-- Closed-form $j$-th derivative of `cstrInput`:
$u^{(j)}(t) = 2^{-j} \sin(t / 2 + j \pi / 2)$. -/
theorem iteratedDeriv_cstrInput (j : ℕ) (t : ℝ) :
    iteratedDeriv j cstrInput t =
      (1 / 2 : ℝ) ^ j * Real.sin (t / 2 + (j : ℝ) * (Real.pi / 2)) := by
  have hfun : ∀ n : ℕ, iteratedDeriv n cstrInput =
      fun x : ℝ ↦ (1 / 2 : ℝ) ^ n * Real.sin (x / 2 + (n : ℝ) * (Real.pi / 2)) := by
    intro n
    induction n with
    | zero => ext x; simp [cstrInput_def]
    | succ n ih =>
        ext x
        rw [iteratedDeriv_succ, ih]
        have hlin : HasDerivAt (fun y : ℝ ↦ y / 2 + (n : ℝ) * (Real.pi / 2)) (1 / 2) x :=
          ((HasDerivAt.div_const (hasDerivAt_id' x) 2).fun_add
            (hasDerivAt_const x ((n : ℝ) * (Real.pi / 2)))).congr_deriv (by ring)
        have hsin : HasDerivAt
            (fun y : ℝ ↦ (1 / 2 : ℝ) ^ n * Real.sin (y / 2 + (n : ℝ) * (Real.pi / 2)))
            ((1 / 2 : ℝ) ^ n * (Real.cos (x / 2 + (n : ℝ) * (Real.pi / 2)) * (1 / 2))) x :=
          HasDerivAt.const_mul _ (HasDerivAt.comp x (Real.hasDerivAt_sin _) hlin)
        rw [hsin.deriv, ← Real.sin_add_pi_div_two]
        have harg : x / 2 + (n : ℝ) * (Real.pi / 2) + Real.pi / 2 =
            x / 2 + ((n + 1 : ℕ) : ℝ) * (Real.pi / 2) := by push_cast; ring
        rw [harg]; ring
  exact congrFun (hfun j) t

/-- Iterate-form $j$-th derivative of `cstrInput`. -/
theorem deriv_iterate_cstrInput (j : ℕ) (t : ℝ) :
    deriv^[j] cstrInput t = (1 / 2 : ℝ) ^ j * Real.sin (t / 2 + (j : ℝ) * (Real.pi / 2)) := by
  rw [← iteratedDeriv_eq_iterate, iteratedDeriv_cstrInput]

/-- Measured reactor output $y_1(t) = 700\,T(t)$. -/
def cstrOutput (T : ℝ → ℝ) (t : ℝ) : ℝ := 700 * T t

/-- Unfolding equation for `cstrOutput`. -/
theorem cstrOutput_def (T : ℝ → ℝ) : cstrOutput T = fun t ↦ 700 * T t := by rfl

/-- Pointwise evaluation of `cstrOutput`. -/
@[simp]
theorem cstrOutput_apply (T : ℝ → ℝ) (t : ℝ) : cstrOutput T t = 700 * T t := by rfl

/-- $j$-th derivative of the measured CSTR output `cstrOutput T`. -/
theorem iteratedDeriv_cstrOutput (T : ℝ → ℝ) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (cstrOutput T) t = 700 * iteratedDeriv j T t := by
  rw [cstrOutput_def]; exact iteratedDeriv_const_mul_field 700 T

/-- Heat-balance expression $F_T(C, T, r_{\mathrm{eff}}, t)$ for the controlled CSTR model. -/
noncomputable def cstrHeatBalance (τ Tin H K C T rEff t : ℝ) : ℝ :=
  (Tin - T) / (2 * τ) + (2857 / 100000 : ℝ) * H * rEff * C - 2 * K * T +
    (8571 / 10000 : ℝ) * K + (5714 / 100000 : ℝ) * K * cstrInput t

/-- Unfolding equation for `cstrHeatBalance`. -/
theorem cstrHeatBalance_def (τ Tin H K C T rEff t : ℝ) :
    cstrHeatBalance τ Tin H K C T rEff t =
      (Tin - T) / (2 * τ) + (2857 / 100000 : ℝ) * H * rEff * C - 2 * K * T +
        (8571 / 10000 : ℝ) * K + (5714 / 100000 : ℝ) * K * cstrInput t := by rfl

/-- Right-hand side of the scaled reactant concentration equation
$C'(t) = \frac{1 - C}{2 \tau} - 2 r_{\mathrm{eff}} C$. -/
noncomputable def cstrConcentrationRhs (τ C rEff : ℝ) : ℝ :=
  (1 - C) / (2 * τ) - 2 * rEff * C

/-- Unfolding equation for `cstrConcentrationRhs`. -/
theorem cstrConcentrationRhs_def (τ C rEff : ℝ) :
    cstrConcentrationRhs τ C rEff = (1 - C) / (2 * τ) - 2 * rEff * C := by rfl

/-- Right-hand side of the scaled reactor temperature equation
$T'(t) = F_T(C, T, r_{\mathrm{eff}}, t)$. -/
noncomputable def cstrTempRhs (τ Tin H K C T rEff t : ℝ) : ℝ :=
  cstrHeatBalance τ Tin H K C T rEff t

/-- Unfolding equation for `cstrTempRhs`. -/
theorem cstrTempRhs_def (τ Tin H K C T rEff t : ℝ) :
    cstrTempRhs τ Tin H K C T rEff t = cstrHeatBalance τ Tin H K C T rEff t := by rfl

/-- Right-hand side of the auxiliary Arrhenius reaction-rate state equation
$r'_{\mathrm{eff}}(t) = \frac{12.5\,r_{\mathrm{eff}}}{T^2} F_T(C, T, r_{\mathrm{eff}}, t)$. -/
noncomputable def cstrArrheniusRhs (τ Tin H K C T rEff t : ℝ) : ℝ :=
  (25 / 2 : ℝ) * rEff / T ^ 2 * cstrHeatBalance τ Tin H K C T rEff t

/-- Unfolding equation for `cstrArrheniusRhs`. -/
theorem cstrArrheniusRhs_def (τ Tin H K C T rEff t : ℝ) :
    cstrArrheniusRhs τ Tin H K C T rEff t =
      (25 / 2 : ℝ) * rEff / T ^ 2 * cstrHeatBalance τ Tin H K C T rEff t := by rfl

/-- Latent-factor scaling invariance of the product $H \cdot C \cdot r_{\mathrm{eff}}$. -/
theorem cstr_latent_product_scale_invariant (H C rEff : ℝ) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    (H / (α * β)) * (α * C) * (β * rEff) = H * C * rEff := by
  field_simp [hα, hβ]

/-- Exact invariance of `cstrHeatBalance` under rescaling $(H, C, r_{\mathrm{eff}}) \mapsto
(H / (\alpha \beta), \alpha C, \beta r_{\mathrm{eff}})$ for nonzero $\alpha, \beta$. -/
theorem cstrHeatBalance_scale_invariant (τ Tin H K C T rEff t : ℝ) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    cstrHeatBalance τ Tin (H / (α * β)) K (α * C) T (β * rEff) t =
      cstrHeatBalance τ Tin H K C T rEff t := by
  rw [cstrHeatBalance_def, cstrHeatBalance_def]
  have hprod : (H / (α * β)) * (β * rEff) * (α * C) = H * rEff * C := by field_simp [hα, hβ]
  rw [mul_assoc (2857 / 100000 : ℝ) (H / (α * β)) (β * rEff),
    mul_assoc (2857 / 100000 : ℝ) ((H / (α * β)) * (β * rEff)) (α * C), hprod]
  ring

end Papers.arxiv_2609_30451
end
