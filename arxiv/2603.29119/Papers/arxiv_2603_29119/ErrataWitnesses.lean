module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Peter Quawas, Miroslav Krstic,
   Yuanyuan Shi, "Sampling-Horizon Neural Operator Predictors for Nonlinear Control under
   Delayed Inputs", arXiv:2603.29119 (v1), https://arxiv.org/abs/2603.29119. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29119.StabilityAnalysis

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Non-Vacuity Witnesses and Source Discrepancy Counterexamples

Concrete nonlinear system witnesses and constructive counterexamples for `arXiv:2603.29119v1`
(*"Sampling-Horizon Neural Operator Predictors for Nonlinear Control under Delayed Inputs"*, Luke
Bhan, Peter Quawas, Miroslav Krstic, Yuanyuan Shi, 2026):

1. **Joint intended-domain non-vacuity (`witness_thm_main_result_case1`,
   `witness_thm_main_result_case2`, `witness_deepONet_and_transport_iss`)**:
   instantiates every hypothesis of Theorem 1 (Cases 1 and 2), the DeepONet closed-loop
   approximators, and the backstepping transport ISS gains on the genuinely nonlinear delayed
   system $\dot{X}(t) = \frac{1}{2}\sin X(t) + U(t - 1)$ with stabilizing linear feedback
   $\kappa(X) = -2X$, nonzero initial state $X_0 \neq 0$, and positive approximation error
   $\varepsilon > 0$.
2. **Erratum 1 (`err1_counterexample_eq_wu`, `err1_counterexample_main_result`)**:
   `assumption:gas` in `main.tex` omits $\kappa(0) = 0$; on $\dot{X} = -X + U^2 - U$ with
   $\kappa(X) = 1$, all four assumptions (using delay-free GAS at $0$ without $\kappa(0) = 0$)
   hold, yet Eqs. (29) and (33) fail at $X_0 = 0, U_0 \equiv 0, \varepsilon = 0$.
3. **Erratum 2 (`err2_counterexample_lemma1`)**:
   `lemma:operator-continuity` in `main.tex` omits trajectory containment $P_1, P_2 \in \mathcal{X}$
   along $[-D, 0]$; on $\dot{X} = -X + 2U + 100\max(X - 1, 0)$ with
   $\mathcal{X} = \mathcal{U} = \overline{B}(0, 1)$ ($C_f = 2$), trajectories exit $\mathcal{X}$
   and violate the $C_{\mathcal{P}}(1, 2) = 2 e^2$ Lipschitz bound.
4. **Erratum 3 (`err3_counterexample_case1_pointwise`)**:
   Appendix A.2 Part (c)(i) in `main.tex` claims $|\hat{Z}(t) - X(t+D)| \le \varepsilon$ on
   $[T_i, T_{i+1})$ in Case 1; on $\dot{X} = U$, $\kappa(X) = -X$, $D = h = 1$, a closed-loop
   trajectory with global operator approximation error $\varepsilon$ reaches
   $|\hat{Z}(1/2) - X(3/2)| = \frac{3}{2}\varepsilon > \varepsilon$.

## Source correspondence

- `main.tex`, Assumptions 1–4, Lemma 1, Theorem 1, Appendix A.2
  Part (b), and Appendix A.2 Part (c)(i).

## Formalization Notes

- Verified counterexamples for the three source discrepancies documented in
  `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2603_29119

local notation "State" n:max => EuclideanSpace ℝ (Fin n)
local notation "Input" m:max => EuclideanSpace ℝ (Fin m)

/-! ### 1. One-Dimensional Euclidean Helpers -/

section ScalarEuclideanHelpers

/-- Canonical embedding `x ↦ (x)` of `ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def euclid1 (x : ℝ) : State 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ x)

/-- Defining formula for `euclid1`. -/
theorem euclid1_def (x : ℝ) : euclid1 x = WithLp.toLp 2 (fun _ : Fin 1 ↦ x) := rfl

@[simp]
theorem euclid1_apply (x : ℝ) (i : Fin 1) : (euclid1 x) i = x := rfl

private lemma norm_euclid1_eq (v : State 1) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs]
  exact Real.sqrt_sq (abs_nonneg _)

@[simp]
theorem norm_euclid1 (x : ℝ) : ‖euclid1 x‖ = |x| := by
  rw [norm_euclid1_eq, euclid1_apply]

private lemma hasFDerivAt_coordSq (x : State 1) :
    HasFDerivAt (fun z : State 1 ↦ (z 0) ^ 2)
      ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : State 1 →L[ℝ] ℝ)) x := by
  have h0 : HasFDerivAt (fun z : State 1 ↦ z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : State 1 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hmul := h0.mul h0
  have heq : ((fun z : State 1 ↦ z 0) * (fun z : State 1 ↦ z 0)) =
      fun z : State 1 ↦ (z 0) ^ 2 := by
    funext z; simp [sq]
  have hlin : x 0 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : State 1 →L[ℝ] ℝ) +
      x 0 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : State 1 →L[ℝ] ℝ) =
      (2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : State 1 →L[ℝ] ℝ) := by
    ext v; change x 0 * v 0 + x 0 * v 0 = (2 * x 0) * v 0; ring
  rwa [heq, hlin] at hmul

private lemma fderiv_coordSq_apply (x v : State 1) :
    fderiv ℝ (fun z : State 1 ↦ (z 0) ^ 2) x v = 2 * x 0 * v 0 := by
  rw [(hasFDerivAt_coordSq x).fderiv]
  rfl

private lemma contDiff_coordSq : ContDiff ℝ 1 (fun z : State 1 ↦ (z 0) ^ 2) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : State 1 →L[ℝ] ℝ).contDiff).pow 2

private lemma contDiff_euclid1 {g : State 1 → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun x : State 1 ↦ euclid1 (g x)) :=
  (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun _ ↦ hg)

end ScalarEuclideanHelpers

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness (`\dot{X} = \tfrac{1}{2}\sin X + U`) -/

section NonVacuityWitness

/-- Nonlinear delayed plant `f(x, u) = (1/2) * sin(x) + u` in dimension `n = m = 1`. -/
@[expose] noncomputable def nlPlant (x : State 1) (u : Input 1) : State 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2) * Real.sin (x 0) + u 0)

/-- Defining formula for `nlPlant`. -/
theorem nlPlant_def (x : State 1) (u : Input 1) :
    nlPlant x u = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2) * Real.sin (x 0) + u 0) := rfl

/-- Stabilizing linear feedback `κ(x) = -2 * x` for `nlPlant`. -/
@[expose] def nlFeedback (x : State 1) : Input 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ -2 * x 0)

/-- Defining formula for `nlFeedback`. -/
theorem nlFeedback_def (x : State 1) :
    nlFeedback x = WithLp.toLp 2 (fun _ : Fin 1 ↦ -2 * x 0) := rfl

theorem locallyLipschitzProd_nlPlant : LocallyLipschitzProd nlPlant := by
  intro _ _ _ _
  refine ⟨1, zero_lt_one, zero_lt_one, fun x₁ _ x₂ _ u₁ _ u₂ _ ↦ ?_⟩
  rw [nlPlant_def, nlPlant_def, norm_euclid1_eq]
  simp only [PiLp.sub_apply, norm_euclid1_eq, one_mul]
  have hsin := Real.abs_sin_sub_sin_le (x₁ 0) (x₂ 0)
  have htr := abs_add_le ((1 / 2) * (Real.sin (x₁ 0) - Real.sin (x₂ 0))) (u₁ 0 - u₂ 0)
  have heq : (1 / 2 * Real.sin (x₁ 0) + u₁ 0) - (1 / 2 * Real.sin (x₂ 0) + u₂ 0) =
      1 / 2 * (Real.sin (x₁ 0) - Real.sin (x₂ 0)) + (u₁ 0 - u₂ 0) := by ring
  rw [heq]
  have habs : |(1 / 2 : ℝ) * (Real.sin (x₁ 0) - Real.sin (x₂ 0))| ≤ (1 / 2) * |x₁ 0 - x₂ 0| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left hsin (by norm_num)
  linarith [abs_nonneg (x₁ 0 - x₂ 0)]

theorem isStronglyForwardComplete_nlPlant : IsStronglyForwardComplete nlPlant := by
  refine ⟨fun x ↦ (x 0) ^ 2, fun r ↦ r ^ 2, fun r ↦ r ^ 2, fun r ↦ r ^ 2, 2,
    contDiff_coordSq, ODE.isClassKInf_pow (by norm_num),
    ODE.isClassKInf_pow (by norm_num), ODE.isClassKInf_pow (by norm_num),
    by norm_num,
    fun x ↦ ⟨by dsimp only; rw [norm_euclid1_eq, sq_abs],
      by dsimp only; rw [norm_euclid1_eq, sq_abs]⟩,
    fun x ω ↦ ?_⟩
  rw [fderiv_coordSq_apply, nlPlant_def]
  simp only [norm_euclid1_eq, sq_abs]
  have h1 : x 0 * Real.sin (x 0) ≤ (x 0) ^ 2 := by
    calc x 0 * Real.sin (x 0)
      _ ≤ |x 0 * Real.sin (x 0)| := le_abs_self _
      _ = |x 0| * |Real.sin (x 0)| := abs_mul _ _
      _ ≤ |x 0| * |x 0| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)
      _ = (x 0) ^ 2 := by rw [← sq, sq_abs]
  have h2 : 2 * x 0 * ω 0 ≤ (x 0) ^ 2 + (ω 0) ^ 2 := by
    nlinarith [sq_nonneg (x 0 - ω 0)]
  nlinarith

theorem contDiff_nlFeedback : ContDiff ℝ 1 nlFeedback :=
  contDiff_euclid1 ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff))

theorem nlFeedback_zero : nlFeedback 0 = 0 := by
  ext i; simp [nlFeedback_def]

theorem isISSLyapunov_nlPlant : IsISSLyapunov nlPlant nlFeedback := by
  refine ⟨fun x ↦ (x 0) ^ 2, fun r ↦ r ^ 2, fun r ↦ r ^ 2, fun r ↦ 2 * r ^ 2, fun r ↦ r ^ 2,
    contDiff_coordSq, ODE.isClassKInf_pow (by norm_num),
    ODE.isClassKInf_pow (by norm_num), (ODE.isClassKInf_pow (by norm_num)).const_mul two_pos,
    ODE.isClassKInf_pow (by norm_num),
    fun x ↦ ⟨by dsimp only; rw [norm_euclid1_eq, sq_abs],
      by dsimp only; rw [norm_euclid1_eq, sq_abs]⟩,
    fun x ω ↦ ?_⟩
  rw [fderiv_coordSq_apply, nlPlant_def, nlFeedback_def]
  simp only [PiLp.add_apply, norm_euclid1_eq, sq_abs]
  have h1 : x 0 * Real.sin (x 0) ≤ (x 0) ^ 2 := by
    calc x 0 * Real.sin (x 0)
      _ ≤ |x 0 * Real.sin (x 0)| := le_abs_self _
      _ = |x 0| * |Real.sin (x 0)| := abs_mul _ _
      _ ≤ |x 0| * |x 0| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)
      _ = (x 0) ^ 2 := by rw [← sq, sq_abs]
  have h2 : 2 * x 0 * ω 0 ≤ (x 0) ^ 2 + (ω 0) ^ 2 := by
    nlinarith [sq_nonneg (x 0 - ω 0)]
  nlinarith

theorem isISSClosedLoop_nlPlant : IsISSClosedLoop nlPlant nlFeedback :=
  isISSClosedLoop_of_isISSLyapunov locallyLipschitzProd_nlPlant contDiff_nlFeedback
    isISSLyapunov_nlPlant

theorem isGASFeedback_nlPlant : IsGASFeedback nlPlant nlFeedback :=
  isGASFeedback_of_isISSClosedLoop contDiff_nlFeedback nlFeedback_zero isISSClosedLoop_nlPlant

/-- Joint intended-domain non-vacuity witness for `thm_main_result_case1` on the nonlinear
system `nlPlant` with nonzero initial state `X₀ ≠ 0`, nonzero approximation error `0 < ε`, and
uniform schedule `T i = i * (1 / 2)`. -/
theorem witness_thm_main_result_case1 :
    ∃ (βStar : ℝ → ℝ → ℝ) (αStar : ℝ → ℝ) (ε : ℝ) (X₀ : State 1)
      (X Z_hat : ℝ → State 1) (U : ℝ → Input 1),
      0 < ε ∧ X₀ ≠ 0 ∧
      IsCase1ClosedLoop (f := nlPlant) nlFeedback 1 (1 / 2) (fun i : ℕ ↦ (i : ℝ) * (1 / 2))
        (fun Xi V s ↦ samplingHorizonOp locallyLipschitzProd_nlPlant
          isStronglyForwardComplete_nlPlant isGASFeedback_nlPlant zero_lt_one
          (by norm_num : (0 : ℝ) < 1 / 2) Xi V s + euclid1 (ε / 2))
        X₀ (fun _ ↦ 0) X Z_hat U ∧
      ∀ t ≥ 0, ‖X t‖ + supNormOn U (t - 1) t ≤ βStar ‖X₀‖ t + αStar ε := by
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨βStar, αStar, hβStar, hαStar, hβ_ge, hεStar, hmain⟩ :=
    thm_main_result_case1 locallyLipschitzProd_nlPlant isStronglyForwardComplete_nlPlant
      isGASFeedback_nlPlant isISSClosedLoop_nlPlant zero_lt_one hh zero_lt_one
  let ε : ℝ := epsStarCase1 αStar hαStar 1 / 2
  have hε0 : 0 < ε := half_pos hεStar
  have hε_lt : ε < epsStarCase1 αStar hαStar 1 := half_lt_self hεStar
  have hrad_pos : 0 < initRegionRadius βStar hβStar hβ_ge αStar id 1 ε :=
    initRegionRadius_pos hβStar hβ_ge hαStar hε0.le hε_lt
  let X₀ : State 1 := euclid1 (initRegionRadius βStar hβStar hβ_ge αStar id 1 ε / 2)
  have hX₀_ne : X₀ ≠ 0 := by
    intro h0
    have := congrArg (fun z : State 1 ↦ z 0) h0
    dsimp only [X₀] at this
    rw [euclid1_apply, PiLp.zero_apply] at this
    linarith
  let T : ℕ → ℝ := fun i ↦ (i : ℝ) * (1 / 2)
  have hT : IsUniformSchedule T (1 / 2) := by
    rw [isUniformSchedule_iff]
    exact ⟨by simp [T], fun i ↦ by dsimp only [T]; push_cast; ring⟩
  let M_hat : State 1 → (ℝ → Input 1) → ℝ → State 1 := fun Xi V s ↦
    samplingHorizonOp locallyLipschitzProd_nlPlant isStronglyForwardComplete_nlPlant
      isGASFeedback_nlPlant zero_lt_one hh Xi V s + euclid1 (ε / 2)
  have hM_meas : ∀ (Xi : State 1) (V : ℝ → Input 1), IsValidInputHistory 1 V →
      MeasureTheory.AEStronglyMeasurable (M_hat Xi V)
        (MeasureTheory.volume.restrict (Set.Ico 0 (1 / 2))) := fun Xi V _ ↦ by
    have hc := (samplingHorizonOp_contDiffOn_one locallyLipschitzProd_nlPlant
      isStronglyForwardComplete_nlPlant isGASFeedback_nlPlant zero_lt_one hh Xi V).continuousOn
    exact ((hc.add continuousOn_const).mono Set.Ico_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ico
  have hM_bnd : ∀ (Xi : State 1) (V : ℝ → Input 1), IsValidInputHistory 1 V →
      ∃ M ≥ 0, ∀ s ∈ Set.Ico 0 (1 / 2), ‖M_hat Xi V s‖ ≤ M := fun Xi V _ ↦ by
    have hc := (samplingHorizonOp_contDiffOn_one locallyLipschitzProd_nlPlant
      isStronglyForwardComplete_nlPlant isGASFeedback_nlPlant zero_lt_one hh Xi V).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.add continuousOn_const)
    exact ⟨max M 0, le_max_right M 0, fun s hs ↦
      (hM s (Set.Ico_subset_Icc_self hs)).trans (le_max_left M 0)⟩
  have hU₀ : IsValidInputHistory 1 (fun _ : ℝ ↦ (0 : Input 1)) :=
    isValidInputHistory_of_continuousOn continuousOn_const
  obtain ⟨X, Z_hat, U, hcl⟩ := exists_case1ClosedLoop locallyLipschitzProd_nlPlant
    isStronglyForwardComplete_nlPlant contDiff_nlFeedback zero_lt_one hh hT M_hat hM_meas hM_bnd
    X₀ hU₀
  have hsup0 : supNormOn (fun _ : ℝ ↦ (0 : Input 1)) (-1) 0 = 0 :=
    le_antisymm (supNormOn_le (by norm_num) fun _ _ ↦ by simp) (supNormOn_nonneg _ (-1) 0)
  have hinit : ‖X₀‖ + supNormOn (fun _ : ℝ ↦ (0 : Input 1)) (-1) 0 ≤
      initRegionRadius βStar hβStar hβ_ge αStar id 1 ε := by
    rw [hsup0, add_zero]
    dsimp only [X₀]
    rw [norm_euclid1, abs_of_pos (half_pos hrad_pos)]
    linarith
  have happrox : ∀ i : ℕ, ‖X (T i)‖ ≤ 1 → (∀ θ ∈ Set.Ico (T i - 1) (T i), ‖U θ‖ ≤ 1) →
      ∀ s ∈ Set.Ico 0 (1 / 2), ‖M_hat (X (T i)) (causalHistory U (T i)) s -
        samplingHorizonOp locallyLipschitzProd_nlPlant isStronglyForwardComplete_nlPlant
          isGASFeedback_nlPlant zero_lt_one hh (X (T i)) (causalHistory U (T i)) s‖ ≤ ε := by
    intro _ _ _ s _
    dsimp only [M_hat]
    rw [add_sub_cancel_left, norm_euclid1, abs_of_pos (half_pos hε0)]
    linarith
  have hres := hmain hT hε0.le hε_lt hU₀ hcl hinit happrox
  refine ⟨βStar, αStar, ε, X₀, X, Z_hat, U, hε0, hX₀_ne, hcl, fun t ht ↦ ?_⟩
  simpa only [hsup0, add_zero] using hres t ht

/-- Joint intended-domain non-vacuity witness for `thm_main_result_case2` on `nlPlant` with
nonzero `X₀ ≠ 0`, `0 < ε`, and bounded schedule `T i = i * (1 / 2)`. -/
theorem witness_thm_main_result_case2 :
    ∃ (Cf Cκ : ℝ) (βStar : ℝ → ℝ → ℝ) (αStar : ℝ → ℝ) (ε : ℝ) (X₀ : State 1)
      (X Z_hat : ℝ → State 1) (U : ℝ → Input 1),
      0 < ε ∧ X₀ ≠ 0 ∧
      IsCase2ClosedLoop (f := nlPlant) nlFeedback 1 (fun i : ℕ ↦ (i : ℝ) * (1 / 2))
        (fun Xi V ↦ predictorOp locallyLipschitzProd_nlPlant
          isStronglyForwardComplete_nlPlant zero_lt_one Xi V 0 + euclid1 (ε / 2))
        X₀ (fun _ ↦ 0) X Z_hat U ∧
      ∀ t ≥ 0,
        ‖X t‖ + supNormOn U (t - 1) t ≤ βStar ‖X₀‖ t + αStar (case2Error (1 / 2) Cf Cκ ε) := by
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨Cf, Cκ, βStar, αStar, hβStar, hαStar, hβ_ge, _, _, hεStar, hmain⟩ :=
    thm_main_result_case2 locallyLipschitzProd_nlPlant isStronglyForwardComplete_nlPlant
      isGASFeedback_nlPlant isISSClosedLoop_nlPlant zero_lt_one hh zero_lt_one
  let ε : ℝ := epsStarCase2 αStar hαStar (1 / 2) Cf Cκ 1 / 2
  have hε0 : 0 < ε := half_pos hεStar
  have hε_lt : ε < epsStarCase2 αStar hαStar (1 / 2) Cf Cκ 1 := half_lt_self hεStar
  have hδ_lt : case2Error (1 / 2) Cf Cκ ε < classKInfInv αStar hαStar 1 := by
    rw [case2Error_def]
    have h1 := hε_lt
    rw [epsStarCase2_def] at h1
    exact (lt_div_iff₀ (flowLipConst_pos (1 / 2) Cf Cκ)).mp h1
  have hrad_pos : 0 < initRegionRadius βStar hβStar hβ_ge αStar (case2Error (1 / 2) Cf Cκ) 1 ε :=
    initRegionRadius_pos hβStar hβ_ge hαStar (case2Error_nonneg hε0.le) hδ_lt
  let X₀ : State 1 :=
    euclid1 (initRegionRadius βStar hβStar hβ_ge αStar (case2Error (1 / 2) Cf Cκ) 1 ε / 2)
  have hX₀_ne : X₀ ≠ 0 := by
    intro h0
    have := congrArg (fun z : State 1 ↦ z 0) h0
    dsimp only [X₀] at this
    rw [euclid1_apply, PiLp.zero_apply] at this
    linarith
  let T : ℕ → ℝ := fun i ↦ (i : ℝ) * (1 / 2)
  have hT : IsBoundedSchedule T (1 / 2) :=
    isBoundedSchedule_of_isUniformSchedule hh
      (isUniformSchedule_iff.mpr ⟨by simp [T], fun i ↦ by dsimp only [T]; push_cast; ring⟩)
  let P_hat_end : State 1 → (ℝ → Input 1) → State 1 := fun Xi V ↦
    predictorOp locallyLipschitzProd_nlPlant isStronglyForwardComplete_nlPlant zero_lt_one Xi V 0 +
      euclid1 (ε / 2)
  have hU₀ : IsValidInputHistory 1 (fun _ : ℝ ↦ (0 : Input 1)) :=
    isValidInputHistory_of_continuousOn continuousOn_const
  obtain ⟨X, Z_hat, U, hcl⟩ := exists_case2ClosedLoop locallyLipschitzProd_nlPlant
    isStronglyForwardComplete_nlPlant isGASFeedback_nlPlant zero_lt_one hh hT P_hat_end X₀ hU₀
  have hsup0 : supNormOn (fun _ : ℝ ↦ (0 : Input 1)) (-1) 0 = 0 :=
    le_antisymm (supNormOn_le (by norm_num) fun _ _ ↦ by simp) (supNormOn_nonneg _ (-1) 0)
  have hinit : ‖X₀‖ + supNormOn (fun _ : ℝ ↦ (0 : Input 1)) (-1) 0 ≤
      initRegionRadius βStar hβStar hβ_ge αStar (case2Error (1 / 2) Cf Cκ) 1 ε := by
    rw [hsup0, add_zero]
    dsimp only [X₀]
    rw [norm_euclid1, abs_of_pos (half_pos hrad_pos)]
    linarith
  have happrox : ∀ i : ℕ, ‖X (T i)‖ ≤ 1 → (∀ θ ∈ Set.Ico (T i - 1) (T i), ‖U θ‖ ≤ 1) →
      ‖P_hat_end (X (T i)) (causalHistory U (T i)) -
        predictorOp locallyLipschitzProd_nlPlant isStronglyForwardComplete_nlPlant
          zero_lt_one (X (T i)) (causalHistory U (T i)) 0‖ ≤ ε := by
    intro _ _ _
    dsimp only [P_hat_end]
    rw [add_sub_cancel_left, norm_euclid1, abs_of_pos (half_pos hε0)]
    linarith
  have hres := hmain hT hε0.le hε_lt hU₀ hcl hinit happrox
  refine ⟨Cf, Cκ, βStar, αStar, ε, X₀, X, Z_hat, U, hε0, hX₀_ne, hcl, fun t ht ↦ ?_⟩
  simpa only [hsup0, add_zero] using hres t ht

/-- Joint intended-domain witness instantiating DeepONet approximation (`case1_approx_of_deepONet`,
`case2_approx_of_deepONet`), DeepONet closed loops (`exists_case1ClosedLoop_of_deepONet`,
`exists_case2ClosedLoop_of_deepONet`), and transport ISS gains (`exists_transport_iss_gains`) on
`nlPlant`. -/
theorem witness_deepONet_and_transport_iss :
    (∃ (M_net : StateHistoryDeepONet 1 1 (-1) 0) (X Z_hat : ℝ → State 1) (U : ℝ → Input 1),
      (∀ s ∈ Set.Icc 0 (1 / 2 : ℝ), ‖M_net.evalHistory (euclid1 1) (fun _ ↦ 0) s -
        samplingHorizonOp locallyLipschitzProd_nlPlant isStronglyForwardComplete_nlPlant
          isGASFeedback_nlPlant zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
          (euclid1 1) (fun _ ↦ 0) s‖ < 1 / 4) ∧
      IsCase1ClosedLoop (f := nlPlant) nlFeedback 1 (1 / 2) (fun i : ℕ ↦ (i : ℝ) * (1 / 2))
        M_net.evalHistory (euclid1 1) (fun _ ↦ 0) X Z_hat U) ∧
    (∃ (P_net : StateHistoryDeepONet 1 1 (-1) 0) (X Z_hat : ℝ → State 1) (U : ℝ → Input 1),
      ‖P_net.evalHistory (euclid1 1) (fun _ ↦ 0) 0 -
        predictorOp locallyLipschitzProd_nlPlant isStronglyForwardComplete_nlPlant zero_lt_one
          (euclid1 1) (fun _ ↦ 0) 0‖ < 1 / 4 ∧
      IsCase2ClosedLoop (f := nlPlant) nlFeedback 1 (fun i : ℕ ↦ (i : ℝ) * (1 / 2))
        (fun Xi V ↦ P_net.evalHistory Xi V 0) (euclid1 1) (fun _ ↦ 0) X Z_hat U) ∧
    ∃ (βStar : ℝ → ℝ → ℝ) (αStar : ℝ → ℝ), ODE.IsClassKL βStar ∧ ODE.IsClassKInf αStar := by
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  let K : Set (State 1 × C(Set.Icc (-1 : ℝ) 0, Input 1)) := {(euclid1 1, 0)}
  have hK : IsCompact K := isCompact_singleton
  have hU₀ : IsValidInputHistory 1 (fun _ : ℝ ↦ (0 : Input 1)) :=
    isValidInputHistory_of_continuousOn continuousOn_const
  let T : ℕ → ℝ := fun i ↦ (i : ℝ) * (1 / 2)
  have hTu : IsUniformSchedule T (1 / 2) :=
    isUniformSchedule_iff.mpr ⟨by simp [T], fun i ↦ by dsimp only [T]; push_cast; ring⟩
  have hTb : IsBoundedSchedule T (1 / 2) := isBoundedSchedule_of_isUniformSchedule hh hTu
  have hext0 : extendOnIcc (0 : C(Set.Icc (-1 : ℝ) 0, Input 1)) = fun _ ↦ 0 := by
    funext θ
    have hle := norm_extendOnIcc_le (0 : C(Set.Icc (-1 : ℝ) 0, Input 1)) θ
    rw [norm_zero] at hle
    exact norm_le_zero_iff.mp hle
  obtain ⟨M_net, hM⟩ := case1_approx_of_deepONet locallyLipschitzProd_nlPlant
    isStronglyForwardComplete_nlPlant isGASFeedback_nlPlant zero_lt_one hh
    (by norm_num : (0 : ℝ) < 1 / 4) hK
  obtain ⟨X₁, Z₁, U₁, hcl₁⟩ := exists_case1ClosedLoop_of_deepONet locallyLipschitzProd_nlPlant
    isStronglyForwardComplete_nlPlant contDiff_nlFeedback zero_lt_one hh hTu M_net (euclid1 1) hU₀
  obtain ⟨P_net, hP⟩ := case2_approx_of_deepONet locallyLipschitzProd_nlPlant
    isStronglyForwardComplete_nlPlant zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hK
  obtain ⟨X₂, Z₂, U₂, hcl₂⟩ := exists_case2ClosedLoop_of_deepONet locallyLipschitzProd_nlPlant
    isStronglyForwardComplete_nlPlant isGASFeedback_nlPlant zero_lt_one hh hTb P_net (euclid1 1) hU₀
  obtain ⟨βStar, αStar, hβ, hα, _⟩ := exists_transport_iss_gains locallyLipschitzProd_nlPlant
    isStronglyForwardComplete_nlPlant contDiff_nlFeedback nlFeedback_zero
    isISSClosedLoop_nlPlant zero_lt_one zero_lt_one le_rfl
  refine ⟨⟨M_net, X₁, Z₁, U₁, fun s hs ↦ ?_, hcl₁⟩, ⟨P_net, X₂, Z₂, U₂, ?_, hcl₂⟩,
    ⟨βStar, αStar, hβ, hα⟩⟩
  · simpa only [hext0] using hM (euclid1 1, 0) (Set.mem_singleton _) s hs
  · simpa only [hext0] using hP (euclid1 1, 0) (Set.mem_singleton _)

end NonVacuityWitness

/-! ### 3. Erratum 1: Omission of $\kappa(0) = 0$ in `assumption:gas` -/

section Erratum1GasOrigin

/-- Plant `f₁(x, u) = -x + u^2 - u` satisfying Assumptions 1–4 without `κ 0 = 0` when `κ₁ ≡ 1`. -/
@[expose] def err1Plant (x : State 1) (u : Input 1) : State 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ -x 0 + (u 0) ^ 2 - u 0)

/-- Defining formula for `err1Plant`. -/
theorem err1Plant_def (x : State 1) (u : Input 1) :
    err1Plant x u = WithLp.toLp 2 (fun _ : Fin 1 ↦ -x 0 + (u 0) ^ 2 - u 0) := rfl

/-- Constant feedback `κ₁(x) = 1`, which achieves delay-free GAS at `0` for `err1Plant` despite
`κ₁ 0 ≠ 0`. -/
@[expose] def err1Feedback (_ : State 1) : Input 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)

/-- Defining formula for `err1Feedback`. -/
theorem err1Feedback_def (x : State 1) :
    err1Feedback x = WithLp.toLp 2 (fun _ : Fin 1 ↦ 1) := rfl

theorem err1Feedback_zero_ne : err1Feedback 0 ≠ 0 := by
  intro h
  have := congrArg (fun z : Input 1 ↦ z 0) h
  rw [err1Feedback_def] at this
  norm_num at this

theorem locallyLipschitzProd_err1Plant : LocallyLipschitzProd err1Plant := by
  intro _ 𝒰 _ h𝒰
  obtain ⟨M, hM⟩ := h𝒰.exists_bound_of_continuousOn continuousOn_id
  let C : ℝ := max 1 (2 * max M 0 + 1)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x₁ _ x₂ _ u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  rw [err1Plant_def, err1Plant_def, norm_euclid1_eq]
  simp only [PiLp.sub_apply, norm_euclid1_eq]
  have hu1_bnd : |u₁ 0| ≤ max M 0 :=
    (norm_euclid1_eq u₁ ▸ (hM u₁ hu₁)).trans (le_max_left M 0)
  have hu2_bnd : |u₂ 0| ≤ max M 0 :=
    (norm_euclid1_eq u₂ ▸ (hM u₂ hu₂)).trans (le_max_left M 0)
  have heq : (-x₁ 0 + (u₁ 0) ^ 2 - u₁ 0) - (-x₂ 0 + (u₂ 0) ^ 2 - u₂ 0) =
      -(x₁ 0 - x₂ 0) + (u₁ 0 + u₂ 0 - 1) * (u₁ 0 - u₂ 0) := by ring
  rw [heq]
  have htr : |-(x₁ 0 - x₂ 0) + (u₁ 0 + u₂ 0 - 1) * (u₁ 0 - u₂ 0)| ≤
      |x₁ 0 - x₂ 0| + |u₁ 0 + u₂ 0 - 1| * |u₁ 0 - u₂ 0| := by
    calc |-(x₁ 0 - x₂ 0) + (u₁ 0 + u₂ 0 - 1) * (u₁ 0 - u₂ 0)|
      _ ≤ |-(x₁ 0 - x₂ 0)| + |(u₁ 0 + u₂ 0 - 1) * (u₁ 0 - u₂ 0)| := abs_add_le _ _
      _ = |x₁ 0 - x₂ 0| + |u₁ 0 + u₂ 0 - 1| * |u₁ 0 - u₂ 0| := by rw [abs_neg, abs_mul]
  have hcoef : |u₁ 0 + u₂ 0 - 1| ≤ 2 * max M 0 + 1 := by
    calc |u₁ 0 + u₂ 0 - 1|
      _ ≤ |u₁ 0 + u₂ 0| + |(-1 : ℝ)| := by
          simpa only [sub_eq_add_neg] using abs_add_le (u₁ 0 + u₂ 0) (-1)
      _ ≤ (|u₁ 0| + |u₂ 0|) + 1 := by
          have := abs_add_le (u₁ 0) (u₂ 0); norm_num at this ⊢; linarith
      _ ≤ 2 * max M 0 + 1 := by linarith
  have h1 : |x₁ 0 - x₂ 0| ≤ C * |x₁ 0 - x₂ 0| :=
    le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)
  have h2 : |u₁ 0 + u₂ 0 - 1| * |u₁ 0 - u₂ 0| ≤ C * |u₁ 0 - u₂ 0| :=
    mul_le_mul_of_nonneg_right (hcoef.trans (le_max_right _ _)) (abs_nonneg _)
  linarith

theorem isStronglyForwardComplete_err1Plant : IsStronglyForwardComplete err1Plant := by
  let α₃ : ℝ → ℝ := fun r ↦ 2 * r ^ 2 + 2 * r ^ 4
  have hα₃ : ODE.IsClassKInf α₃ :=
    ((ODE.isClassKInf_pow (by norm_num)).const_mul two_pos).add
      ((ODE.isClassKInf_pow (by norm_num)).const_mul two_pos)
  refine ⟨fun x ↦ (x 0) ^ 2, fun r ↦ r ^ 2, fun r ↦ r ^ 2, α₃, 1,
    contDiff_coordSq, ODE.isClassKInf_pow (by norm_num),
    ODE.isClassKInf_pow (by norm_num), hα₃, zero_lt_one,
    fun x ↦ ⟨by dsimp only; rw [norm_euclid1_eq, sq_abs],
      by dsimp only; rw [norm_euclid1_eq, sq_abs]⟩,
    fun x ω ↦ ?_⟩
  rw [fderiv_coordSq_apply, err1Plant_def]
  simp only [norm_euclid1_eq, sq_abs, one_mul, α₃]
  have hy1 : 2 * x 0 * ((ω 0) ^ 2 - ω 0) ≤ (x 0) ^ 2 + ((ω 0) ^ 2 - ω 0) ^ 2 := by
    nlinarith [sq_nonneg (x 0 - ((ω 0) ^ 2 - ω 0))]
  have hy2 : ((ω 0) ^ 2 - ω 0) ^ 2 ≤ 2 * (ω 0) ^ 2 + 2 * (ω 0) ^ 4 := by
    nlinarith [sq_nonneg ((ω 0) ^ 2 + ω 0)]
  have hpow4 : |ω 0| ^ 4 = (ω 0) ^ 4 := by
    have : |ω 0| ^ 4 = (|ω 0| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]; ring
  rw [hpow4]
  nlinarith

theorem isISSLyapunov_err1Plant : IsISSLyapunov err1Plant err1Feedback := by
  let α₄ : ℝ → ℝ := fun r ↦ 2 * r ^ 2 + 2 * r ^ 4
  have hα₄ : ODE.IsClassKInf α₄ :=
    ((ODE.isClassKInf_pow (by norm_num)).const_mul two_pos).add
      ((ODE.isClassKInf_pow (by norm_num)).const_mul two_pos)
  refine ⟨fun x ↦ (x 0) ^ 2, fun r ↦ r ^ 2, fun r ↦ r ^ 2, fun r ↦ r ^ 2, α₄,
    contDiff_coordSq, ODE.isClassKInf_pow (by norm_num), ODE.isClassKInf_pow (by norm_num),
    ODE.isClassKInf_pow (by norm_num), hα₄,
    fun x ↦ ⟨by dsimp only; rw [norm_euclid1_eq, sq_abs],
      by dsimp only; rw [norm_euclid1_eq, sq_abs]⟩,
    fun x ω ↦ ?_⟩
  rw [fderiv_coordSq_apply, err1Plant_def, err1Feedback_def]
  simp only [PiLp.add_apply, norm_euclid1_eq, sq_abs, α₄]
  have hy1 : 2 * x 0 * (ω 0 + (ω 0) ^ 2) ≤ (x 0) ^ 2 + (ω 0 + (ω 0) ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (x 0 - (ω 0 + (ω 0) ^ 2))]
  have hy2 : (ω 0 + (ω 0) ^ 2) ^ 2 ≤ 2 * (ω 0) ^ 2 + 2 * (ω 0) ^ 4 := by
    nlinarith [sq_nonneg ((ω 0) ^ 2 - ω 0)]
  have hpow4 : |ω 0| ^ 4 = (ω 0) ^ 4 := by
    have : |ω 0| ^ 4 = (|ω 0| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]; ring
  rw [hpow4]
  nlinarith

theorem isISSClosedLoop_err1Plant : IsISSClosedLoop err1Plant err1Feedback :=
  isISSClosedLoop_of_isISSLyapunov locallyLipschitzProd_err1Plant contDiff_const
    isISSLyapunov_err1Plant

/-- Delay-free GAS at the origin holds for `(err1Plant, err1Feedback)` without requiring
`err1Feedback 0 = 0`. -/
theorem err1_delayFree_gas :
    ContDiff ℝ 1 err1Feedback ∧ ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      ∀ (X : ℝ → State 1) (T : ℝ), 0 ≤ T → ContinuousOn X (Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, X t = X 0 + ∫ s in (0 : ℝ)..t, err1Plant (X s) (err1Feedback (X s))) →
        ∀ t ∈ Set.Icc 0 T, ‖X t‖ ≤ β ‖X 0‖ t := by
  obtain ⟨β, γ, hβ, hγ, hbound⟩ := isISSClosedLoop_err1Plant
  refine ⟨contDiff_const, β, hβ, fun X T hT hX hsol t ht ↦ ?_⟩
  have hsup0 : supNormOn (fun _ : ℝ ↦ (0 : Input 1)) 0 t = 0 :=
    le_antisymm (supNormOn_le ht.1 fun _ _ ↦ by simp) (supNormOn_nonneg _ 0 t)
  have hres := hbound X (fun _ ↦ 0) T 0 hT le_rfl hX aestronglyMeasurable_const
    (by simp) (fun s hs ↦ by simpa only [add_zero] using hsol s hs) t ht
  rwa [hsup0, hγ.isClassK.map_zero, add_zero] at hres

/-- **Erratum 1 Disproof (Eq. (29))**: without `κ 0 = 0`, the standing
assumptions hold for `(err1Plant, err1Feedback)`, yet at `(X, U) = (0, 0)`,
`‖X 0‖ + ‖w[0]‖_{L^∞[0, 1]} = 1 > 0 = α₆ (‖X 0‖ + ‖u[0]‖_{L^∞[0, 1]})`. -/
theorem err1_counterexample_eq_wu :
    err1Feedback 0 ≠ 0 ∧
    (∃ (X : ℝ → State 1) (U : ℝ → Input 1),
      ContinuousOn X (Set.Icc 0 1) ∧
      MeasureTheory.AEStronglyMeasurable U (MeasureTheory.volume.restrict (Set.Icc (-1) 0)) ∧
      (∀ θ ∈ Set.Icc (-1) 0, ‖U θ‖ ≤ (0 : ℝ)) ∧
      (∀ s ∈ Set.Icc 0 1, X s = X 0 + ∫ q in (0 : ℝ)..s, err1Plant (X q) (U (q - 1))) ∧
      ∀ α₆ : ℝ → ℝ, ODE.IsClassKInf α₆ →
        α₆ (‖X 0‖ + supNormOn U (-1) 0) <
          ‖X 0‖ + supNormOn (fun x ↦ transportState err1Feedback 1 X U x 0) 0 1) := by
  refine ⟨err1Feedback_zero_ne, fun _ ↦ 0, fun _ ↦ 0, continuousOn_const,
    aestronglyMeasurable_const, fun _ _ ↦ by simp, fun s _ ↦ ?_, fun α₆ hα₆ ↦ ?_⟩
  · have hz : err1Plant (0 : State 1) (0 : Input 1) = (0 : State 1) := by
      ext i; simp [err1Plant_def]
    simp [hz]
  · have hsupU : supNormOn (fun _ : ℝ ↦ (0 : Input 1)) (-1) 0 = 0 :=
      le_antisymm (supNormOn_le (by norm_num) fun _ _ ↦ by simp) (supNormOn_nonneg _ (-1) 0)
    have hsupw : 1 ≤ supNormOn (fun x ↦ transportState err1Feedback 1 (fun _ ↦ 0) (fun _ ↦ 0) x 0)
        0 1 := by
      have hbdd : BddAbove ((fun x ↦ ‖transportState err1Feedback 1 (fun _ ↦ 0) (fun _ ↦ 0) x 0‖) ''
          Set.Icc 0 1) := by
        refine ⟨1, Set.forall_mem_image.mpr fun x _ ↦ ?_⟩
        rw [transportState_apply, err1Feedback_def, zero_sub, norm_neg, norm_euclid1_eq]
        norm_num
      have h1 := norm_le_supNormOn hbdd (left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
      have h0 : ‖transportState err1Feedback 1 (fun _ ↦ 0) (fun _ ↦ 0) 0 0‖ = 1 := by
        rw [transportState_apply, err1Feedback_def, zero_sub, norm_neg, norm_euclid1_eq]
        norm_num
      linarith
    simp only [norm_zero, hsupU, add_zero, zero_add, hα₆.isClassK.map_zero]
    linarith

/-- **Erratum 1 Disproof (Eq. (33), Theorem 1)**: `(err1Plant, err1Feedback)` admits an exact
closed-loop trajectory `(X, Z_hat, U)` (`X ≡ 0`, `Z_hat ≡ 0`, `U θ = 0` for `θ < 0` and
`U s = 1` for `s ≥ 0`) with zero predictor approximation error (`ε = 0`) satisfying both
`IsCase1ClosedLoop` and `IsCase2ClosedLoop` yet violating Theorem 1's state-input bound at `t = 1`
for every `βStar ∈ \mathcal{KL}` and `αStar ∈ \mathcal{K}_\infty`. -/
theorem err1_counterexample_main_result :
    ∃ (X Z_hat : ℝ → State 1) (U : ℝ → Input 1) (T : ℕ → ℝ),
      IsUniformSchedule T 1 ∧
      IsCase1ClosedLoop (f := err1Plant) err1Feedback 1 1 T
        (fun Xi V _ ↦ predictorOp locallyLipschitzProd_err1Plant
          isStronglyForwardComplete_err1Plant zero_lt_one Xi V 0)
        0 (fun _ ↦ 0) X Z_hat U ∧
      IsCase2ClosedLoop (f := err1Plant) err1Feedback 1 T
        (fun Xi V ↦ predictorOp locallyLipschitzProd_err1Plant
          isStronglyForwardComplete_err1Plant zero_lt_one Xi V 0)
        0 (fun _ ↦ 0) X Z_hat U ∧
      ∀ (βStar : ℝ → ℝ → ℝ) (αStar : ℝ → ℝ),
        ODE.IsClassKL βStar → ODE.IsClassKInf αStar →
        βStar (‖X 0‖ + supNormOn (fun _ : ℝ ↦ (0 : Input 1)) (-1) 0) 1 + αStar 0 <
          ‖X 1‖ + supNormOn U (1 - 1) 1 := by
  classical
  let X : ℝ → State 1 := fun _ ↦ 0
  let Z_hat : ℝ → State 1 := fun _ ↦ 0
  let U : ℝ → Input 1 := fun s ↦ if s < 0 then 0 else euclid1 1
  let T : ℕ → ℝ := fun i ↦ (i : ℝ)
  have hTu : IsUniformSchedule T 1 :=
    isUniformSchedule_iff.mpr ⟨by simp [T], fun i ↦ by dsimp only [T]; push_cast; ring⟩
  have hU_meas : ∀ b ≥ 0,
      MeasureTheory.AEStronglyMeasurable U (MeasureTheory.volume.restrict (Set.Icc (-1) b)) := by
    intro b _
    have hpw : U = Set.piecewise (Set.Iio (0 : ℝ)) (fun _ ↦ (0 : Input 1))
        (fun _ ↦ euclid1 1) := by ext s i; rfl
    rw [hpw]
    exact MeasureTheory.AEStronglyMeasurable.piecewise measurableSet_Iio.nullMeasurableSet
      aestronglyMeasurable_const aestronglyMeasurable_const
  have hU_bnd : ∀ b ≥ 0, ∃ M ≥ 0, ∀ t ∈ Set.Icc (-1) b, ‖U t‖ ≤ M := by
    intro b _
    refine ⟨1, zero_le_one, fun t _ ↦ ?_⟩
    dsimp only [U]; split_ifs
    · simp
    · rw [norm_euclid1]; norm_num
  have hf_U : ∀ τ : ℝ, err1Plant 0 (U (τ - 1)) = 0 := by
    intro τ; ext i; dsimp only [U]
    split_ifs <;> simp [err1Plant_def]
  have hP0_zero : ∀ i : ℕ, predictorOp locallyLipschitzProd_err1Plant
      isStronglyForwardComplete_err1Plant zero_lt_one (X (T i)) (causalHistory U (T i)) 0 = 0 := by
    intro i
    have hTi_nn : 0 ≤ T i := Nat.cast_nonneg i
    have hV : IsValidInputHistory 1 (causalHistory U (T i)) :=
      isValidInputHistory_causalHistory hTi_nn zero_le_one (hU_meas (T i) hTi_nn) fun θ _ ↦ by
        dsimp only [U]; split_ifs
        · simp
        · rw [norm_euclid1]; norm_num
    have hzero_sol : ∀ s ∈ Set.Icc (-1 : ℝ) 0, (0 : State 1) = X (T i) +
        ∫ θ in (-1 : ℝ)..s, err1Plant 0 (causalHistory U (T i) θ) := by
      intro s _
      have hint : ∀ θ : ℝ, err1Plant 0 (causalHistory U (T i) θ) = 0 := by
        intro θ; rcases lt_or_ge θ 0 with hneg | hnn
        · rw [causalHistory_apply_of_neg U (T i) hneg]
          dsimp only [U]; split_ifs <;> (ext j; simp [err1Plant_def])
        · rw [causalHistory_apply_of_nonneg U (T i) hnn]
          ext j; simp [err1Plant_def]
      dsimp only [X]; simp [hint]
    exact (predictorOp_unique locallyLipschitzProd_err1Plant
      isStronglyForwardComplete_err1Plant zero_lt_one (X (T i)) hV continuousOn_const hzero_sol
      (right_mem_Icc.mpr (by norm_num))).symm
  have hU_ctrl : ∀ s ≥ (0 : ℝ), U s = err1Feedback 0 := by
    intro s hs; dsimp only [U]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs)]; ext j; simp [err1Feedback_def]
  have hcl1 : IsCase1ClosedLoop (f := err1Plant) err1Feedback 1 1 T
      (fun Xi V _ ↦ predictorOp locallyLipschitzProd_err1Plant
        isStronglyForwardComplete_err1Plant zero_lt_one Xi V 0)
      0 (fun _ ↦ 0) X Z_hat U := by
    rw [isCase1ClosedLoop_iff]
    refine ⟨continuousOn_const, rfl,
      fun θ hθ ↦ by dsimp only [U]; exact ite_eq_left_iff.mpr fun h ↦ absurd hθ h,
      hU_meas, hU_bnd,
      fun i s _ ↦ (hP0_zero i).symm,
      fun i s hs ↦ hU_ctrl (T i + s) (add_nonneg (Nat.cast_nonneg i) hs.1),
      fun t _ ↦ by dsimp only [X]; simp [hf_U]⟩
  have hcl2 : IsCase2ClosedLoop (f := err1Plant) err1Feedback 1 T
      (fun Xi V ↦ predictorOp locallyLipschitzProd_err1Plant
        isStronglyForwardComplete_err1Plant zero_lt_one Xi V 0)
      0 (fun _ ↦ 0) X Z_hat U := by
    rw [isCase2ClosedLoop_iff]
    refine ⟨continuousOn_const, rfl,
      fun θ hθ ↦ by dsimp only [U]; exact ite_eq_left_iff.mpr fun h ↦ absurd hθ h,
      hU_meas, hU_bnd,
      fun _ ↦ continuousOn_const,
      fun i ↦ (hP0_zero i).symm,
      fun i s _ ↦ ?_,
      fun i s hs ↦ hU_ctrl s ((Nat.cast_nonneg i).trans hs.1),
      fun t _ ↦ by dsimp only [X]; simp [hf_U]⟩
    have hf0 : err1Plant 0 (err1Feedback 0) = 0 := by
      ext j; simp [err1Plant_def, err1Feedback_def]
    dsimp only [Z_hat]; simp [hf0]
  refine ⟨X, Z_hat, U, T, hTu, hcl1, hcl2, fun βStar αStar hβStar hαStar ↦ ?_⟩
  have hsup0 : supNormOn (fun _ : ℝ ↦ (0 : Input 1)) (-1) 0 = 0 :=
    le_antisymm (supNormOn_le (by norm_num) fun _ _ ↦ by simp) (supNormOn_nonneg _ (-1) 0)
  have hsup1 : 1 ≤ supNormOn U (1 - 1) 1 := by
    rw [sub_self]
    obtain ⟨M, _, hMb⟩ := hU_bnd 1 zero_le_one
    have hbdd : BddAbove ((fun s ↦ ‖U s‖) '' Set.Icc 0 1) :=
      bddAbove_norm_image_Icc_of_le fun s hs ↦ hMb s ⟨by linarith [hs.1], hs.2⟩
    have h1 := norm_le_supNormOn hbdd (left_mem_Icc.mpr zero_le_one)
    dsimp only [U] at h1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr le_rfl), norm_euclid1] at h1
    norm_num at h1; exact h1
  dsimp only [X]
  rw [norm_zero, hsup0, add_zero, zero_add, hβStar.map_zero_left zero_le_one,
    hαStar.isClassK.map_zero, add_zero]
  linarith

end Erratum1GasOrigin

/-! ### 4. Erratum 2: Omission of Trajectory Containment in Lemma 1 (`lemma:operator-continuity`) -/

section Erratum2TrajectoryContainment

/-- Plant `f₂(x, u) = -x + 2u + 100 * max (x - 1) 0` satisfying Assumptions 1–4 globally and
`IsLipschitzOnProd` with `Cf = 2` on `closedBall 0 1 × closedBall 0 1`. -/
@[expose] def err2Plant (x : State 1) (u : Input 1) : State 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ -x 0 + 2 * u 0 + 100 * max (x 0 - 1) 0)

/-- Defining formula for `err2Plant`. -/
theorem err2Plant_def (x : State 1) (u : Input 1) :
    err2Plant x u = WithLp.toLp 2 (fun _ : Fin 1 ↦ -x 0 + 2 * u 0 + 100 * max (x 0 - 1) 0) := rfl

/-- Stabilizing linear feedback `κ₂(x) = -51 * x` for `err2Plant`. -/
@[expose] def err2Feedback (x : State 1) : Input 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ -51 * x 0)

/-- Defining formula for `err2Feedback`. -/
theorem err2Feedback_def (x : State 1) :
    err2Feedback x = WithLp.toLp 2 (fun _ : Fin 1 ↦ -51 * x 0) := rfl

private lemma abs_max_sub_one_sub_le (a b : ℝ) :
    |max (a - 1) 0 - max (b - 1) 0| ≤ |a - b| := by
  have h1 := abs_max_sub_max_le_max (a - 1) 0 (b - 1) 0
  have h2 : |(a - 1) - (b - 1)| = |a - b| := by congr 1; ring
  rw [h2, sub_self, abs_zero, max_eq_left (abs_nonneg (a - b))] at h1
  exact h1

theorem locallyLipschitzProd_err2Plant : LocallyLipschitzProd err2Plant := by
  intro _ _ _ _
  refine ⟨101, by norm_num, by norm_num, fun x₁ _ x₂ _ u₁ _ u₂ _ ↦ ?_⟩
  rw [err2Plant_def, err2Plant_def, norm_euclid1_eq]
  simp only [PiLp.sub_apply, norm_euclid1_eq]
  have heq : (-x₁ 0 + 2 * u₁ 0 + 100 * max (x₁ 0 - 1) 0) -
      (-x₂ 0 + 2 * u₂ 0 + 100 * max (x₂ 0 - 1) 0) =
      (-(x₁ 0 - x₂ 0) + 100 * (max (x₁ 0 - 1) 0 - max (x₂ 0 - 1) 0)) + 2 * (u₁ 0 - u₂ 0) := by ring
  rw [heq]
  have hm := abs_max_sub_one_sub_le (x₁ 0) (x₂ 0)
  have ht1 := abs_add_le (-(x₁ 0 - x₂ 0) + 100 * (max (x₁ 0 - 1) 0 - max (x₂ 0 - 1) 0))
    (2 * (u₁ 0 - u₂ 0))
  have ht2 := abs_add_le (-(x₁ 0 - x₂ 0)) (100 * (max (x₁ 0 - 1) 0 - max (x₂ 0 - 1) 0))
  rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)] at ht2
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht1
  linarith [abs_nonneg (x₁ 0 - x₂ 0), abs_nonneg (u₁ 0 - u₂ 0)]

theorem isStronglyForwardComplete_err2Plant : IsStronglyForwardComplete err2Plant := by
  refine ⟨fun x ↦ (x 0) ^ 2, fun r ↦ r ^ 2, fun r ↦ r ^ 2, fun r ↦ 4 * r ^ 2, 200,
    contDiff_coordSq, ODE.isClassKInf_pow (by norm_num),
    ODE.isClassKInf_pow (by norm_num), (ODE.isClassKInf_pow (by norm_num)).const_mul (by norm_num),
    by norm_num,
    fun x ↦ ⟨by dsimp only; rw [norm_euclid1_eq, sq_abs],
      by dsimp only; rw [norm_euclid1_eq, sq_abs]⟩,
    fun x ω ↦ ?_⟩
  rw [fderiv_coordSq_apply, err2Plant_def]
  simp only [norm_euclid1_eq, sq_abs]
  have hmax : x 0 * max (x 0 - 1) 0 ≤ (x 0) ^ 2 := by
    rcases le_total (x 0 - 1) 0 with hle | hge
    · rw [max_eq_right hle, mul_zero]; positivity
    · rw [max_eq_left hge]; nlinarith
  have hy : 4 * x 0 * ω 0 ≤ (x 0) ^ 2 + 4 * (ω 0) ^ 2 := by
    nlinarith [sq_nonneg (x 0 - 2 * ω 0)]
  nlinarith

theorem contDiff_err2Feedback : ContDiff ℝ 1 err2Feedback :=
  contDiff_euclid1 (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)

theorem err2Feedback_zero : err2Feedback 0 = 0 := by
  ext i; simp [err2Feedback_def]

theorem isISSLyapunov_err2Plant : IsISSLyapunov err2Plant err2Feedback := by
  refine ⟨fun x ↦ (x 0) ^ 2, fun r ↦ r ^ 2, fun r ↦ r ^ 2, fun r ↦ r ^ 2, fun r ↦ 4 * r ^ 2,
    contDiff_coordSq, ODE.isClassKInf_pow (by norm_num),
    ODE.isClassKInf_pow (by norm_num), ODE.isClassKInf_pow (by norm_num),
    (ODE.isClassKInf_pow (by norm_num)).const_mul (by norm_num),
    fun x ↦ ⟨by dsimp only; rw [norm_euclid1_eq, sq_abs],
      by dsimp only; rw [norm_euclid1_eq, sq_abs]⟩,
    fun x ω ↦ ?_⟩
  rw [fderiv_coordSq_apply, err2Plant_def, err2Feedback_def]
  simp only [PiLp.add_apply, norm_euclid1_eq, sq_abs]
  have hmax : x 0 * max (x 0 - 1) 0 ≤ (x 0) ^ 2 := by
    rcases le_total (x 0 - 1) 0 with hle | hge
    · rw [max_eq_right hle, mul_zero]; positivity
    · rw [max_eq_left hge]; nlinarith
  have hy : 4 * x 0 * ω 0 ≤ (x 0) ^ 2 + 4 * (ω 0) ^ 2 := by
    nlinarith [sq_nonneg (x 0 - 2 * ω 0)]
  nlinarith

theorem isISSClosedLoop_err2Plant : IsISSClosedLoop err2Plant err2Feedback :=
  isISSClosedLoop_of_isISSLyapunov locallyLipschitzProd_err2Plant contDiff_err2Feedback
    isISSLyapunov_err2Plant

theorem isGASFeedback_err2Plant : IsGASFeedback err2Plant err2Feedback :=
  isGASFeedback_of_isISSClosedLoop contDiff_err2Feedback err2Feedback_zero isISSClosedLoop_err2Plant

theorem isLipschitzOnProd_err2Plant_unitBall :
    IsLipschitzOnProd err2Plant (Metric.closedBall 0 1) (Metric.closedBall 0 1) 2 := by
  rw [isLipschitzOnProd_iff]
  refine ⟨two_pos, fun x₁ hx₁ x₂ hx₂ u₁ _ u₂ _ ↦ ?_⟩
  have hx1_le : x₁ 0 ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_euclid1_eq] at hx₁
    exact (le_abs_self _).trans hx₁
  have hx2_le : x₂ 0 ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_euclid1_eq] at hx₂
    exact (le_abs_self _).trans hx₂
  rw [err2Plant_def, err2Plant_def, norm_euclid1_eq]
  simp only [PiLp.sub_apply, norm_euclid1_eq,
    max_eq_right (sub_nonpos.mpr hx1_le), max_eq_right (sub_nonpos.mpr hx2_le), mul_zero, add_zero]
  have heq : (-x₁ 0 + 2 * u₁ 0) - (-x₂ 0 + 2 * u₂ 0) = -(x₁ 0 - x₂ 0) + 2 * (u₁ 0 - u₂ 0) := by
    ring
  rw [heq]
  have ht := abs_add_le (-(x₁ 0 - x₂ 0)) (2 * (u₁ 0 - u₂ 0))
  have h2 : |2 * (u₁ 0 - u₂ 0)| = 2 * |u₁ 0 - u₂ 0| := by
    rw [abs_mul, abs_of_pos two_pos]
  rw [abs_neg, h2] at ht
  linarith [abs_nonneg (x₁ 0 - x₂ 0)]

/-- **Erratum 2 Disproof**: `(err2Plant, err2Feedback)`
satisfies Assumptions 1–4 and `IsLipschitzOnProd` with `Cf = 2` on
`closedBall 0 1 × closedBall 0 1`, yet for `X₁ = X₂ = 1 ∈ closedBall 0 1` and constant `C^1`
inputs `U₁ ≡ 1`, `U₂ ≡ 1/2` in `closedBall 0 1`, the predictor difference exceeds
`predictorLipConst 1 2 * (‖X₁ - X₂‖ + supNormOn (U₁ - U₂) (-1) 0)` because `predictorOp` for
`(X₁, U₁)` exits `closedBall 0 1`. -/
theorem err2_counterexample_lemma1 :
    let 𝒳 := Metric.closedBall (0 : State 1) 1
    let 𝒰 := Metric.closedBall (0 : Input 1) 1
    let X₁ : State 1 := euclid1 1
    let X₂ : State 1 := euclid1 1
    let U₁ : ℝ → Input 1 := fun _ ↦ euclid1 1
    let U₂ : ℝ → Input 1 := fun _ ↦ euclid1 (1 / 2)
    IsLipschitzOnProd err2Plant 𝒳 𝒰 2 ∧
    X₁ ∈ 𝒳 ∧ X₂ ∈ 𝒳 ∧
    ContDiff ℝ 1 U₁ ∧ ContDiff ℝ 1 U₂ ∧
    (∀ θ ∈ Set.Icc (-1 : ℝ) 0, U₁ θ ∈ 𝒰 ∧ U₂ θ ∈ 𝒰) ∧
    predictorLipConst 1 2 * (‖X₁ - X₂‖ + supNormOn (fun θ ↦ U₁ θ - U₂ θ) (-1) 0) <
      supNormOn (fun s ↦
        predictorOp locallyLipschitzProd_err2Plant isStronglyForwardComplete_err2Plant
          zero_lt_one X₁ U₁ s -
        predictorOp locallyLipschitzProd_err2Plant isStronglyForwardComplete_err2Plant
          zero_lt_one X₂ U₂ s) (-1) 0 := by
  intro 𝒳 𝒰 X₁ X₂ U₁ U₂
  have hX₁_mem : X₁ ∈ 𝒳 := by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [X₁]; rw [norm_euclid1]; norm_num
  have hU_mem : ∀ θ ∈ Set.Icc (-1 : ℝ) 0, U₁ θ ∈ 𝒰 ∧ U₂ θ ∈ 𝒰 := fun _ _ ↦ by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [U₁]; rw [norm_euclid1]; norm_num
    · rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [U₂]; rw [norm_euclid1]; norm_num
  refine ⟨isLipschitzOnProd_err2Plant_unitBall, hX₁_mem, hX₁_mem, contDiff_const, contDiff_const,
    hU_mem, ?_⟩
  let p₁ : ℝ → State 1 := fun s ↦ euclid1 ((98 / 99 : ℝ) + (1 / 99 : ℝ) * Real.exp (99 * (s + 1)))
  let p₂ : ℝ → State 1 := fun _ ↦ euclid1 1
  have hp₁_cont : ContinuousOn p₁ (Set.Icc (-1 : ℝ) 0) := by
    have hc : Continuous (fun s : ℝ ↦ (98 / 99 : ℝ) + (1 / 99 : ℝ) * Real.exp (99 * (s + 1))) :=
      by fun_prop
    exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ hc)).continuousOn
  have hp₁_sol : ∀ s ∈ Set.Icc (-1 : ℝ) 0,
      p₁ s = X₁ + ∫ θ in (-1 : ℝ)..s, err2Plant (p₁ θ) (U₁ θ) := by
    intro s hs
    have hderiv : ∀ θ : ℝ, HasDerivAt (fun q : ℝ ↦ (98 / 99 : ℝ) +
        (1 / 99 : ℝ) * Real.exp (99 * (q + 1))) (Real.exp (99 * (θ + 1))) θ := fun θ ↦ by
      have h1 : HasDerivAt (fun q : ℝ ↦ 99 * (q + 1)) 99 θ := by
        simpa only [mul_one] using ((hasDerivAt_id' θ).add_const 1).const_mul 99
      have h2 := (h1.exp.const_mul (1 / 99 : ℝ)).const_add (98 / 99 : ℝ)
      have hval : (1 / 99 : ℝ) * (Real.exp (99 * (θ + 1)) * 99) = Real.exp (99 * (θ + 1)) := by
        ring
      rwa [hval] at h2
    have hge1 : ∀ θ : ℝ, -1 ≤ θ →
        1 ≤ (98 / 99 : ℝ) + (1 / 99 : ℝ) * Real.exp (99 * (θ + 1)) := fun θ hθ ↦ by
      have hexp : 1 ≤ Real.exp (99 * (θ + 1)) := Real.one_le_exp (by linarith)
      linarith
    have hrhs_eq : ∀ θ : ℝ, -1 ≤ θ →
        -((98 / 99 : ℝ) + (1 / 99 : ℝ) * Real.exp (99 * (θ + 1))) + 2 * 1 +
          100 * max (((98 / 99 : ℝ) + (1 / 99 : ℝ) * Real.exp (99 * (θ + 1))) - 1) 0 =
        Real.exp (99 * (θ + 1)) := fun θ hθ ↦ by
      rw [max_eq_left (sub_nonneg.mpr (hge1 θ hθ))]
      ring
    have hint_real : (∫ θ in (-1 : ℝ)..s, Real.exp (99 * (θ + 1))) =
        ((98 / 99 : ℝ) + (1 / 99 : ℝ) * Real.exp (99 * (s + 1))) - 1 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun q : ℝ ↦ (98 / 99 : ℝ) + (1 / 99 : ℝ) * Real.exp (99 * (q + 1)))
        (f' := fun q : ℝ ↦ Real.exp (99 * (q + 1)))
        (fun x _ ↦ hderiv x)
        ((Continuous.intervalIntegrable (by fun_prop)) (-1) s)
      rw [hftc]; norm_num
    have hint_cont : Continuous (fun θ : ℝ ↦ err2Plant (p₁ θ) (U₁ θ)) :=
      (continuous_uncurry_of_locallyLipschitzProd locallyLipschitzProd_err2Plant).comp
        ((((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ by fun_prop))).prodMk
          continuous_const)
    have hclm : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : State 1 →L[ℝ] ℝ)
        (∫ θ in (-1 : ℝ)..s, err2Plant (p₁ θ) (U₁ θ)) =
        ∫ θ in (-1 : ℝ)..s, (err2Plant (p₁ θ) (U₁ θ)) 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : State 1 →L[ℝ] ℝ).intervalIntegral_comp_comm
        (hint_cont.intervalIntegrable (-1) s)).symm
    have h0 : (∫ θ in (-1 : ℝ)..s, err2Plant (p₁ θ) (U₁ θ)) 0 =
        ∫ θ in (-1 : ℝ)..s, Real.exp (99 * (θ + 1)) := by
      have hproj : (∫ θ in (-1 : ℝ)..s, err2Plant (p₁ θ) (U₁ θ)) 0 =
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : State 1 →L[ℝ] ℝ)
            (∫ θ in (-1 : ℝ)..s, err2Plant (p₁ θ) (U₁ θ)) := rfl
      rw [hproj, hclm]
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le hs.1] at hθ
      rw [err2Plant_def]; dsimp only [p₁, U₁, euclid1]
      exact hrhs_eq θ hθ.1
    ext i; fin_cases i
    change (p₁ s) 0 = (X₁ + ∫ θ in (-1 : ℝ)..s, err2Plant (p₁ θ) (U₁ θ)) 0
    rw [PiLp.add_apply, h0, hint_real]
    dsimp only [p₁, X₁]
    rw [euclid1_apply, euclid1_apply]; ring
  have hp₂_sol : ∀ s ∈ Set.Icc (-1 : ℝ) 0,
      p₂ s = X₂ + ∫ θ in (-1 : ℝ)..s, err2Plant (p₂ θ) (U₂ θ) := by
    intro s _
    have hz : ∀ θ : ℝ, err2Plant (p₂ θ) (U₂ θ) = 0 := fun _ ↦ by
      ext i; rw [err2Plant_def]; dsimp only [p₂, U₂, euclid1]; norm_num
    have hint0 : (∫ θ in (-1 : ℝ)..s, err2Plant (p₂ θ) (U₂ θ)) = 0 := by
      simp [hz]
    rw [hint0, add_zero]
  have hU₁_v : IsValidInputHistory 1 U₁ := isValidInputHistory_of_continuousOn continuousOn_const
  have hU₂_v : IsValidInputHistory 1 U₂ := isValidInputHistory_of_continuousOn continuousOn_const
  have hP₁_eq := predictorOp_unique locallyLipschitzProd_err2Plant
    isStronglyForwardComplete_err2Plant zero_lt_one X₁ hU₁_v hp₁_cont hp₁_sol
  have hP₂_eq := predictorOp_unique locallyLipschitzProd_err2Plant
    isStronglyForwardComplete_err2Plant zero_lt_one X₂ hU₂_v continuousOn_const hp₂_sol
  have hsup_u : supNormOn (fun θ ↦ U₁ θ - U₂ θ) (-1) 0 ≤ 1 / 2 := by
    refine supNormOn_le (by norm_num) fun θ _ ↦ ?_
    rw [norm_euclid1_eq]; dsimp only [U₁, U₂, euclid1]; norm_num
  have hrhs_lt : predictorLipConst 1 2 * (‖X₁ - X₂‖ + supNormOn (fun θ ↦ U₁ θ - U₂ θ) (-1) 0) <
      18 := by
    rw [predictorLipConst_def, sub_self, norm_zero, zero_add]
    have hexp2 : Real.exp (1 * 2) < 9 := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have hsq : Real.exp (1 * 2) = Real.exp 1 * Real.exp 1 := by
        rw [show (1 : ℝ) * 2 = 1 + 1 by ring, Real.exp_add]
      rw [hsq]; nlinarith [Real.exp_pos 1]
    have hmax : max (1 : ℝ) (1 * 2) = 2 := by norm_num
    rw [hmax]
    nlinarith [Real.exp_pos (1 * 2), supNormOn_nonneg (fun θ ↦ U₁ θ - U₂ θ) (-1) 0]
  have hlhs_gt : 18 < supNormOn (fun s ↦
      predictorOp locallyLipschitzProd_err2Plant isStronglyForwardComplete_err2Plant
        zero_lt_one X₁ U₁ s -
      predictorOp locallyLipschitzProd_err2Plant isStronglyForwardComplete_err2Plant
        zero_lt_one X₂ U₂ s) (-1) 0 := by
    have hbdd : BddAbove ((fun s ↦ ‖predictorOp locallyLipschitzProd_err2Plant
        isStronglyForwardComplete_err2Plant zero_lt_one X₁ U₁ s -
        predictorOp locallyLipschitzProd_err2Plant isStronglyForwardComplete_err2Plant
        zero_lt_one X₂ U₂ s‖) '' Set.Icc (-1 : ℝ) 0) :=
      bddAbove_norm_image_Icc_of_continuousOn
        ((predictorOp_continuousOn locallyLipschitzProd_err2Plant
          isStronglyForwardComplete_err2Plant zero_lt_one X₁ hU₁_v).sub
         (predictorOp_continuousOn locallyLipschitzProd_err2Plant
          isStronglyForwardComplete_err2Plant zero_lt_one X₂ hU₂_v))
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := right_mem_Icc.mpr (by norm_num)
    have hval0 : ‖predictorOp locallyLipschitzProd_err2Plant isStronglyForwardComplete_err2Plant
        zero_lt_one X₁ U₁ 0 -
        predictorOp locallyLipschitzProd_err2Plant isStronglyForwardComplete_err2Plant
        zero_lt_one X₂ U₂ 0‖ = (1 / 99 : ℝ) * (Real.exp 99 - 1) := by
      rw [← hP₁_eq h0_mem, ← hP₂_eq h0_mem, norm_euclid1_eq]
      dsimp only [p₁, p₂, euclid1]
      have hexp_ge : 1 < Real.exp 99 := Real.one_lt_exp_iff.mpr (by norm_num)
      have harg : (99 : ℝ) * ((0 : ℝ) + 1) = 99 := by ring
      rw [PiLp.sub_apply, harg]
      have hpos : 0 < ((98 / 99 : ℝ) + (1 / 99 : ℝ) * Real.exp 99) - 1 := by linarith
      rw [abs_of_pos hpos]; ring
    have hexp99 : 2000 < Real.exp 99 := by
      have he9 : (2 : ℝ) ^ 11 ≤ Real.exp 11 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        have hpow : (2 : ℝ) ^ 11 ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) h2 11
        rwa [← Real.exp_nat_mul, mul_one] at hpow
      have hmono : Real.exp 11 ≤ Real.exp 99 := Real.exp_le_exp.mpr (by norm_num)
      have h2_11 : (2000 : ℝ) < (2 : ℝ) ^ 11 := by norm_num
      exact h2_11.trans_le (he9.trans hmono)
    have h1 := norm_le_supNormOn hbdd h0_mem
    rw [hval0] at h1
    linarith
  exact hrhs_lt.trans hlhs_gt

end Erratum2TrajectoryContainment

/-! ### 5. Erratum 3: Case 1 Intermediate Pointwise Bound in Appendix A.2 Part (c)(i) -/

section Erratum3Case1Pointwise

/-- Integrator plant `f₃(x, u) = u` in dimension `n = m = 1`. -/
@[expose] def err3Plant (_ : State 1) (u : Input 1) : State 1 :=
  u

/-- Defining formula for `err3Plant`. -/
theorem err3Plant_def (x : State 1) (u : Input 1) :
    err3Plant x u = u := rfl

/-- Stabilizing linear feedback `κ₃(x) = -x` for `err3Plant`. -/
@[expose] def err3Feedback (x : State 1) : Input 1 :=
  -x

/-- Defining formula for `err3Feedback`. -/
theorem err3Feedback_def (x : State 1) :
    err3Feedback x = -x := rfl

theorem locallyLipschitzProd_err3Plant : LocallyLipschitzProd err3Plant := by
  intro _ _ _ _
  refine ⟨1, zero_lt_one, zero_lt_one, fun x₁ _ x₂ _ u₁ _ u₂ _ ↦ ?_⟩
  rw [err3Plant_def, err3Plant_def, one_mul]
  exact le_add_of_nonneg_left (norm_nonneg (x₁ - x₂))

theorem isStronglyForwardComplete_err3Plant : IsStronglyForwardComplete err3Plant := by
  refine ⟨fun x ↦ (x 0) ^ 2, fun r ↦ r ^ 2, fun r ↦ r ^ 2, fun r ↦ r ^ 2, 1,
    contDiff_coordSq, ODE.isClassKInf_pow (by norm_num),
    ODE.isClassKInf_pow (by norm_num), ODE.isClassKInf_pow (by norm_num), zero_lt_one,
    fun x ↦ ⟨by dsimp only; rw [norm_euclid1_eq, sq_abs],
      by dsimp only; rw [norm_euclid1_eq, sq_abs]⟩,
    fun x ω ↦ ?_⟩
  rw [fderiv_coordSq_apply, err3Plant_def]
  simp only [norm_euclid1_eq, sq_abs, one_mul]
  nlinarith [sq_nonneg (x 0 - ω 0)]

theorem contDiff_err3Feedback : ContDiff ℝ 1 err3Feedback :=
  contDiff_neg

theorem err3Feedback_zero : err3Feedback 0 = 0 := by
  rw [err3Feedback_def, neg_zero]

theorem isISSLyapunov_err3Plant : IsISSLyapunov err3Plant err3Feedback := by
  refine ⟨fun x ↦ (x 0) ^ 2, fun r ↦ r ^ 2, fun r ↦ r ^ 2, fun r ↦ r ^ 2, fun r ↦ r ^ 2,
    contDiff_coordSq, ODE.isClassKInf_pow (by norm_num),
    ODE.isClassKInf_pow (by norm_num), ODE.isClassKInf_pow (by norm_num),
    ODE.isClassKInf_pow (by norm_num),
    fun x ↦ ⟨by dsimp only; rw [norm_euclid1_eq, sq_abs],
      by dsimp only; rw [norm_euclid1_eq, sq_abs]⟩,
    fun x ω ↦ ?_⟩
  rw [fderiv_coordSq_apply, err3Plant_def, err3Feedback_def]
  simp only [PiLp.add_apply, PiLp.neg_apply, norm_euclid1_eq, sq_abs]
  nlinarith [sq_nonneg (x 0 - ω 0)]

theorem isISSClosedLoop_err3Plant : IsISSClosedLoop err3Plant err3Feedback :=
  isISSClosedLoop_of_isISSLyapunov locallyLipschitzProd_err3Plant contDiff_err3Feedback
    isISSLyapunov_err3Plant

theorem isGASFeedback_err3Plant : IsGASFeedback err3Plant err3Feedback :=
  isGASFeedback_of_isISSClosedLoop contDiff_err3Feedback err3Feedback_zero isISSClosedLoop_err3Plant

/-- **Erratum 3 Disproof (Appendix A.2 Part (c)(i))**: `(err3Plant, err3Feedback)` satisfies all
standing Assumptions 1–4 (`LocallyLipschitzProd`, `IsStronglyForwardComplete`, `IsGASFeedback`,
`IsISSClosedLoop`), yet for `D = 1`, `h = 1`, uniform schedule `T i = i`, `X₀ = 0`, `U₀ = 0`,
and any `ε > 0` (e.g. `ε = 1 / 2`), the Case 1 closed-loop trajectory generated by the globally
`ε`-accurate operator `M_hat Xi V s := samplingHorizonOp ... Xi V s + euclid1 ε` satisfies
`‖Z_hat (1 / 2) - X (1 / 2 + 1)‖ = (3 / 2) * ε > ε`, refuting the unamplified intermediate bound
`‖Z_hat t - X (t + D)‖ ≤ ε` on `[T_0, T_1)`. -/
theorem err3_counterexample_case1_pointwise {ε : ℝ} (hε : 0 < ε) :
    let T : ℕ → ℝ := fun i ↦ (i : ℝ)
    let M_hat : State 1 → (ℝ → Input 1) → ℝ → State 1 := fun Xi V s ↦
      samplingHorizonOp locallyLipschitzProd_err3Plant isStronglyForwardComplete_err3Plant
        isGASFeedback_err3Plant zero_lt_one zero_lt_one Xi V s + euclid1 ε
    IsUniformSchedule T 1 ∧
    (∀ (Xi : State 1) (V : ℝ → Input 1) (s : ℝ),
      ‖M_hat Xi V s -
        samplingHorizonOp locallyLipschitzProd_err3Plant isStronglyForwardComplete_err3Plant
          isGASFeedback_err3Plant zero_lt_one zero_lt_one Xi V s‖ ≤ ε) ∧
    ∃ (X Z_hat : ℝ → State 1) (U : ℝ → Input 1),
      IsCase1ClosedLoop (f := err3Plant) err3Feedback 1 1 T M_hat 0 (fun _ ↦ 0) X Z_hat U ∧
      (1 / 2 : ℝ) ∈ Set.Ico (T 0) (T 1) ∧
      ε < ‖Z_hat (1 / 2) - X (1 / 2 + 1)‖ := by
  intro T M_hat
  have hTu : IsUniformSchedule T 1 :=
    isUniformSchedule_iff.mpr ⟨by simp [T], fun i ↦ by dsimp only [T]; push_cast; ring⟩
  have hM_approx : ∀ (Xi : State 1) (V : ℝ → Input 1) (s : ℝ),
      ‖M_hat Xi V s -
        samplingHorizonOp locallyLipschitzProd_err3Plant isStronglyForwardComplete_err3Plant
          isGASFeedback_err3Plant zero_lt_one zero_lt_one Xi V s‖ ≤ ε := by
    intro Xi V s
    dsimp only [M_hat]
    rw [add_sub_cancel_left, norm_euclid1, abs_of_pos hε]
  have hM_meas : ∀ (Xi : State 1) (V : ℝ → Input 1), IsValidInputHistory 1 V →
      MeasureTheory.AEStronglyMeasurable (M_hat Xi V)
        (MeasureTheory.volume.restrict (Set.Ico 0 1)) := fun Xi V _ ↦ by
    have hc := (samplingHorizonOp_contDiffOn_one locallyLipschitzProd_err3Plant
      isStronglyForwardComplete_err3Plant isGASFeedback_err3Plant zero_lt_one zero_lt_one Xi V
      ).continuousOn
    exact ((hc.add continuousOn_const).mono Set.Ico_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ico
  have hM_bnd : ∀ (Xi : State 1) (V : ℝ → Input 1), IsValidInputHistory 1 V →
      ∃ M ≥ 0, ∀ s ∈ Set.Ico 0 1, ‖M_hat Xi V s‖ ≤ M := fun Xi V _ ↦ by
    have hc := (samplingHorizonOp_contDiffOn_one locallyLipschitzProd_err3Plant
      isStronglyForwardComplete_err3Plant isGASFeedback_err3Plant zero_lt_one zero_lt_one Xi V
      ).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.add continuousOn_const)
    exact ⟨max M 0, le_max_right M 0, fun s hs ↦
      (hM s (Set.Ico_subset_Icc_self hs)).trans (le_max_left M 0)⟩
  have hU₀ : IsValidInputHistory 1 (fun _ : ℝ ↦ (0 : Input 1)) :=
    isValidInputHistory_of_continuousOn continuousOn_const
  obtain ⟨X, Z_hat, U, hcl⟩ := exists_case1ClosedLoop locallyLipschitzProd_err3Plant
    isStronglyForwardComplete_err3Plant contDiff_err3Feedback zero_lt_one zero_lt_one hTu
    M_hat hM_meas hM_bnd 0 hU₀
  refine ⟨hTu, hM_approx, X, Z_hat, U, hcl, ⟨by simp [T], by simp [T]; norm_num⟩, ?_⟩
  have hcl' := hcl
  rw [isCase1ClosedLoop_iff] at hcl'
  rcases hcl' with ⟨hX_cont, hX0, hU_neg, hU_meas, hU_bnd, hZ_eq, hU_ctrl, hX_sol⟩
  have hcausal0 : Set.EqOn (causalHistory U (T 0)) (fun _ ↦ 0) (Set.Ico (-1 : ℝ) 0) := by
    intro θ hθ
    rw [causalHistory_apply_of_neg U (T 0) hθ.2]
    dsimp only [T]; rw [Nat.cast_zero, zero_add]
    exact hU_neg θ hθ.2
  have hV0_valid : IsValidInputHistory 1 (causalHistory U (T 0)) :=
    isValidInputHistory_causalHistory (by simp [T]) zero_le_one (hU_meas (T 0) (by simp [T]))
      fun θ hθ ↦ by
        dsimp only [T] at hθ; rw [Nat.cast_zero, zero_sub] at hθ
        rw [hU_neg θ hθ.2, norm_zero]
        exact zero_le_one
  have hP0_zero : predictorOp locallyLipschitzProd_err3Plant isStronglyForwardComplete_err3Plant
      zero_lt_one (X (T 0)) (causalHistory U (T 0)) 0 = 0 := by
    have hX_T0 : X (T 0) = 0 := by dsimp only [T]; rwa [Nat.cast_zero]
    rw [hX_T0]
    have hcongr := predictorOp_congr_Ico locallyLipschitzProd_err3Plant
      isStronglyForwardComplete_err3Plant zero_lt_one 0 hV0_valid hU₀ hcausal0
      (right_mem_Icc.mpr (by norm_num))
    rw [hcongr]
    have hsol0 : ∀ s ∈ Set.Icc (-1 : ℝ) 0,
        (0 : State 1) = 0 + ∫ _ in (-1 : ℝ)..s, err3Plant 0 0 := by
      intro s _; rw [err3Plant_def]; simp
    exact (predictorOp_unique locallyLipschitzProd_err3Plant isStronglyForwardComplete_err3Plant
      zero_lt_one 0 hU₀ continuousOn_const hsol0 (right_mem_Icc.mpr (by norm_num))).symm
  have hM0_zero : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      samplingHorizonOp locallyLipschitzProd_err3Plant isStronglyForwardComplete_err3Plant
        isGASFeedback_err3Plant zero_lt_one zero_lt_one
        (X (T 0)) (causalHistory U (T 0)) s = 0 := by
    intro s hs
    rw [samplingHorizonOp_apply, hP0_zero]
    have hsol0 : ∀ q ∈ Set.Icc (0 : ℝ) 1,
        (0 : State 1) = 0 + ∫ _ in (0 : ℝ)..q, err3Plant 0 (err3Feedback 0) := by
      intro q _; rw [err3Plant_def, err3Feedback_zero]; simp
    exact (sampleHorizonFlowOp_unique_Icc locallyLipschitzProd_err3Plant isGASFeedback_err3Plant
      zero_lt_one zero_le_one le_rfl 0 continuousOn_const hsol0 hs).symm
  have hZ_on_01 : ∀ s ∈ Set.Ico (0 : ℝ) 1, Z_hat s = euclid1 ε := by
    intro s hs
    have hT0 : T 0 = 0 := by simp [T]
    calc Z_hat s = Z_hat (T 0 + s) := by rw [hT0, zero_add]
      _ = M_hat (X (T 0)) (causalHistory U (T 0)) s := hZ_eq 0 s hs
      _ = samplingHorizonOp locallyLipschitzProd_err3Plant isStronglyForwardComplete_err3Plant
            isGASFeedback_err3Plant zero_lt_one zero_lt_one (X (T 0)) (causalHistory U (T 0)) s +
            euclid1 ε := rfl
      _ = euclid1 ε := by rw [hM0_zero s ⟨hs.1, hs.2.le⟩, zero_add]
  have hU_on_01 : ∀ s ∈ Set.Ico (0 : ℝ) 1, U s = -euclid1 ε := by
    intro s hs
    have hu := hU_ctrl 0 s hs
    dsimp only [T] at hu
    rw [Nat.cast_zero, zero_add] at hu
    rw [hu, hZ_on_01 s hs, err3Feedback_def]
  have hX1_eq : X 1 = 0 := by
    rw [hX_sol 1 zero_le_one, zero_add]
    have hae_ne : ∀ᵐ τ ∂MeasureTheory.volume, τ ≠ (1 : ℝ) := by
      rw [Filter.eventually_iff, MeasureTheory.mem_ae_iff]
      have hset : ({τ : ℝ | τ ≠ 1}ᶜ) = {(1 : ℝ)} := by ext τ; simp
      rw [hset, Real.volume_singleton]
    have hcongr : (∫ τ in (0 : ℝ)..1, err3Plant (X τ) (U (τ - 1))) =
        ∫ _ in (0 : ℝ)..1, (0 : State 1) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_ne] with τ hτ_ne hτ_mem
      rw [Set.uIoc_of_le zero_le_one] at hτ_mem
      have hlt : τ - 1 < 0 := by linarith [lt_of_le_of_ne hτ_mem.2 hτ_ne]
      rw [err3Plant_def, hU_neg (τ - 1) hlt]
    rw [hcongr, intervalIntegral.integral_zero]
  have hX_32_eq : X (1 / 2 + 1) = -(1 / 2 : ℝ) • euclid1 ε := by
    have hinc := hX_sol (3 / 2) (by norm_num)
    have h1 := hX_sol 1 zero_le_one
    obtain ⟨M2, _, hMb2⟩ := hU_bnd 1 zero_le_one
    have hU_shift_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 3 / 2 →
        IntervalIntegrable (fun τ ↦ err3Plant (X τ) (U (τ - 1))) volume a b := by
      intro a b ha hab hb
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      have hsub : Set.Icc (-1 + a) (-1 + b) ⊆ Set.Icc (-1) 1 :=
        fun q hq ↦ ⟨by linarith [hq.1], by linarith [hq.2]⟩
      have hm : MeasureTheory.AEStronglyMeasurable (fun τ ↦ U (τ - 1))
          (MeasureTheory.volume.restrict (Set.Icc a b)) :=
        (aestronglyMeasurable_comp_add_left
          ((hU_meas 1 zero_le_one).mono_measure
            (MeasureTheory.Measure.restrict_mono hsub le_rfl))).congr
          (Filter.Eventually.of_forall fun τ ↦ by dsimp only; rw [neg_add_eq_sub])
      exact MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top
        (hm.congr (Filter.Eventually.of_forall fun τ ↦ (err3Plant_def _ _).symm)) M2
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
            rw [err3Plant_def]
            exact hMb2 (τ - 1) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hU_shift_int 0 1 le_rfl zero_le_one (by norm_num))
      (hU_shift_int 1 (3 / 2) zero_le_one (by norm_num) le_rfl)
    have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
    rw [h32]
    have hstep : X (3 / 2) = X 1 + ∫ τ in (1 : ℝ)..(3 / 2), err3Plant (X τ) (U (τ - 1)) := by
      rw [hinc, h1, zero_add, zero_add, ← hadj]
    rw [hstep, hX1_eq, zero_add]
    have hcongr : (∫ τ in (1 : ℝ)..(3 / 2), err3Plant (X τ) (U (τ - 1))) =
        ∫ _ in (1 : ℝ)..(3 / 2), (-euclid1 ε) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3 / 2)] at hτ
      rw [err3Plant_def, hU_on_01 (τ - 1) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩]
    rw [hcongr, intervalIntegral.integral_const]
    ext i; simp only [PiLp.smul_apply, PiLp.neg_apply, euclid1_apply, smul_eq_mul]
    ring
  rw [hZ_on_01 (1 / 2) ⟨by norm_num, by norm_num⟩, hX_32_eq, norm_euclid1_eq]
  simp only [PiLp.sub_apply, PiLp.smul_apply, euclid1_apply, smul_eq_mul]
  have hval : ε - -(1 / 2) * ε = (3 / 2) * ε := by ring
  rw [hval, abs_of_pos (by positivity)]
  linarith

end Erratum3Case1Pointwise

end Papers.arxiv_2603_29119
