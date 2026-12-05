module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "Numerical Reliability of
   Logistic Gene Regulatory Network Models: Preventing Expression Shutdown and Robust
   Integration of Boolean-Derived ODE Systems", arXiv:2605.01056 (v2),
   https://arxiv.org/abs/2605.01056. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01056.NumericalReliability
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.FaaDiBrunoButcher

/-!
# General Runge–Kutta Stability and Increment-Lipschitz Infrastructure

Provides general Runge–Kutta convergence and exact exponential step-stability infrastructure for
Proposition 4.1 (`prop:apriori`) and Section 4.7 (`subsec:convergence_check`) of
`arXiv:2605.01056v2`: contraction-regime `rkStepFamily` increment-Lipschitz bounds, global
convergence on `V → ℝ` for `multiGeneLogisticMatchedField` (general `ButcherTableau`,
unconditional Forward Euler, and Shu–Osher RK3), exact-`L` discrete Grönwall error bounds, and
`e^{L h}` step-Lipschitz stability for Forward Euler, Explicit Midpoint, Explicit Heun,
Shu–Osher RK3, and Classical RK4. All declarations live in `namespace Papers.«arxiv-2605.01056»`
and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_01056

open Function PropositionalLogic Real Set NumericalAnalysis
open scoped NNReal

/-! ### 1. Preserved Runge–Kutta Infrastructure for Slope-Matched Logistic GRNs -/

/-- Totalized one-step Runge–Kutta family agreeing with `T.rkStep` on the contraction
step-size regime `|τ| * T.rowSumNorm * L ≤ θ`. -/
@[expose] noncomputable def rkStepFamily {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : ButcherTableau s) (f : E → E) {L θ : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (τ : ℝ) (y₀ : E) : E :=
  if hτ : |τ| * T.rowSumNorm * L ≤ θ then T.rkStep hf hL hθ hτ y₀ else y₀

theorem rkStepFamily_def {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : ButcherTableau s) (f : E → E) {L θ : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    rkStepFamily T f hf hL hθ = fun τ y₀ ↦
      if hτ : |τ| * T.rowSumNorm * L ≤ θ then T.rkStep hf hL hθ hτ y₀ else y₀ := rfl

theorem rkStepFamily_eq_rkStep {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : ButcherTableau s) (f : E → E) {L θ τ : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hτ : |τ| * T.rowSumNorm * L ≤ θ) (y₀ : E) :
    rkStepFamily T f hf hL hθ τ y₀ = T.rkStep hf hL hθ hτ y₀ := by
  rw [rkStepFamily_def]; simp only [hτ, ↓reduceDIte]

/-- Any `ButcherTableau s` satisfies `HasLipschitzIncrement` on `(0, h₀]` with increment Lipschitz
constant `Λ = T.weightNorm * L / (1 - θ)` whenever `h₀ * T.rowSumNorm * L ≤ θ < 1`. -/
theorem ButcherTableau.hasLipschitzIncrement_rkStep {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : ButcherTableau s) {f : E → E} {L θ h₀ : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh₀ : h₀ * T.rowSumNorm * L ≤ θ) :
    HasLipschitzIncrement (rkStepFamily T f hf hL hθ) h₀ (T.weightNorm * L / (1 - θ)) := by
  intro τ hτ u v
  have hτ_le : |τ| * T.rowSumNorm * L ≤ θ := by
    rw [abs_of_pos hτ.1]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hτ.2 T.rowSumNorm_nonneg) hL).trans hh₀
  have hinc : ∀ w : E,
      oneStepIncrement (rkStepFamily T f hf hL hθ) τ w = T.rkIncrement hf hL hθ hτ_le w := by
    intro w
    rw [oneStepIncrement_of_ne_zero _ hτ.1.ne', rkStepFamily_eq_rkStep T f hf hL hθ hτ_le w,
      T.rkStep_eq_add_smul_rkIncrement, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hτ.1.ne', one_smul]
  rw [hinc u, hinc v]
  exact T.norm_rkIncrement_sub_le hf hL hθ hτ_le u v

/-- General Runge–Kutta global error and stability bound on all of `V → ℝ` for the slope-matched
multi-gene logistic ODE system. -/
theorem multiGeneLogisticMatched_rk_convergence {V : Type*} [Fintype V] {s : ℕ}
    (T : ButcherTableau s) (κ γ θ : V → ℝ) (n_exp : ℝ) (rules : V → PropFormula V)
    {θc h₀ C_loc Horizon h : ℝ} {p m : ℕ} (y₀ x₀ : V → ℝ)
    (hθc : θc ∈ Set.Ico (0 : ℝ) 1)
    (hh₀ : h₀ * T.rowSumNorm * (multiGeneLip κ γ (matchedLam n_exp θ) rules : ℝ) ≤ θc)
    (hC : 0 ≤ C_loc)
    (hloc : ∀ τ ∈ Set.Ioc 0 h₀, ∀ t ∈ Set.Icc 0 (Horizon - τ),
      ‖localTruncationDefect
          (rkStepFamily T (multiGeneLogisticMatchedField κ γ θ n_exp rules)
            (fun u v ↦ by
              simpa [dist_eq_norm] using
                (lipschitzWith_multiGeneLogisticMatchedField κ γ θ n_exp rules).dist_le_mul u v)
            (multiGeneLip κ γ (matchedLam n_exp θ) rules).coe_nonneg hθc)
          (TauCeti.flowOfLipschitz (multiGeneLogisticMatchedField κ γ θ n_exp rules)
            (lipschitzWith_multiGeneLogisticMatchedField κ γ θ n_exp rules))
          τ (TauCeti.flowOfLipschitz (multiGeneLogisticMatchedField κ γ θ n_exp rules)
            (lipschitzWith_multiGeneLogisticMatchedField κ γ θ n_exp rules) t x₀)‖ ≤
        C_loc * τ ^ (p + 1))
    (hh : h ∈ Set.Ioc 0 h₀) (hmT : (m : ℝ) * h ≤ Horizon) :
    let v := multiGeneLogisticMatchedField κ γ θ n_exp rules
    let K : ℝ≥0 := multiGeneLip κ γ (matchedLam n_exp θ) rules
    let hv : LipschitzWith K v := lipschitzWith_multiGeneLogisticMatchedField κ γ θ n_exp rules
    let Φ := rkStepFamily T v (fun u w ↦ by simpa [dist_eq_norm] using hv.dist_le_mul u w)
      K.coe_nonneg hθc
    let Λ : ℝ := T.weightNorm * K / (1 - θc)
    ‖(Φ h)^[m] y₀ - TauCeti.flowOfLipschitz v hv (m * h) x₀‖ ≤
      Real.exp (Λ * (m * h)) * ‖y₀ - x₀‖ + C_loc * h ^ p * gronwallEnvelope Λ (m * h) := by
  intro v K hv Φ Λ
  have hΛ : 0 ≤ Λ :=
    div_nonneg (mul_nonneg T.weightNorm_nonneg K.coe_nonneg) (sub_pos.mpr hθc.2).le
  have hΦ := ButcherTableau.hasLipschitzIncrement_rkStep T
    (fun u w ↦ by simpa [dist_eq_norm] using hv.dist_le_mul u w) K.coe_nonneg hθc hh₀
  exact norm_iterate_sub_flowOfLipschitz_le_gronwallEnvelope hv y₀ x₀ hΦ hΛ hC hloc hh hmT

/-- For `forwardEulerTableau`, `rkStepFamily` coincides everywhere with `forwardEulerStep`. -/
theorem rkStepFamily_forwardEulerTableau_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (τ : ℝ) (y : E) :
    let hθ0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
    rkStepFamily forwardEulerTableau v
        (fun u w ↦ by simpa [dist_eq_norm] using hv.dist_le_mul u w)
        K.coe_nonneg hθ0 τ y = forwardEulerStep v τ y := by
  intro hθ0
  have hτ : |τ| * forwardEulerTableau.rowSumNorm * K ≤ 0 := by simp
  rw [rkStepFamily_eq_rkStep forwardEulerTableau v _ K.coe_nonneg hθ0 hτ y,
    ButcherTableau.rkStep_apply, forwardEulerStep_apply, Fin.sum_univ_one,
    forwardEulerTableau_weights_apply, one_smul]
  have hs : forwardEulerTableau.stages
      (fun u w ↦ by simpa [dist_eq_norm] using hv.dist_le_mul u w)
      K.coe_nonneg hθ0 hτ y 0 = y := by
    simpa [forwardEulerTableau_matrix_apply] using forwardEulerTableau.stages_apply_eq
      (fun u w ↦ by simpa [dist_eq_norm] using hv.dist_le_mul u w) K.coe_nonneg hθ0 hτ y 0
  rw [hs]

/-- Forward Euler step increment is `K`-Lipschitz on `(0, h₀]` for any `K`-Lipschitz `v`. -/
theorem hasLipschitzIncrement_forwardEulerStep {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (h₀ : ℝ) :
    HasLipschitzIncrement (forwardEulerStep v) h₀ K := by
  intro τ hτ a b
  rw [oneStepIncrement_of_ne_zero _ hτ.1.ne', oneStepIncrement_of_ne_zero _ hτ.1.ne',
    forwardEulerStep_apply, forwardEulerStep_apply, add_sub_cancel_left, add_sub_cancel_left,
    ← smul_sub, ← smul_sub, smul_smul, inv_mul_cancel₀ hτ.1.ne', one_smul]
  simpa [dist_eq_norm] using hv.dist_le_mul a b

/-- Local truncation defect bound `(K * M / 2) * τ ^ 2` for Forward Euler along
`TauCeti.flowOfLipschitz`. -/
theorem forwardEuler_localTruncationDefect_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    {M : ℝ} {z : E} {τ : ℝ} (hτ : 0 ≤ τ)
    (hbound : ∀ s ∈ Set.Icc 0 τ, ‖v (TauCeti.flowOfLipschitz v hv s z)‖ ≤ M) :
    ‖localTruncationDefect (forwardEulerStep v) (TauCeti.flowOfLipschitz v hv) τ z‖ ≤
      (K * M / 2) * τ ^ 2 := by
  let φ := TauCeti.flowOfLipschitz v hv
  have hflow : ∀ s, φ s z = z + ∫ u in (0 : ℝ)..s, v (φ u z) :=
    fun s ↦ TauCeti.flowOfLipschitz_eq_add_integral hv z s
  have hcont_vflow : Continuous (fun s ↦ v (φ s z)) :=
    hv.continuous.comp (continuous_iff_continuousAt.mpr fun s ↦
      (TauCeti.hasDerivAt_flowOfLipschitz hv z s).continuousAt)
  have hdef : localTruncationDefect (forwardEulerStep v) φ τ z =
      ∫ s in (0 : ℝ)..τ, (v z - v (φ s z)) := by
    rw [localTruncationDefect_apply, forwardEulerStep_apply, hflow τ,
      show (z + τ • v z) - (z + ∫ s in (0 : ℝ)..τ, v (φ s z)) =
        (∫ _ in (0 : ℝ)..τ, v z) - ∫ s in (0 : ℝ)..τ, v (φ s z) by
        simp [intervalIntegral.integral_const, sub_zero]]
    exact (intervalIntegral.integral_sub intervalIntegrable_const
      (hcont_vflow.intervalIntegrable 0 τ)).symm
  have hdisp : ∀ s ∈ Set.Icc 0 τ, ‖z - φ s z‖ ≤ M * s := fun s hs ↦ by
    rw [show z - φ s z = -(∫ u in (0 : ℝ)..s, v (φ u z)) by rw [hflow s]; abel, norm_neg]
    simpa [abs_of_nonneg hs.1, mul_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
        (f := fun u ↦ v (φ u z)) (C := M) fun u hu ↦ by
          rw [Set.uIoc_of_le hs.1] at hu
          exact hbound u ⟨hu.1.le, hu.2.trans hs.2⟩
  have hnorm_sub : ∀ s ∈ Set.Icc 0 τ, ‖v z - v (φ s z)‖ ≤ (K * M) * s := fun s hs ↦ by
    have hlip : ‖v z - v (φ s z)‖ ≤ (K : ℝ) * ‖z - φ s z‖ := by
      simpa [dist_eq_norm] using hv.dist_le_mul z (φ s z)
    exact hlip.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hdisp s hs) K.coe_nonneg)
  rw [hdef]
  calc ‖∫ s in (0 : ℝ)..τ, (v z - v (φ s z))‖
      ≤ ∫ s in (0 : ℝ)..τ, ‖v z - v (φ s z)‖ := intervalIntegral.norm_integral_le_integral_norm hτ
    _ ≤ ∫ s in (0 : ℝ)..τ, (K : ℝ) * M * s :=
        intervalIntegral.integral_mono_on hτ
          ((continuous_const.sub hcont_vflow).norm.intervalIntegrable 0 τ)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 τ) hnorm_sub
    _ = (K * M / 2) * τ ^ 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring

/-- Unconditional 1st-order global convergence of Forward Euler for `multiGeneLogisticMatchedField`
on any horizon `[0, Horizon]` and arbitrary initial states `y₀, x₀ : V → ℝ`. -/
theorem multiGeneLogisticMatched_forwardEuler_unconditional_convergence
    {V : Type*} [Fintype V] (κ γ θ : V → ℝ) (n_exp : ℝ) (rules : V → PropFormula V)
    {Horizon : ℝ} (y₀ x₀ : V → ℝ) :
    let v := multiGeneLogisticMatchedField κ γ θ n_exp rules
    let K : ℝ≥0 := multiGeneLip κ γ (matchedLam n_exp θ) rules
    let hv : LipschitzWith K v := lipschitzWith_multiGeneLogisticMatchedField κ γ θ n_exp rules
    ∃ C_loc ≥ (0 : ℝ), ∀ {h : ℝ} {m : ℕ}, 0 < h → (m : ℝ) * h ≤ Horizon →
      ‖(forwardEulerStep v h)^[m] y₀ - TauCeti.flowOfLipschitz v hv (m * h) x₀‖ ≤
        Real.exp (K * (m * h)) * ‖y₀ - x₀‖ + C_loc * h * gronwallEnvelope K (m * h) := by
  intro v K hv
  let φ := TauCeti.flowOfLipschitz v hv
  have hcont : ContinuousOn (fun s : ℝ ↦ v (φ s x₀)) (Set.Icc 0 Horizon) :=
    (hv.continuous.comp (continuous_iff_continuousAt.mpr fun s ↦
      (TauCeti.hasDerivAt_flowOfLipschitz hv x₀ s).continuousAt)).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let M₀ : ℝ := max M 0
  refine ⟨K * M₀ / 2, by positivity, fun {h} {m} hh hmT ↦ ?_⟩
  have hloc : ∀ τ ∈ Set.Ioc 0 h, ∀ t ∈ Set.Icc 0 (Horizon - τ),
      ‖localTruncationDefect (forwardEulerStep v) φ τ (φ t x₀)‖ ≤ (K * M₀ / 2) * τ ^ (1 + 1) := by
    intro τ hτ t ht
    refine forwardEuler_localTruncationDefect_le hv hτ.1.le fun s hs ↦ ?_
    rw [← Flow.map_add φ s t x₀]
    exact (hM (s + t) ⟨add_nonneg hs.1 ht.1, by linarith [hs.2, ht.2]⟩).trans (le_max_left M 0)
  simpa only [pow_one] using norm_iterate_sub_flowOfLipschitz_le_gronwallEnvelope hv y₀ x₀
    (hasLipschitzIncrement_forwardEulerStep hv h) K.coe_nonneg (by positivity) hloc ⟨hh, le_rfl⟩ hmT

/-- Norms of `shuOsherRK3Tableau`: `rowSumNorm = 1` and `weightNorm = 1`. -/
theorem shuOsherRK3Tableau_rowSumNorm : shuOsherRK3Tableau.rowSumNorm = 1 := by
  rw [ButcherTableau.rowSumNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin 3 ↦ ∑ j : Fin 3, ‖shuOsherRK3Tableau.matrix i j‖₊) =
      (1 : ℝ≥0) := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · rw [Fin.sum_univ_three]
      fin_cases i <;>
        simp [shuOsherRK3Tableau_matrix_of_le, shuOsherRK3Tableau_matrix_one_zero,
          shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one]
      norm_num
    · have h1 := Finset.le_sup (f := fun i : Fin 3 ↦ ∑ j : Fin 3, ‖shuOsherRK3Tableau.matrix i j‖₊)
        (Finset.mem_univ (1 : Fin 3))
      have heq : (∑ j : Fin 3, ‖shuOsherRK3Tableau.matrix 1 j‖₊) = (1 : ℝ≥0) := by
        rw [Fin.sum_univ_three]
        simp [shuOsherRK3Tableau_matrix_of_le, shuOsherRK3Tableau_matrix_one_zero]
      exact heq ▸ h1
  rw [hsup]; rfl

theorem shuOsherRK3Tableau_weightNorm : shuOsherRK3Tableau.weightNorm = 1 := by
  rw [ButcherTableau.weightNorm_def, Fin.sum_univ_three]
  simp only [shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
    shuOsherRK3Tableau_weights_two]
  norm_num

/-- On the contraction regime `|τ| * L ≤ θ < 1`, `rkStepFamily shuOsherRK3Tableau` agrees with
the 3-stage explicit Shu–Osher recursion `shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta`. -/
theorem rkStepFamily_shuOsherRK3Tableau_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → E} {L θ τ : ℝ}
    (hf : ∀ u w : E, ‖v u - v w‖ ≤ L * ‖u - w‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hτ : |τ| * L ≤ θ) (y : E) :
    rkStepFamily shuOsherRK3Tableau v hf hL hθ τ y =
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta v τ y 3 := by
  have hτ' : |τ| * shuOsherRK3Tableau.rowSumNorm * L ≤ θ := by
    simpa [shuOsherRK3Tableau_rowSumNorm] using hτ
  rw [rkStepFamily_eq_rkStep _ _ _ _ _ hτ' y, ButcherTableau.rkStep_def]
  dsimp only
  have hst : shuOsherRK3Tableau.stages hf hL hθ hτ' y =
      fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta v τ y i :=
    (shuOsherRK3Tableau.eq_stages_of_isStageSolution hf hL hθ hτ'
      (shuOsherRK3Tableau_isStageSolution v τ y)).symm
  rw [hst, shuOsherStages_three_eq_stageOut]

/-- Concrete convergence and stability bound for `shuOsherRK3Tableau` applied to the
slope-matched multi-gene logistic ODE system on all of `V → ℝ`. -/
theorem multiGeneLogisticMatched_shuOsherRK3_convergence {V : Type*} [Fintype V]
    (κ γ θ : V → ℝ) (n_exp : ℝ) (rules : V → PropFormula V)
    {θc h₀ C_loc Horizon h : ℝ} {m : ℕ} (y₀ x₀ : V → ℝ)
    (hθc : θc ∈ Set.Ico (0 : ℝ) 1)
    (hh₀ : h₀ * (multiGeneLip κ γ (matchedLam n_exp θ) rules : ℝ) ≤ θc)
    (hC : 0 ≤ C_loc)
    (hloc : ∀ τ ∈ Set.Ioc 0 h₀, ∀ t ∈ Set.Icc 0 (Horizon - τ),
      ‖localTruncationDefect
          (fun Δt z ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
            (multiGeneLogisticMatchedField κ γ θ n_exp rules) Δt z 3)
          (TauCeti.flowOfLipschitz (multiGeneLogisticMatchedField κ γ θ n_exp rules)
            (lipschitzWith_multiGeneLogisticMatchedField κ γ θ n_exp rules))
          τ (TauCeti.flowOfLipschitz (multiGeneLogisticMatchedField κ γ θ n_exp rules)
            (lipschitzWith_multiGeneLogisticMatchedField κ γ θ n_exp rules) t x₀)‖ ≤
        C_loc * τ ^ 4)
    (hh : h ∈ Set.Ioc 0 h₀) (hmT : (m : ℝ) * h ≤ Horizon) :
    let v := multiGeneLogisticMatchedField κ γ θ n_exp rules
    let K : ℝ≥0 := multiGeneLip κ γ (matchedLam n_exp θ) rules
    let hv : LipschitzWith K v := lipschitzWith_multiGeneLogisticMatchedField κ γ θ n_exp rules
    let Λ : ℝ := (K : ℝ) / (1 - θc)
    ‖(fun z ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta v h z 3)^[m] y₀ -
        TauCeti.flowOfLipschitz v hv (m * h) x₀‖ ≤
      Real.exp (Λ * (m * h)) * ‖y₀ - x₀‖ + C_loc * h ^ 3 * gronwallEnvelope Λ (m * h) := by
  intro v K hv Λ
  have heq_step : ∀ τ ∈ Set.Ioc 0 h₀,
      rkStepFamily shuOsherRK3Tableau v
        (fun u w ↦ by simpa [dist_eq_norm] using hv.dist_le_mul u w) K.coe_nonneg hθc τ =
      fun z ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta v τ z 3 := by
    intro τ hτ
    funext z
    exact rkStepFamily_shuOsherRK3Tableau_eq (v := v)
      (fun u w ↦ by simpa [dist_eq_norm] using hv.dist_le_mul u w) K.coe_nonneg hθc
      ((mul_le_mul_of_nonneg_right hτ.2 K.coe_nonneg).trans'
        (by rw [abs_of_pos hτ.1]) |>.trans hh₀)
      z
  have hloc' : ∀ τ ∈ Set.Ioc 0 h₀, ∀ t ∈ Set.Icc 0 (Horizon - τ),
      ‖localTruncationDefect
          (rkStepFamily shuOsherRK3Tableau v
            (fun u w ↦ by simpa [dist_eq_norm] using hv.dist_le_mul u w) K.coe_nonneg hθc)
          (TauCeti.flowOfLipschitz v hv) τ (TauCeti.flowOfLipschitz v hv t x₀)‖ ≤
        C_loc * τ ^ (3 + 1) := by
    intro τ hτ t ht
    rw [localTruncationDefect_apply, heq_step τ hτ]
    simpa only [localTruncationDefect_apply, show (3 + 1 : ℕ) = 4 from rfl] using hloc τ hτ t ht
  have hconv := multiGeneLogisticMatched_rk_convergence shuOsherRK3Tableau κ γ θ n_exp rules
    y₀ x₀ hθc (by rw [shuOsherRK3Tableau_rowSumNorm, mul_one]; exact hh₀) hC hloc' hh hmT
  dsimp only at hconv
  rwa [shuOsherRK3Tableau_weightNorm, one_mul, heq_step h hh] at hconv

/-! ### 2. Proposition 4.1(i): Exact-`L` Exponential Step Convergence and Order-`p` Bounds -/

/-- Exact-`L` discrete Grönwall global error bound for any one-step method `Φ` satisfying exact
`e^{L h}` step stability and `O(h^{p+1})` local truncation error along a `TauCeti.flowOfLipschitz`
trajectory. -/
theorem norm_iterate_sub_flowOfLipschitz_le_exactLip {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E} {K : NNReal} (hv : LipschitzWith K v)
    {Φ : ℝ → E → E} {L C_loc h : ℝ} {p m : ℕ} (x₀ : E) (hL : 0 < L) (hh : 0 < h)
    (hC : 0 ≤ C_loc) (hstab : ∀ u w : E, ‖Φ h u - Φ h w‖ ≤ Real.exp (L * h) * ‖u - w‖)
    (hloc : ∀ k < m,
      ‖Φ h (TauCeti.flowOfLipschitz v hv (k * h) x₀) -
          TauCeti.flowOfLipschitz v hv ((k + 1) * h) x₀‖ ≤ C_loc * h ^ (p + 1)) :
    ‖(Φ h)^[m] x₀ - TauCeti.flowOfLipschitz v hv (m * h) x₀‖ ≤
      (C_loc / L) * h ^ p * (Real.exp (L * (m * h)) - 1) := by
  let φ := TauCeti.flowOfLipschitz v hv
  have hsum_bound : ∀ k ≤ m,
      ‖(Φ h)^[k] x₀ - φ (k * h) x₀‖ ≤
        C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range k, Real.exp (L * (j * h)) := by
    intro k
    induction k with
    | zero => intro _; simp [φ]
    | succ k ih =>
      intro hkm
      have hflow : φ (((k : ℕ) + 1 : ℕ) * h) x₀ = φ h (φ (k * h) x₀) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm, Flow.map_add]
      have hsplit : (Φ h)^[k + 1] x₀ - φ ((k + 1 : ℕ) * h) x₀ =
          (Φ h ((Φ h)^[k] x₀) - Φ h (φ (k * h) x₀)) +
            (Φ h (φ (k * h) x₀) - φ ((k + 1 : ℕ) * h) x₀) := by
        rw [Function.iterate_succ_apply']; abel
      have hrec : ‖(Φ h)^[k + 1] x₀ - φ ((k + 1 : ℕ) * h) x₀‖ ≤
          Real.exp (L * h) * (C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range k, Real.exp (L * (j * h))) +
            C_loc * h ^ (p + 1) := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add
          ((hstab _ _).trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hkm))
            (Real.exp_pos _).le))
          (by simpa only [Nat.cast_add, Nat.cast_one] using hloc k (Nat.lt_of_succ_le hkm)))
      have hsum_step :
          Real.exp (L * h) * (C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range k, Real.exp (L * (j * h))) +
            C_loc * h ^ (p + 1) =
          C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range (k + 1), Real.exp (L * (j * h)) := by
        rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, mul_add,
          mul_one, mul_left_comm]
        refine congrArg (· + C_loc * h ^ (p + 1)) (congrArg (C_loc * h ^ (p + 1) * ·) ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Real.exp_add]
        congr 1; push_cast; ring
      exact hrec.trans_eq hsum_step
  have htele :
      (Real.exp (L * h) - 1) * ∑ j ∈ Finset.range m, Real.exp (L * (j * h)) =
        Real.exp (L * (m * h)) - 1 := by
    rw [Finset.mul_sum]
    simp_rw [show ∀ j : ℕ, (Real.exp (L * h) - 1) * Real.exp (L * (j * h)) =
        Real.exp (L * (((j + 1 : ℕ) : ℝ) * h)) - Real.exp (L * (j * h)) from fun j ↦ by
      rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; push_cast; ring]
    rw [Finset.sum_range_sub (fun j ↦ Real.exp (L * (j * h))) m, Nat.cast_zero, zero_mul,
      mul_zero, Real.exp_zero]
  have hexp_sub_pos : 0 < Real.exp (L * h) - 1 :=
    lt_of_lt_of_le (mul_pos hL hh) (by linarith [Real.add_one_le_exp (L * h)])
  have hm_nonneg : 0 ≤ Real.exp (L * (m * h)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hL.le (mul_nonneg (Nat.cast_nonneg m) hh.le)))
  have hsum_le :
      h * ∑ j ∈ Finset.range m, Real.exp (L * (j * h)) ≤ (Real.exp (L * (m * h)) - 1) / L := by
    have hdiv : ∑ j ∈ Finset.range m, Real.exp (L * (j * h)) =
        (Real.exp (L * (m * h)) - 1) / (Real.exp (L * h) - 1) :=
      eq_div_of_mul_eq hexp_sub_pos.ne' (by rw [mul_comm]; exact htele)
    rw [hdiv, mul_div_assoc', div_le_div_iff₀ hexp_sub_pos hL]
    nlinarith [Real.add_one_le_exp (L * h)]
  calc ‖(Φ h)^[m] x₀ - φ (m * h) x₀‖
      ≤ C_loc * h ^ p * (h * ∑ j ∈ Finset.range m, Real.exp (L * (j * h))) :=
        (hsum_bound m le_rfl).trans_eq (by rw [pow_succ]; ring)
    _ ≤ C_loc * h ^ p * ((Real.exp (L * (m * h)) - 1) / L) :=
        mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hC (pow_nonneg hh.le p))
    _ = (C_loc / L) * h ^ p * (Real.exp (L * (m * h)) - 1) := by ring

private lemma taylor_exp_le {L h : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h) (m : ℕ) :
    (∑ i ∈ Finset.range m, (L * h) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (L * h) :=
  Real.sum_le_exp_of_nonneg (mul_nonneg hL hh) m

private lemma norm_add_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : 0 ≤ a) (u w x y : E) :
    ‖(u + a • x) - (w + a • y)‖ ≤ ‖u - w‖ + a * ‖x - y‖ := by
  rw [show (u + a • x) - (w + a • y) = (u - w) + a • (x - y) by module]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha])

/-- Explicit stage and step-update formula for `classicRK4Tableau`. -/
theorem classicRK4_explicitStep_formula {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (h : ℝ) (z : E) :
    let Y₁ := z + (h / 2) • v z
    let Y₂ := z + (h / 2) • v Y₁
    let Y₃ := z + h • v Y₂
    classicRK4Tableau.explicitStages v h z 1 = Y₁ ∧
      classicRK4Tableau.explicitStages v h z 2 = Y₂ ∧
      classicRK4Tableau.explicitStages v h z 3 = Y₃ ∧
      classicRK4Tableau.explicitStep v h z =
        z + h • ((1 / 6 : ℝ) • v z + (1 / 3 : ℝ) • v Y₁ + (1 / 3 : ℝ) • v Y₂ +
          (1 / 6 : ℝ) • v Y₃) := by
  have hs1 : classicRK4Tableau.explicitStages v h z 1 = z + (h / 2) • v z := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
    simp [classicRK4Tableau_matrix_apply, ButcherTableau.explicitStages_zero]
    module
  have hs2 : classicRK4Tableau.explicitStages v h z 2 =
      z + (h / 2) • v (z + (h / 2) • v z) := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
    simp [classicRK4Tableau_matrix_apply, hs1]
    module
  have hs3 : classicRK4Tableau.explicitStages v h z 3 =
      z + h • v (z + (h / 2) • v (z + (h / 2) • v z)) := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
    simp [classicRK4Tableau_matrix_apply, hs2]
  refine ⟨hs1, hs2, hs3, ?_⟩
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_four]
  simp only [classicRK4Tableau_weights_apply, ButcherTableau.explicitStages_zero,
    show (0 : Fin 4).1 = 0 from rfl, show (1 : Fin 4).1 = 1 from rfl,
    show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl, hs1, hs2, hs3]

/-- Exact exponential Lipschitz stability for Forward Euler (`1 + L h ≤ exp (L h)`). -/
theorem explicitStep_norm_sub_le_exp_forwardEuler {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u w : E, ‖v u - v w‖ ≤ L * ‖u - w‖) {h : ℝ} (hh : 0 ≤ h) (u w : E) :
    ‖forwardEulerTableau.explicitStep v h u - forwardEulerTableau.explicitStep v h w‖ ≤
      Real.exp (L * h) * ‖u - w‖ := by
  have hstep : ∀ z : E, forwardEulerTableau.explicitStep v h z = z + h • v z := fun z ↦ by
    rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_one,
      forwardEulerTableau_weights_apply, one_smul, ButcherTableau.explicitStages_zero]
  rw [hstep u, hstep w]
  have htri : ‖(u + h • v u) - (w + h • v w)‖ ≤ (1 + L * h) * ‖u - w‖ := by
    linarith [norm_add_smul_sub_le hh u w (v u) (v w), mul_le_mul_of_nonneg_left (hf u w) hh]
  have hexp := taylor_exp_le hL hh 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hexp
  norm_num at hexp
  exact htri.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))

/-- Exact exponential Lipschitz stability for Explicit Midpoint
(`1 + L h + (L h)^2 / 2 ≤ exp (L h)`). -/
theorem explicitStep_norm_sub_le_exp_explicitMidpoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u w : E, ‖v u - v w‖ ≤ L * ‖u - w‖) {h : ℝ} (hh : 0 ≤ h) (u w : E) :
    ‖explicitMidpointTableau.explicitStep v h u -
        explicitMidpointTableau.explicitStep v h w‖ ≤
      Real.exp (L * h) * ‖u - w‖ := by
  let Y₁ : E → E := fun z ↦ z + (h / 2) • v z
  have hstep : ∀ z : E, explicitMidpointTableau.explicitStep v h z = z + h • v (Y₁ z) := fun z ↦ by
    have hY₁ : explicitMidpointTableau.explicitStages v h z 1 = Y₁ z := by
      rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_two]
      simp [explicitMidpointTableau_matrix_one_zero, ButcherTableau.explicitStages_zero, Y₁]
      module
    rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_two,
      explicitMidpointTableau_weights_zero, explicitMidpointTableau_weights_one, zero_smul,
      zero_add, one_smul, hY₁]
  have hv₁ : ‖v (Y₁ u) - v (Y₁ w)‖ ≤ L * ((1 + L * h / 2) * ‖u - w‖) :=
    (hf _ _).trans (mul_le_mul_of_nonneg_left
      (by linarith [norm_add_smul_sub_le (by positivity : 0 ≤ h / 2) u w (v u) (v w),
        mul_le_mul_of_nonneg_left (hf u w) (by positivity : 0 ≤ h / 2)]) hL)
  have htri : ‖(u + h • v (Y₁ u)) - (w + h • v (Y₁ w))‖ ≤
      (1 + L * h + (L * h) ^ 2 / 2) * ‖u - w‖ := by
    have h1 := norm_add_smul_sub_le hh u w (v (Y₁ u)) (v (Y₁ w))
    have h2 := mul_le_mul_of_nonneg_left hv₁ hh
    linarith [show h * (L * ((1 + L * h / 2) * ‖u - w‖)) =
      (L * h + (L * h) ^ 2 / 2) * ‖u - w‖ by ring]
  have hexp := taylor_exp_le hL hh 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hexp
  norm_num at hexp
  rw [hstep u, hstep w]
  exact htri.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Exact exponential Lipschitz stability for Explicit Heun
(`1 + L h + (L h)^2 / 2 ≤ exp (L h)`). -/
theorem explicitStep_norm_sub_le_exp_heun {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u w : E, ‖v u - v w‖ ≤ L * ‖u - w‖) {h : ℝ} (hh : 0 ≤ h) (u w : E) :
    ‖heunTableau.explicitStep v h u - heunTableau.explicitStep v h w‖ ≤
      Real.exp (L * h) * ‖u - w‖ := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp
  rw [heunTableau_explicitStep_eq_heunStep, heunTableau_explicitStep_eq_heunStep]
  have hsub := (heun_hasLipschitzIncrement hL hf h).norm_sub_le ⟨hh_pos, le_rfl⟩ u w
  have hexp := taylor_exp_le hL hh 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hexp
  norm_num at hexp
  rw [show 1 + h * (L + h * L ^ 2 / 2) = 1 + L * h + (L * h) ^ 2 / 2 by ring] at hsub
  exact hsub.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Exact exponential Lipschitz stability for Shu–Osher RK3
(`1 + L h + (L h)^2 / 2 + (L h)^3 / 6 ≤ exp (L h)`). -/
theorem explicitStep_norm_sub_le_exp_shuOsherRK3 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u w : E, ‖v u - v w‖ ≤ L * ‖u - w‖) {h : ℝ} (hh : 0 ≤ h) (u w : E) :
    ‖shuOsherRK3Tableau.explicitStep v h u - shuOsherRK3Tableau.explicitStep v h w‖ ≤
      Real.exp (L * h) * ‖u - w‖ := by
  let Y₁ : E → E := fun z ↦ z + h • v z
  let Y₂ : E → E := fun z ↦ z + (h / 4) • (v z + v (Y₁ z))
  have hY₁ : ∀ z, shuOsherRK3Tableau.explicitStages v h z 1 = Y₁ z := fun z ↦ by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_three]
    simp [shuOsherRK3Tableau_matrix_one_zero, ButcherTableau.explicitStages_zero, Y₁]
  have hY₂ : ∀ z, shuOsherRK3Tableau.explicitStages v h z 2 = Y₂ z := fun z ↦ by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_three]
    simp [shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
      ButcherTableau.explicitStages_zero, hY₁, Y₂]; module
  have hstep : ∀ z, shuOsherRK3Tableau.explicitStep v h z =
      z + h • ((1 / 6 : ℝ) • v z + (1 / 6 : ℝ) • v (Y₁ z) + (2 / 3 : ℝ) • v (Y₂ z)) := fun z ↦ by
    rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_three]
    simp [shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
      shuOsherRK3Tableau_weights_two, ButcherTableau.explicitStages_zero, hY₁, hY₂]
  have hv₁ : ‖v (Y₁ u) - v (Y₁ w)‖ ≤ L * ((1 + L * h) * ‖u - w‖) :=
    (hf _ _).trans (mul_le_mul_of_nonneg_left (by
      linarith [norm_add_smul_sub_le hh u w (v u) (v w), mul_le_mul_of_nonneg_left (hf u w) hh]) hL)
  have hv₂ : ‖v (Y₂ u) - v (Y₂ w)‖ ≤ L * ((1 + L * h / 2 + (L * h) ^ 2 / 4) * ‖u - w‖) := by
    have hsum : ‖(v u + v (Y₁ u)) - (v w + v (Y₁ w))‖ ≤
        (2 * L + L ^ 2 * h) * ‖u - w‖ := by
      rw [show (v u + v (Y₁ u)) - (v w + v (Y₁ w)) = (v u - v w) + (v (Y₁ u) - v (Y₁ w)) by abel]
      have h1 := (norm_add_le _ _).trans (add_le_add (hf u w) hv₁)
      linarith
    have hY₂_lip : ‖Y₂ u - Y₂ w‖ ≤ (1 + L * h / 2 + (L * h) ^ 2 / 4) * ‖u - w‖ := by
      have h1 := norm_add_smul_sub_le (by positivity : 0 ≤ h / 4) u w (v u + v (Y₁ u))
        (v w + v (Y₁ w))
      have h2 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ h / 4)
      linarith [show (h / 4) * ((2 * L + L ^ 2 * h) * ‖u - w‖) =
        (L * h / 2 + (L * h) ^ 2 / 4) * ‖u - w‖ by ring]
    exact (hf _ _).trans (mul_le_mul_of_nonneg_left hY₂_lip hL)
  have hinc : ‖((1 / 6 : ℝ) • v u + (1 / 6 : ℝ) • v (Y₁ u) + (2 / 3 : ℝ) • v (Y₂ u)) -
      ((1 / 6 : ℝ) • v w + (1 / 6 : ℝ) • v (Y₁ w) + (2 / 3 : ℝ) • v (Y₂ w))‖ ≤
      (L + L * (L * h) / 2 + L * (L * h) ^ 2 / 6) * ‖u - w‖ := by
    rw [show ((1 / 6 : ℝ) • v u + (1 / 6 : ℝ) • v (Y₁ u) + (2 / 3 : ℝ) • v (Y₂ u)) -
        ((1 / 6 : ℝ) • v w + (1 / 6 : ℝ) • v (Y₁ w) + (2 / 3 : ℝ) • v (Y₂ w)) =
      (1 / 6 : ℝ) • (v u - v w) + (1 / 6 : ℝ) • (v (Y₁ u) - v (Y₁ w)) +
        (2 / 3 : ℝ) • (v (Y₂ u) - v (Y₂ w)) by module]
    have htri : ‖(1 / 6 : ℝ) • (v u - v w) + (1 / 6 : ℝ) • (v (Y₁ u) - v (Y₁ w)) +
        (2 / 3 : ℝ) • (v (Y₂ u) - v (Y₂ w))‖ ≤
        (1 / 6 : ℝ) * ‖v u - v w‖ + (1 / 6 : ℝ) * ‖v (Y₁ u) - v (Y₁ w)‖ +
          (2 / 3 : ℝ) * ‖v (Y₂ u) - v (Y₂ w)‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)])
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)])))
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]))
    have hvu := hf u w
    linarith [show (1 / 6 : ℝ) * (L * ‖u - w‖) + (1 / 6 : ℝ) * (L * ((1 + L * h) * ‖u - w‖)) +
      (2 / 3 : ℝ) * (L * ((1 + L * h / 2 + (L * h) ^ 2 / 4) * ‖u - w‖)) =
      (L + L * (L * h) / 2 + L * (L * h) ^ 2 / 6) * ‖u - w‖ by ring]
  have hexp := taylor_exp_le hL hh 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hexp
  norm_num at hexp
  rw [hstep u, hstep w]
  refine (norm_add_smul_sub_le hh u w _ _).trans ?_
  have h2 := mul_le_mul_of_nonneg_left hinc hh
  have hpoly : ‖u - w‖ + h * ((L + L * (L * h) / 2 + L * (L * h) ^ 2 / 6) * ‖u - w‖) =
      (1 + L * h + (L * h) ^ 2 / 2 + (L * h) ^ 3 / 6) * ‖u - w‖ := by ring
  linarith [mul_le_mul_of_nonneg_right (by linarith :
    1 + L * h + (L * h) ^ 2 / 2 + (L * h) ^ 3 / 6 ≤ Real.exp (L * h)) (norm_nonneg (u - w))]

/-- Exact exponential Lipschitz stability for Classical RK4
(`1 + L h + (L h)^2 / 2 + (L h)^3 / 6 + (L h)^4 / 24 ≤ exp (L h)`). -/
theorem explicitStep_norm_sub_le_exp_classicRK4 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u w : E, ‖v u - v w‖ ≤ L * ‖u - w‖) {h : ℝ} (hh : 0 ≤ h) (u w : E) :
    ‖classicRK4Tableau.explicitStep v h u - classicRK4Tableau.explicitStep v h w‖ ≤
      Real.exp (L * h) * ‖u - w‖ := by
  let Y₁ : E → E := fun z ↦ z + (h / 2) • v z
  let Y₂ : E → E := fun z ↦ z + (h / 2) • v (Y₁ z)
  let Y₃ : E → E := fun z ↦ z + h • v (Y₂ z)
  have hv₁ : ‖v (Y₁ u) - v (Y₁ w)‖ ≤ L * ((1 + L * h / 2) * ‖u - w‖) :=
    (hf _ _).trans (mul_le_mul_of_nonneg_left
      (by linarith [norm_add_smul_sub_le (by positivity : 0 ≤ h / 2) u w (v u) (v w),
        mul_le_mul_of_nonneg_left (hf u w) (by positivity : 0 ≤ h / 2)]) hL)
  have hv₂ : ‖v (Y₂ u) - v (Y₂ w)‖ ≤ L * ((1 + L * h / 2 + (L * h) ^ 2 / 4) * ‖u - w‖) :=
    (hf _ _).trans (mul_le_mul_of_nonneg_left (by
      have h1 := norm_add_smul_sub_le (by positivity : 0 ≤ h / 2) u w (v (Y₁ u)) (v (Y₁ w))
      have h2 := mul_le_mul_of_nonneg_left hv₁ (by positivity : 0 ≤ h / 2)
      linarith [show (h / 2) * (L * ((1 + L * h / 2) * ‖u - w‖)) =
        (L * h / 2 + (L * h) ^ 2 / 4) * ‖u - w‖ by ring]) hL)
  have hv₃ : ‖v (Y₃ u) - v (Y₃ w)‖ ≤
      L * ((1 + L * h + (L * h) ^ 2 / 2 + (L * h) ^ 3 / 4) * ‖u - w‖) :=
    (hf _ _).trans (mul_le_mul_of_nonneg_left (by
      have h1 := norm_add_smul_sub_le hh u w (v (Y₂ u)) (v (Y₂ w))
      have h2 := mul_le_mul_of_nonneg_left hv₂ hh
      linarith [show h * (L * ((1 + L * h / 2 + (L * h) ^ 2 / 4) * ‖u - w‖)) =
        (L * h + (L * h) ^ 2 / 2 + (L * h) ^ 3 / 4) * ‖u - w‖ by ring]) hL)
  have hinc : ‖((1 / 6 : ℝ) • v u + (1 / 3 : ℝ) • v (Y₁ u) + (1 / 3 : ℝ) • v (Y₂ u) +
        (1 / 6 : ℝ) • v (Y₃ u)) - ((1 / 6 : ℝ) • v w + (1 / 3 : ℝ) • v (Y₁ w) +
        (1 / 3 : ℝ) • v (Y₂ w) + (1 / 6 : ℝ) • v (Y₃ w))‖ ≤
      (L + L * (L * h) / 2 + L * (L * h) ^ 2 / 6 + L * (L * h) ^ 3 / 24) * ‖u - w‖ := by
    rw [show ((1 / 6 : ℝ) • v u + (1 / 3 : ℝ) • v (Y₁ u) + (1 / 3 : ℝ) • v (Y₂ u) +
          (1 / 6 : ℝ) • v (Y₃ u)) - ((1 / 6 : ℝ) • v w + (1 / 3 : ℝ) • v (Y₁ w) +
          (1 / 3 : ℝ) • v (Y₂ w) + (1 / 6 : ℝ) • v (Y₃ w)) =
        ((1 / 6 : ℝ) • (v u - v w) + (1 / 3 : ℝ) • (v (Y₁ u) - v (Y₁ w)) +
          (1 / 3 : ℝ) • (v (Y₂ u) - v (Y₂ w))) + (1 / 6 : ℝ) • (v (Y₃ u) - v (Y₃ w)) by module]
    have htri : ‖((1 / 6 : ℝ) • (v u - v w) + (1 / 3 : ℝ) • (v (Y₁ u) - v (Y₁ w)) +
          (1 / 3 : ℝ) • (v (Y₂ u) - v (Y₂ w))) + (1 / 6 : ℝ) • (v (Y₃ u) - v (Y₃ w))‖ ≤
        (1 / 6 : ℝ) * ‖v u - v w‖ + (1 / 3 : ℝ) * ‖v (Y₁ u) - v (Y₁ w)‖ +
          (1 / 3 : ℝ) * ‖v (Y₂ u) - v (Y₂ w)‖ + (1 / 6 : ℝ) * ‖v (Y₃ u) - v (Y₃ w)‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)])
          (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)])))
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)])))
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]))
    have hvu := hf u w
    linarith [show (1 / 6 : ℝ) * (L * ‖u - w‖) + (1 / 3 : ℝ) * (L * ((1 + L * h / 2) * ‖u - w‖)) +
      (1 / 3 : ℝ) * (L * ((1 + L * h / 2 + (L * h) ^ 2 / 4) * ‖u - w‖)) +
      (1 / 6 : ℝ) * (L * ((1 + L * h + (L * h) ^ 2 / 2 + (L * h) ^ 3 / 4) * ‖u - w‖)) =
      (L + L * (L * h) / 2 + L * (L * h) ^ 2 / 6 + L * (L * h) ^ 3 / 24) * ‖u - w‖ by ring]
  have hexp := taylor_exp_le hL hh 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hexp
  norm_num at hexp
  rw [(classicRK4_explicitStep_formula v h u).2.2.2, (classicRK4_explicitStep_formula v h w).2.2.2]
  refine (norm_add_smul_sub_le hh u w _ _).trans ?_
  have h2 := mul_le_mul_of_nonneg_left hinc hh
  have hpoly : ‖u - w‖ +
      h * ((L + L * (L * h) / 2 + L * (L * h) ^ 2 / 6 + L * (L * h) ^ 3 / 24) * ‖u - w‖) =
      (1 + L * h + (L * h) ^ 2 / 2 + (L * h) ^ 3 / 6 + (L * h) ^ 4 / 24) * ‖u - w‖ := by ring
  linarith [mul_le_mul_of_nonneg_right (by linarith :
    1 + L * h + (L * h) ^ 2 / 2 + (L * h) ^ 3 / 6 + (L * h) ^ 4 / 24 ≤ Real.exp (L * h))
    (norm_nonneg (u - w))]

end Papers.arxiv_2605_01056
