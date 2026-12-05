module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naratip Santitissadeekorn,
   "Negative-binomial ensemble filtering for discrete-time Hawkes network reconstruction",
   arXiv:2610.22742 (v1), https://arxiv.org/abs/2610.22742. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22742.Model
public import Papers.arxiv_2610_22742.Process
public import Papers.arxiv_2610_22742.SpectralStability

import PaperLib.Probability.Moments.ConditionalCovariance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# First- and Second-Moment Stability of the Discrete-Time NB-Hawkes Process

Formalizes Proposition 1 (`prop:stability`), Appendix A (`app:stability_proof`), and the lag-`h`
count autocovariance identity (`nbhawkes.tex:262`) for `IsNBHawkesProcess` under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2610.22742».processMean`, `Papers.«arxiv-2610.22742».processSecondMoment`,
  `Papers.«arxiv-2610.22742».processCov`, `Papers.«arxiv-2610.22742».crossCov`: unconditional mean
  vector, uncentred second-moment matrix, covariance matrix, and cross-covariance matrix.
* `Papers.«arxiv-2610.22742».IsNBHawkesProcess.integrable_step`,
  `Papers.«arxiv-2610.22742».IsNBHawkesProcess.memLp_two_step`: propagation of first and second
  moments from step `0` to all steps `k : ℕ`.
* `Papers.«arxiv-2610.22742».IsNBHawkesProcess.processMean_succ`,
  `Papers.«arxiv-2610.22742».IsNBHawkesProcess.processSecondMoment_succ`,
  `Papers.«arxiv-2610.22742».IsNBHawkesProcess.processCov_succ`: exact one-step affine recursions
  for `m_k`, `Q_k`, and `Σ_k`.
* `Papers.«arxiv-2610.22742».IsNBHawkesProcess.tendsto_processMean_of_perronRoot_lt_one`,
  `Papers.«arxiv-2610.22742».IsNBHawkesProcess.tendsto_processMean_of_rowSum`,
  `Papers.«arxiv-2610.22742».IsNBHawkesProcess.perronRoot_lt_one_of_tendsto_processMean`,
  `Papers.«arxiv-2610.22742».IsNBHawkesProcess.perronRoot_lt_one_of_isStrictlyStationary`:
  Proposition 1(i) (`prop:stability(i)`).
* `Papers.«arxiv-2610.22742».IsNBHawkesProcess.tendsto_processCov_of_perronRoot_lt_one`,
  `Papers.«arxiv-2610.22742».IsNBHawkesProcess.tendsto_processCov_of_rowSum`,
  `Papers.«arxiv-2610.22742».IsNBHawkesProcess.tendsto_norm_processCov_atTop_of_perronRoot_ge_one`,
  `Papers.«arxiv-2610.22742».IsNBHawkesProcess.prop_stability_iff`:
  Proposition 1(ii) (`prop:stability(ii)`), necessity under convergence and strict stationarity,
  and the bundled stability characterization.
* `Papers.«arxiv-2610.22742».IsNBHawkesProcess.cov_count_lag`: lag-`h` count autocovariance
  `Cov(Y_{k+h}, Y_k) = G^(h-1) * Cov(M_{k+1}, Y_k)` for `h ≥ 1`.

## Source correspondence

* `arXiv:2610.22742v1`, Section `sec:stability` (`prop:stability`, `eq:first_order`,
  `eq:second_order_exact`, `eq:second_order_row`, `nbhawkes.tex:129-150`).
* `arXiv:2610.22742v1`, Section `sec:dispersion` (`nbhawkes.tex:262`).
* `arXiv:2610.22742v1`, Appendix `app:stability_proof` (`eq:app_mean_limit`,
  `eq:app_Sigma_recursion`, `eq:app_L_C`, `eq:app_L_operator`, `eq:app_Q_recursion`,
  `eq:app_z_w`, `eq:app_z_perron`, `nbhawkes.tex:641-741`).
-/

public section

namespace Papers.arxiv_2610_22742

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius

/-! ### Process moments, uncentred second moments, and covariances -/

/-- Unconditional mean vector `m_k = \mathbb{E}[\bm M_k]` at step `k`. -/
noncomputable def processMean {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℕ → Ω → Fin m → ℝ) (k : ℕ) (i : Fin m) : ℝ :=
  ∫ ω, M k ω i ∂P

theorem processMean_def {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℕ → Ω → Fin m → ℝ) (k : ℕ) :
    processMean P M k = fun i ↦ ∫ ω, M k ω i ∂P := by
  rfl

@[simp]
theorem processMean_apply {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℕ → Ω → Fin m → ℝ) (k : ℕ) (i : Fin m) :
    processMean P M k i = ∫ ω, M k ω i ∂P := by
  rfl

/-- Uncentred second-moment matrix `Q_k = \mathbb{E}[\bm M_k \bm M_k^\top]` at step `k`. -/
noncomputable def processSecondMoment {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℕ → Ω → Fin m → ℝ) (k : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, M k ω i * M k ω j ∂P

theorem processSecondMoment_def {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℕ → Ω → Fin m → ℝ) (k : ℕ) :
    processSecondMoment P M k = Matrix.of fun i j ↦ ∫ ω, M k ω i * M k ω j ∂P := by
  rfl

@[simp]
theorem processSecondMoment_apply {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℕ → Ω → Fin m → ℝ) (k : ℕ) (i j : Fin m) :
    processSecondMoment P M k i j = ∫ ω, M k ω i * M k ω j ∂P := by
  rfl

/-- Covariance matrix `\Sigma_k = \mathrm{Cov}(\bm M_k)` at step `k`. -/
noncomputable def processCov {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℕ → Ω → Fin m → ℝ) (k : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    ∫ ω, (M k ω i - processMean P M k i) * (M k ω j - processMean P M k j) ∂P

theorem processCov_def {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℕ → Ω → Fin m → ℝ) (k : ℕ) :
    processCov P M k =
      Matrix.of fun i j ↦
        ∫ ω, (M k ω i - processMean P M k i) * (M k ω j - processMean P M k j) ∂P := by
  rfl

@[simp]
theorem processCov_apply {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℕ → Ω → Fin m → ℝ) (k : ℕ) (i j : Fin m) :
    processCov P M k i j =
      ∫ ω, (M k ω i - processMean P M k i) * (M k ω j - processMean P M k j) ∂P := by
  rfl

/-- Cross-covariance matrix `\mathrm{Cov}(X, Z)` with `(i, j)`-entry
`\mathrm{Cov}(X_i, Z_j)` for random vectors `X, Z : Ω → Fin m → ℝ`. -/
noncomputable def crossCov {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Z : Ω → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ covariance (fun ω ↦ X ω i) (fun ω ↦ Z ω j) P

theorem crossCov_def {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Z : Ω → Fin m → ℝ) :
    crossCov P X Z = Matrix.of fun i j ↦ covariance (fun ω ↦ X ω i) (fun ω ↦ Z ω j) P := by
  rfl

@[simp]
theorem crossCov_apply {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Z : Ω → Fin m → ℝ) (i j : Fin m) :
    crossCov P X Z i j = covariance (fun ω ↦ X ω i) (fun ω ↦ Z ω j) P := by
  rfl

theorem processCov_eq_crossCov_self {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℕ → Ω → Fin m → ℝ) (k : ℕ) :
    processCov P M k = crossCov P (M k) (M k) := by
  ext i j
  rfl

/-- Identity `\Sigma_k = Q_k - \bm m_k \bm m_k^\top` under finite second moments
(`nbhawkes.tex:684`). -/
theorem processCov_eq_secondMoment_sub_vecMulVec {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ → Ω → Fin m → ℝ} {k : ℕ}
    (hM : ∀ i, MemLp (fun ω ↦ M k ω i) 2 P) :
    processCov P M k =
      processSecondMoment P M k - Matrix.vecMulVec (processMean P M k) (processMean P M k) := by
  ext i j
  rw [processCov_apply, Matrix.sub_apply, processSecondMoment_apply, Matrix.vecMulVec_apply,
    processMean_apply, processMean_apply]
  exact covariance_eq_sub (hM i) (hM j)

theorem processMean_nonneg {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ → Ω → Fin m → ℝ} {k : ℕ}
    (hM : ∀ᵐ ω ∂P, ∀ i, 0 ≤ M k ω i) (i : Fin m) :
    0 ≤ processMean P M k i :=
  integral_nonneg_of_ae (hM.mono fun _ hω ↦ hω i)

theorem processSecondMoment_nonneg {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ → Ω → Fin m → ℝ} {k : ℕ}
    (hM : ∀ᵐ ω ∂P, ∀ i, 0 ≤ M k ω i) (i j : Fin m) :
    0 ≤ processSecondMoment P M k i j :=
  integral_nonneg_of_ae (hM.mono fun _ hω ↦ mul_nonneg (hω i) (hω j))

theorem processCov_diag_nonneg {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℕ → Ω → Fin m → ℝ) (k : ℕ) (i : Fin m) :
    0 ≤ processCov P M k i i :=
  integral_nonneg fun ω ↦ mul_self_nonneg (M k ω i - processMean P M k i)

/-! ### First- and second-moment propagation from step `0` -/

private theorem integrable_Y_of_integrable_M {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (k : ℕ)
    (hMk : ∀ i, Integrable (fun ω ↦ M k ω i) P) (i : Fin m) :
    Integrable (fun ω ↦ (Y k ω i : ℝ)) P := by
  have hYk_meas : Measurable (Y k) := (h.measurable_Y k).mono (h.filtration_le (k + 1)) le_rfl
  have hYi_meas : Measurable fun ω ↦ (Y k ω i : ℝ) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      ((measurable_pi_apply i).comp hYk_meas)
  have hset := h.setLIntegral_Y k MeasurableSet.univ (fun y : Fin m → ℕ ↦ ENNReal.ofReal (y i : ℝ))
  rw [setLIntegral_univ, setLIntegral_univ] at hset
  have hker : ∀ x : Fin m → ℝ, (∀ j, 0 ≤ x j) →
      (∫⁻ y, ENNReal.ofReal (y i : ℝ) ∂nbCountKernel m r x) = ENNReal.ofReal (x i) := by
    intro x hx
    have hmap : (nbCountKernel m r x).map (Function.eval i) = nbObsMeasure r (x i) :=
      nbCountKernel_map_eval r x i
    have hint : Integrable (fun y : Fin m → ℕ ↦ (y i : ℝ)) (nbCountKernel m r x) := by
      have hobs :
          Integrable (fun n : ℕ ↦ (n : ℝ)) ((nbCountKernel m r x).map (Function.eval i)) := by
        rw [hmap]
        exact (memLp_two_nbObsMeasure hr (hx i)).integrable one_le_two
      exact (integrable_map_measure (by fun_prop) (measurable_pi_apply i).aemeasurable).mp hobs
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _), integral_eval_nbCountKernel hr hx i]
  have hae : (fun ω ↦ ∫⁻ y, ENNReal.ofReal (y i : ℝ) ∂nbCountKernel m r (M k ω)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (M k ω i) :=
    (h.ae_nonneg_M hΔt hdom k).mono fun ω hω ↦ hker (M k ω) hω
  have hfin : (∫⁻ ω, ‖(Y k ω i : ℝ)‖ₑ ∂P) < ⊤ := by
    have heq : (fun ω ↦ ‖(Y k ω i : ℝ)‖ₑ) = fun ω ↦ ENNReal.ofReal (Y k ω i : ℝ) := by
      funext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [heq, hset, lintegral_congr_ae hae]
    have heqM : (fun ω ↦ ENNReal.ofReal (M k ω i)) =ᵐ[P] fun ω ↦ ‖M k ω i‖ₑ :=
      (h.ae_nonneg_M hΔt hdom k).mono fun ω hω ↦ by
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hω i)]
    rw [lintegral_congr_ae heqM]
    exact (hMk i).hasFiniteIntegral
  exact ⟨hYi_meas.aestronglyMeasurable, hfin⟩

private theorem memLp_two_Y_of_memLp_two_M {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (k : ℕ)
    (hMk : ∀ i, MemLp (fun ω ↦ M k ω i) 2 P) (i : Fin m) :
    MemLp (fun ω ↦ (Y k ω i : ℝ)) 2 P := by
  have hset := h.setLIntegral_Y k MeasurableSet.univ
    (fun y : Fin m → ℕ ↦ ENNReal.ofReal ((y i : ℝ) ^ 2))
  rw [setLIntegral_univ, setLIntegral_univ] at hset
  have hker : ∀ x : Fin m → ℝ, (∀ j, 0 ≤ x j) →
      (∫⁻ y, ENNReal.ofReal ((y i : ℝ) ^ 2) ∂nbCountKernel m r x) =
        ENNReal.ofReal (x i + x i ^ 2 / r + x i ^ 2) := by
    intro x hx
    have hmap : (nbCountKernel m r x).map (Function.eval i) = nbObsMeasure r (x i) :=
      nbCountKernel_map_eval r x i
    have hint : Integrable (fun y : Fin m → ℕ ↦ (y i : ℝ) ^ 2) (nbCountKernel m r x) := by
      have hobs :
          Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) ((nbCountKernel m r x).map (Function.eval i)) := by
        rw [hmap]
        exact (memLp_two_nbObsMeasure hr (hx i)).integrable_sq
      exact (integrable_map_measure
        (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ) ^ 2)).aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp hobs
    have himap : (∫ n : ℕ, (n : ℝ) ^ 2 ∂(nbCountKernel m r x).map (Function.eval i)) =
        ∫ y : Fin m → ℕ, (y i : ℝ) ^ 2 ∂nbCountKernel m r x :=
      integral_map (measurable_pi_apply i).aemeasurable
        (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ) ^ 2)).aestronglyMeasurable
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), ← himap, hmap,
      integral_sq_nbObsMeasure hr (hx i)]
  have hae : (fun ω ↦ ∫⁻ y, ENNReal.ofReal ((y i : ℝ) ^ 2) ∂nbCountKernel m r (M k ω)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (M k ω i + M k ω i ^ 2 / r + M k ω i ^ 2) :=
    (h.ae_nonneg_M hΔt hdom k).mono fun ω hω ↦ hker (M k ω) hω
  have hquad_int : Integrable (fun ω ↦ M k ω i + M k ω i ^ 2 / r + M k ω i ^ 2) P :=
    ((hMk i).integrable one_le_two).add ((hMk i).integrable_sq.div_const r) |>.add
      (hMk i).integrable_sq
  have hlint_lt : (∫⁻ ω, ‖(Y k ω i : ℝ)‖ₑ ^ (2 : ℝ) ∂P) < ⊤ := by
    have heq : (fun ω ↦ ‖(Y k ω i : ℝ)‖ₑ ^ (2 : ℝ)) =
        fun ω ↦ ENNReal.ofReal ((Y k ω i : ℝ) ^ 2) := by
      funext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (Nat.cast_nonneg _) 2]
    rw [heq, hset, lintegral_congr_ae hae]
    have heqQ : (fun ω ↦ ENNReal.ofReal (M k ω i + M k ω i ^ 2 / r + M k ω i ^ 2)) ≤
        fun ω ↦ ‖M k ω i + M k ω i ^ 2 / r + M k ω i ^ 2‖ₑ := fun ω ↦ by
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    exact (lintegral_mono heqQ).trans_lt hquad_int.hasFiniteIntegral
  have hYi_meas : Measurable fun ω ↦ (Y k ω i : ℝ) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      ((measurable_pi_apply i).comp ((h.measurable_Y k).mono (h.filtration_le (k + 1)) le_rfl))
  exact ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num))
    hYi_meas.aestronglyMeasurable).mpr hlint_lt

/-- First-moment integrability propagates from `k = 0` to all steps `k : ℕ`. -/
theorem IsNBHawkesProcess.integrable_step {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, Integrable (fun ω ↦ M 0 ω i) P) (k : ℕ) (i : Fin m) :
    Integrable (fun ω ↦ M k ω i) P ∧ Integrable (fun ω ↦ (Y k ω i : ℝ)) P := by
  have hM_all : ∀ n j, Integrable (fun ω ↦ M n ω j) P := by
    intro n
    induction n with
    | zero => exact hM0
    | succ n ih =>
      intro j
      have hYn : ∀ l, Integrable (fun ω ↦ (Y n ω l : ℝ)) P :=
        integrable_Y_of_integrable_M hΔt hr hdom h n ih
      have hrew : (fun ω ↦ M (n + 1) ω j) = fun ω ↦
          μ j * β j * Δt ^ 2 + (1 - β j * Δt) * M n ω j +
            Δt * ∑ l : Fin m, A j l * (Y n ω l : ℝ) := by
        funext ω
        rw [h.step_eq n ω, hawkesCountMeanStep_apply]
      rw [hrew]
      refine ((integrable_const _).add ((ih j).const_mul _)).add ?_
      exact (integrable_finsetSum Finset.univ fun l _ ↦ (hYn l).const_mul _).const_mul _
  exact ⟨hM_all k i, integrable_Y_of_integrable_M hΔt hr hdom h k (hM_all k) i⟩

/-- Square-integrability (`MemLp 2`) propagates from `k = 0` to all steps `k : ℕ`. -/
theorem IsNBHawkesProcess.memLp_two_step {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, MemLp (fun ω ↦ M 0 ω i) 2 P) (k : ℕ) (i : Fin m) :
    MemLp (fun ω ↦ M k ω i) 2 P ∧ MemLp (fun ω ↦ (Y k ω i : ℝ)) 2 P := by
  have hM_all : ∀ n j, MemLp (fun ω ↦ M n ω j) 2 P := by
    intro n
    induction n with
    | zero => exact hM0
    | succ n ih =>
      intro j
      have hYn : ∀ l, MemLp (fun ω ↦ (Y n ω l : ℝ)) 2 P :=
        memLp_two_Y_of_memLp_two_M hΔt hr hdom h n ih
      have hrew : (fun ω ↦ M (n + 1) ω j) = fun ω ↦
          μ j * β j * Δt ^ 2 + (1 - β j * Δt) * M n ω j +
            Δt * ∑ l : Fin m, A j l * (Y n ω l : ℝ) := by
        funext ω
        rw [h.step_eq n ω, hawkesCountMeanStep_apply]
      rw [hrew]
      refine ((memLp_const _).add ((ih j).const_mul _)).add ?_
      exact (memLp_finsetSum Finset.univ fun l _ ↦ (hYn l).const_mul _).const_mul _
  exact ⟨hM_all k i, memLp_two_Y_of_memLp_two_M hΔt hr hdom h k (hM_all k) i⟩

/-! ### Conditional moment identities and exact one-step moment recursions -/

private theorem condExp_Y_eval_ae {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (k : ℕ) (i : Fin m)
    (hYk : Integrable (fun ω ↦ (Y k ω i : ℝ)) P) :
    P[fun ω ↦ (Y k ω i : ℝ) | ℱ k] =ᵐ[P] fun ω ↦ M k ω i := by
  filter_upwards [h.condExp_Y k (f := fun y : Fin m → ℕ ↦ (y i : ℝ)) hYk,
    h.ae_nonneg_M hΔt hdom k] with ω hce hnn
  rw [hce, integral_eval_nbCountKernel hr hnn i]

private theorem condExp_Y_mul_ae {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (k : ℕ)
    (hYk_lp : ∀ l, MemLp (fun ω ↦ (Y k ω l : ℝ)) 2 P) (i j : Fin m) :
    P[fun ω ↦ (Y k ω i : ℝ) * (Y k ω j : ℝ) | ℱ k] =ᵐ[P]
      fun ω ↦ M k ω i * M k ω j + if i = j then M k ω i + M k ω i ^ 2 / r else 0 := by
  have hint : Integrable (fun ω ↦ (Y k ω i : ℝ) * (Y k ω j : ℝ)) P :=
    (hYk_lp i).integrable_mul (hYk_lp j)
  filter_upwards [h.condExp_Y k (f := fun y : Fin m → ℕ ↦ (y i : ℝ) * (y j : ℝ)) hint,
    h.ae_nonneg_M hΔt hdom k] with ω hce hnn
  rw [hce, integral_mul_nbCountKernel hr hnn i j]

/-- Exact one-step mean recursion `\bm m_{k+1} = \bm\omega + G \bm m_k` (`nbhawkes.tex:646`). -/
theorem IsNBHawkesProcess.processMean_succ {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, Integrable (fun ω ↦ M 0 ω i) P) (k : ℕ) :
    processMean P M (k + 1) =
      hawkesDrift μ β Δt + hawkesMeanMatrix β A Δt *ᵥ processMean P M k := by
  ext i
  have hMk : ∀ j, Integrable (fun ω ↦ M k ω j) P :=
    fun j ↦ (h.integrable_step hΔt hr hdom hM0 k j).1
  have hYk : ∀ j, Integrable (fun ω ↦ (Y k ω j : ℝ)) P :=
    fun j ↦ (h.integrable_step hΔt hr hdom hM0 k j).2
  have hEY : ∀ j, ∫ ω, (Y k ω j : ℝ) ∂P = processMean P M k j := fun j ↦ by
    rw [← integral_condExp (h.filtration_le k),
      integral_congr_ae (condExp_Y_eval_ae hΔt hr hdom h k j (hYk j)), processMean_apply]
  rw [processMean_apply]
  have hrew : (fun ω ↦ M (k + 1) ω i) = fun ω ↦
      μ i * β i * Δt ^ 2 + (1 - β i * Δt) * M k ω i + Δt * ∑ j : Fin m, A i j * (Y k ω j : ℝ) := by
    funext ω
    rw [h.step_eq k ω, hawkesCountMeanStep_apply]
  rw [hrew,
    integral_add (f := fun ω ↦ μ i * β i * Δt ^ 2 + (1 - β i * Δt) * M k ω i)
      (g := fun ω ↦ Δt * ∑ j : Fin m, A i j * (Y k ω j : ℝ))
      ((integrable_const _).add ((hMk i).const_mul _))
      ((integrable_finsetSum Finset.univ fun j _ ↦ (hYk j).const_mul _).const_mul _),
    integral_add (f := fun _ ↦ μ i * β i * Δt ^ 2)
      (g := fun ω ↦ (1 - β i * Δt) * M k ω i)
      (integrable_const _) ((hMk i).const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum (f := fun j ω ↦ A i j * (Y k ω j : ℝ))
      Finset.univ fun j _ ↦ (hYk j).const_mul _]
  simp_rw [integral_const_mul, hEY]
  simp only [Pi.add_apply, hawkesDrift_apply, Matrix.mulVec, dotProduct, hawkesMeanMatrix_apply,
    add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.mul_sum, ← processMean_apply]
  ring_nf

/-- Lower bound `m_{k+1,i} ≥ ω_i > 0` for all `k : ℕ` (`nbhawkes.tex:712`). -/
theorem IsNBHawkesProcess.processMean_succ_ge_drift {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, Integrable (fun ω ↦ M 0 ω i) P) (k : ℕ) (i : Fin m) :
    hawkesDrift μ β Δt i ≤ processMean P M (k + 1) i := by
  rw [h.processMean_succ hΔt hr hdom hM0 k, Pi.add_apply, le_add_iff_nonneg_right, Matrix.mulVec,
    dotProduct]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hawkesMeanMatrix_nonneg hΔt.le hdom i j) ?_
  exact processMean_nonneg (h.ae_nonneg_M hΔt hdom k) j

/-- Affine forcing matrix `H_k` of the uncentred second-moment recursion (`eq:app_Q_recursion`,
`nbhawkes.tex:688`). -/
noncomputable def secondMomentForcing {m : ℕ} (μ β : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ) (mk : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let ω := hawkesDrift μ β Δt
  let G := hawkesMeanMatrix β A Δt
  let Acal := hawkesScaledExcitation A Δt
  Matrix.vecMulVec ω ω + Matrix.vecMulVec ω (G *ᵥ mk) + Matrix.vecMulVec (G *ᵥ mk) ω +
    Acal * Matrix.diagonal mk * Acalᵀ

theorem secondMomentForcing_def {m : ℕ} (μ β : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ) (mk : Fin m → ℝ) :
    secondMomentForcing μ β A Δt mk =
      Matrix.vecMulVec (hawkesDrift μ β Δt) (hawkesDrift μ β Δt) +
        Matrix.vecMulVec (hawkesDrift μ β Δt) (hawkesMeanMatrix β A Δt *ᵥ mk) +
        Matrix.vecMulVec (hawkesMeanMatrix β A Δt *ᵥ mk) (hawkesDrift μ β Δt) +
        hawkesScaledExcitation A Δt * Matrix.diagonal mk * (hawkesScaledExcitation A Δt)ᵀ := by
  rfl

@[simp]
theorem secondMomentForcing_apply {m : ℕ} (μ β : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ) (mk : Fin m → ℝ) (i j : Fin m) :
    secondMomentForcing μ β A Δt mk i j =
      hawkesDrift μ β Δt i * hawkesDrift μ β Δt j +
        hawkesDrift μ β Δt i * (hawkesMeanMatrix β A Δt *ᵥ mk) j +
        (hawkesMeanMatrix β A Δt *ᵥ mk) i * hawkesDrift μ β Δt j +
        ∑ l : Fin m,
          hawkesScaledExcitation A Δt i l * mk l * hawkesScaledExcitation A Δt j l := by
  simp only [secondMomentForcing_def, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba]) (absurd (Finset.mem_univ a))]
  simp

/-- Entrywise lower bound `H_k ≥ \bm\omega \bm\omega^\top` (`nbhawkes.tex:691`). -/
theorem vecMulVec_drift_le_secondMomentForcing {m : ℕ} {μ β : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {Δt : ℝ} (hΔt : 0 < Δt)
    (hdom : MemHawkesDomain μ β A Δt) {mk : Fin m → ℝ} (hmk : ∀ i, 0 ≤ mk i) (i j : Fin m) :
    Matrix.vecMulVec (hawkesDrift μ β Δt) (hawkesDrift μ β Δt) i j ≤
      secondMomentForcing μ β A Δt mk i j := by
  rw [secondMomentForcing_apply, Matrix.vecMulVec_apply]
  have hωi := (hawkesDrift_pos hΔt hdom i).le
  have hωj := (hawkesDrift_pos hΔt hdom j).le
  have hGmi : 0 ≤ (hawkesMeanMatrix β A Δt *ᵥ mk) i := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hawkesMeanMatrix_nonneg hΔt.le hdom i l) (hmk l)
  have hGmj : 0 ≤ (hawkesMeanMatrix β A Δt *ᵥ mk) j := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hawkesMeanMatrix_nonneg hΔt.le hdom j l) (hmk l)
  have hsum : 0 ≤ ∑ l : Fin m,
      hawkesScaledExcitation A Δt i l * mk l * hawkesScaledExcitation A Δt j l :=
    Finset.sum_nonneg fun l _ ↦
      mul_nonneg (mul_nonneg (hawkesScaledExcitation_nonneg hΔt.le hdom i l) (hmk l))
        (hawkesScaledExcitation_nonneg hΔt.le hdom j l)
  linarith [mul_nonneg hωi hGmj, mul_nonneg hGmi hωj]

/-- Affine forcing matrix `C_k = \mathcal A \diag(m_{k,i} + m_{k,i}^2 / r) \mathcal A^\top` of the
covariance recursion (`eq:app_L_C`, `nbhawkes.tex:669`). -/
noncomputable def covarianceForcing {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (Δt r : ℝ)
    (mk : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let Acal := hawkesScaledExcitation A Δt
  Acal * Matrix.diagonal (fun i ↦ mk i + mk i ^ 2 / r) * Acalᵀ

theorem covarianceForcing_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (Δt r : ℝ)
    (mk : Fin m → ℝ) :
    covarianceForcing A Δt r mk =
      hawkesScaledExcitation A Δt * Matrix.diagonal (fun i ↦ mk i + mk i ^ 2 / r) *
        (hawkesScaledExcitation A Δt)ᵀ := by
  rfl

@[simp]
theorem covarianceForcing_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (Δt r : ℝ)
    (mk : Fin m → ℝ) (i j : Fin m) :
    covarianceForcing A Δt r mk i j =
      ∑ l : Fin m,
        hawkesScaledExcitation A Δt i l * (mk l + mk l ^ 2 / r) *
          hawkesScaledExcitation A Δt j l := by
  simp only [covarianceForcing_def, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba]) (absurd (Finset.mem_univ a))]
  simp

/-- Exact one-step uncentred second-moment recursion
`Q_{k+1} = \mathcal L(Q_k) + H_k` (`eq:app_Q_recursion`, `nbhawkes.tex:686`). -/
theorem IsNBHawkesProcess.processSecondMoment_succ {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, MemLp (fun ω ↦ M 0 ω i) 2 P) (k : ℕ) :
    processSecondMoment P M (k + 1) =
      secondMomentOp (hawkesMeanMatrix β A Δt) (hawkesScaledExcitation A Δt) r
        (processSecondMoment P M k) +
      secondMomentForcing μ β A Δt (processMean P M k) := by
  let ω₀ := hawkesDrift μ β Δt
  let G := hawkesMeanMatrix β A Δt
  let Acal := hawkesScaledExcitation A Δt
  have hMk : ∀ l, MemLp (fun ω ↦ M k ω l) 2 P := fun l ↦ (h.memLp_two_step hΔt hr hdom hM0 k l).1
  have hYk : ∀ l, MemLp (fun ω ↦ (Y k ω l : ℝ)) 2 P :=
    fun l ↦ (h.memLp_two_step hΔt hr hdom hM0 k l).2
  let U : Fin m → Ω → ℝ := fun i ω ↦ ω₀ i + (G *ᵥ M k ω) i
  let ε : Fin m → Ω → ℝ := fun l ω ↦ (Y k ω l : ℝ) - M k ω l
  let V : Fin m → Ω → ℝ := fun i ω ↦ ∑ l : Fin m, Acal i l * ε l ω
  have hM_split : ∀ i ω, M (k + 1) ω i = U i ω + V i ω := by
    intro i ω
    dsimp only [U, V, ε, ω₀, G, Acal]
    rw [h.step_eq k ω, hawkesCountMeanStep_apply]
    simp only [hawkesDrift_apply, Matrix.mulVec, dotProduct, hawkesMeanMatrix_apply,
      hawkesScaledExcitation_apply, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring_nf
  have hU_meas : ∀ i, StronglyMeasurable[ℱ k] (U i) := by
    intro i
    have hUi_meas : Measurable[ℱ k] (U i) := by
      dsimp only [U, Matrix.mulVec, dotProduct]
      exact measurable_const.add (Finset.measurable_sum Finset.univ fun l _ ↦
        measurable_const.mul ((measurable_pi_apply l).comp (h.measurable_M k)))
    exact hUi_meas.stronglyMeasurable
  have hU_lp : ∀ i, MemLp (U i) 2 P := fun i ↦
    (memLp_const _).add (memLp_finsetSum Finset.univ fun l _ ↦ (hMk l).const_mul _)
  have hε_lp : ∀ l, MemLp (ε l) 2 P := fun l ↦ (hYk l).sub (hMk l)
  have hV_lp : ∀ i, MemLp (V i) 2 P := fun i ↦
    memLp_finsetSum Finset.univ fun l _ ↦ (hε_lp l).const_mul _
  have hε_ce : ∀ l, P[ε l | ℱ k] =ᵐ[P] 0 := by
    intro l
    have hMkF : StronglyMeasurable[ℱ k] (fun ω ↦ M k ω l) :=
      ((measurable_pi_apply l).comp (h.measurable_M k)).stronglyMeasurable
    have hsub_eq : ε l = (fun ω ↦ (Y k ω l : ℝ)) - (fun ω ↦ M k ω l) := rfl
    rw [hsub_eq]
    filter_upwards [condExp_sub ((hYk l).integrable one_le_two) ((hMk l).integrable one_le_two)
        (ℱ k),
      condExp_Y_eval_ae hΔt hr hdom h k l ((hYk l).integrable one_le_two)] with ω h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply] at h1 ⊢
    rw [h1, h2, condExp_of_stronglyMeasurable (h.filtration_le k) hMkF
      ((hMk l).integrable one_le_two), sub_self]
  have hV_ce : ∀ i, P[V i | ℱ k] =ᵐ[P] 0 := by
    intro i
    have hint : ∀ l ∈ (Finset.univ : Finset (Fin m)), Integrable (fun ω ↦ Acal i l * ε l ω) P :=
      fun l _ ↦ ((hε_lp l).integrable one_le_two).const_mul _
    have hterm : ∀ l : Fin m, P[fun ω ↦ Acal i l * ε l ω | ℱ k] =ᵐ[P] 0 := fun l ↦ by
      have hsmul : (fun ω ↦ Acal i l * ε l ω) = Acal i l • ε l := rfl
      rw [hsmul]
      filter_upwards [condExp_smul (m := ℱ k) (Acal i l) (ε l), hε_ce l] with ω h1 h2
      simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 ⊢
      rw [h1, h2, mul_zero]
    have hV_eq : V i = ∑ l : Fin m, fun ω ↦ Acal i l * ε l ω := by
      funext ω; simp only [V, Finset.sum_apply]
    rw [hV_eq]
    filter_upwards [condExp_finsetSum hint (ℱ k), ae_all_iff.mpr hterm] with ω hsum hall
    simp only [Finset.sum_apply, Pi.zero_apply] at hsum hall ⊢
    rw [hsum]
    exact Finset.sum_eq_zero fun l _ ↦ hall l
  have hUV_int : ∀ i j, ∫ ω, U i ω * V j ω ∂P = 0 := by
    intro i j
    have hce : P[fun ω ↦ U i ω * V j ω | ℱ k] =ᵐ[P] fun ω ↦ U i ω * P[V j | ℱ k] ω :=
      condExp_mul_of_stronglyMeasurable_left (hU_meas i)
        ((hU_lp i).integrable_mul (hV_lp j)) ((hV_lp j).integrable one_le_two)
    rw [← integral_condExp (h.filtration_le k)]
    have hae : P[fun ω ↦ U i ω * V j ω | ℱ k] =ᵐ[P] fun _ ↦ 0 := by
      filter_upwards [hce, hV_ce j] with ω h1 h2
      rw [h1, h2, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  have hεε_ce : ∀ l l', P[fun ω ↦ ε l ω * ε l' ω | ℱ k] =ᵐ[P]
      fun ω ↦ if l = l' then M k ω l + M k ω l ^ 2 / r else 0 := by
    intro l l'
    have hMlF : StronglyMeasurable[ℱ k] (fun ω ↦ M k ω l) :=
      ((measurable_pi_apply l).comp (h.measurable_M k)).stronglyMeasurable
    have hMl'F : StronglyMeasurable[ℱ k] (fun ω ↦ M k ω l') :=
      ((measurable_pi_apply l').comp (h.measurable_M k)).stronglyMeasurable
    have hsplit : (fun ω ↦ ε l ω * ε l' ω) =
        fun ω ↦ ((Y k ω l : ℝ) * (Y k ω l' : ℝ) - (Y k ω l : ℝ) * M k ω l') -
          (M k ω l * (Y k ω l' : ℝ) - M k ω l * M k ω l') := by
      funext ω; dsimp only [ε]; ring
    have h1_int := (hYk l).integrable_mul (hYk l')
    have h2_int := (hYk l).integrable_mul (hMk l')
    have h3_int := (hMk l).integrable_mul (hYk l')
    have h4_int := (hMk l).integrable_mul (hMk l')
    have hc1 :
        P[fun ω ↦ ((Y k ω l : ℝ) * (Y k ω l' : ℝ) - (Y k ω l : ℝ) * M k ω l') -
            (M k ω l * (Y k ω l' : ℝ) - M k ω l * M k ω l') | ℱ k] =ᵐ[P]
          fun ω ↦ P[fun ω ↦ (Y k ω l : ℝ) * (Y k ω l' : ℝ) - (Y k ω l : ℝ) * M k ω l' | ℱ k] ω -
            P[fun ω ↦ M k ω l * (Y k ω l' : ℝ) - M k ω l * M k ω l' | ℱ k] ω :=
      condExp_sub (h1_int.sub h2_int) (h3_int.sub h4_int) (ℱ k)
    have hc2 :
        P[fun ω ↦ (Y k ω l : ℝ) * (Y k ω l' : ℝ) - (Y k ω l : ℝ) * M k ω l' | ℱ k] =ᵐ[P]
          fun ω ↦ P[fun ω ↦ (Y k ω l : ℝ) * (Y k ω l' : ℝ) | ℱ k] ω -
            P[fun ω ↦ (Y k ω l : ℝ) * M k ω l' | ℱ k] ω :=
      condExp_sub h1_int h2_int (ℱ k)
    have hc3 :
        P[fun ω ↦ M k ω l * (Y k ω l' : ℝ) - M k ω l * M k ω l' | ℱ k] =ᵐ[P]
          fun ω ↦ P[fun ω ↦ M k ω l * (Y k ω l' : ℝ) | ℱ k] ω -
            P[fun ω ↦ M k ω l * M k ω l' | ℱ k] ω :=
      condExp_sub h3_int h4_int (ℱ k)
    have hcYM :
        P[fun ω ↦ (Y k ω l : ℝ) * M k ω l' | ℱ k] =ᵐ[P]
          fun ω ↦ P[fun ω ↦ (Y k ω l : ℝ) | ℱ k] ω * M k ω l' :=
      condExp_mul_of_stronglyMeasurable_right hMl'F h2_int ((hYk l).integrable one_le_two)
    have hcMY :
        P[fun ω ↦ M k ω l * (Y k ω l' : ℝ) | ℱ k] =ᵐ[P]
          fun ω ↦ M k ω l * P[fun ω ↦ (Y k ω l' : ℝ) | ℱ k] ω :=
      condExp_mul_of_stronglyMeasurable_left hMlF h3_int ((hYk l').integrable one_le_two)
    have hcMM :
        P[fun ω ↦ M k ω l * M k ω l' | ℱ k] = fun ω ↦ M k ω l * M k ω l' :=
      condExp_of_stronglyMeasurable (h.filtration_le k) (hMlF.mul hMl'F) h4_int
    rw [hsplit]
    filter_upwards [hc1, hc2, hc3, condExp_Y_mul_ae hΔt hr hdom h k hYk l l', hcYM, hcMY,
      condExp_Y_eval_ae hΔt hr hdom h k l ((hYk l).integrable one_le_two),
      condExp_Y_eval_ae hΔt hr hdom h k l' ((hYk l').integrable one_le_two)] with
        ω c1 c2 c3 cYY cYM cMY cYl cYl'
    rw [c1, c2, c3, cYY, cYM, cMY, congrFun hcMM ω, cYl, cYl']
    ring
  have hVV_int : ∀ i j, ∫ ω, V i ω * V j ω ∂P =
      ∑ l : Fin m,
        Acal i l * (processMean P M k l + processSecondMoment P M k l l / r) * Acal j l := by
    intro i j
    have hprod : (fun ω ↦ V i ω * V j ω) = fun ω ↦
        ∑ l : Fin m, ∑ l' : Fin m, (Acal i l * Acal j l') * (ε l ω * ε l' ω) := by
      funext ω
      dsimp only [V]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l' _ ↦ by ring
    have hint_inner : ∀ l l', Integrable (fun ω ↦ (Acal i l * Acal j l') * (ε l ω * ε l' ω)) P :=
      fun l l' ↦ ((hε_lp l).integrable_mul (hε_lp l')).const_mul _
    rw [hprod, integral_finsetSum Finset.univ fun l _ ↦
      integrable_finsetSum Finset.univ fun l' _ ↦ hint_inner l l']
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun l' _ ↦ hint_inner l l']
    have hterm : ∀ l' : Fin m,
        (∫ ω, (Acal i l * Acal j l') * (ε l ω * ε l' ω) ∂P) =
          if l = l' then
            Acal i l * (processMean P M k l + processSecondMoment P M k l l / r) * Acal j l
          else 0 := by
      intro l'
      rw [integral_const_mul, ← integral_condExp (h.filtration_le k),
        integral_congr_ae (hεε_ce l l')]
      by_cases hll' : l = l'
      · subst hll'
        simp only [ite_true]
        rw [integral_add ((hMk l).integrable one_le_two) ((hMk l).integrable_sq.div_const r),
          integral_div, ← processMean_apply]
        have hsq : (∫ ω, M k ω l ^ 2 ∂P) = processSecondMoment P M k l l := by
          rw [processSecondMoment_apply]
          congr 1; funext ω; ring
        rw [hsq]
        ring
      · simp [hll']
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hUU_int : ∀ i j, ∫ ω, U i ω * U j ω ∂P =
      ω₀ i * ω₀ j + ω₀ i * (G *ᵥ processMean P M k) j + (G *ᵥ processMean P M k) i * ω₀ j +
        (G * processSecondMoment P M k * Gᵀ) i j := by
    intro i j
    have hprod : (fun ω ↦ U i ω * U j ω) = fun ω ↦
        (ω₀ i * ω₀ j + ω₀ i * ∑ l : Fin m, G j l * M k ω l) +
          ((∑ l : Fin m, G i l * M k ω l) * ω₀ j +
            ∑ a : Fin m, ∑ b : Fin m, (G i a * G j b) * (M k ω a * M k ω b)) := by
      funext ω
      dsimp only [U, Matrix.mulVec, dotProduct]
      simp only [add_mul, mul_add]
      have hcross :
          ((∑ x : Fin m, G i x * M k ω x) * ∑ x_1 : Fin m, G j x_1 * M k ω x_1) =
            ∑ a : Fin m, ∑ b : Fin m, G i a * G j b * (M k ω a * M k ω b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hcross]
      ring
    have hint1 : Integrable (fun ω ↦ ω₀ i * ∑ l : Fin m, G j l * M k ω l) P :=
      (integrable_finsetSum Finset.univ fun l _ ↦
        ((hMk l).integrable one_le_two).const_mul _).const_mul _
    have hint2 : Integrable (fun ω ↦ (∑ l : Fin m, G i l * M k ω l) * ω₀ j) P :=
      (integrable_finsetSum Finset.univ fun l _ ↦
        ((hMk l).integrable one_le_two).const_mul _).mul_const _
    have hint3 : Integrable
        (fun ω ↦ ∑ a : Fin m, ∑ b : Fin m, (G i a * G j b) * (M k ω a * M k ω b)) P :=
      integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦
          ((hMk a).integrable_mul (hMk b)).const_mul _
    rw [hprod,
      integral_add (f := fun ω ↦ ω₀ i * ω₀ j + ω₀ i * ∑ l : Fin m, G j l * M k ω l)
        (g := fun ω ↦ (∑ l : Fin m, G i l * M k ω l) * ω₀ j +
          ∑ a : Fin m, ∑ b : Fin m, (G i a * G j b) * (M k ω a * M k ω b))
        ((integrable_const _).add hint1) (hint2.add hint3),
      integral_add (f := fun _ ↦ ω₀ i * ω₀ j)
        (g := fun ω ↦ ω₀ i * ∑ l : Fin m, G j l * M k ω l) (integrable_const _) hint1,
      integral_add (f := fun ω ↦ (∑ l : Fin m, G i l * M k ω l) * ω₀ j)
        (g := fun ω ↦ ∑ a : Fin m, ∑ b : Fin m, (G i a * G j b) * (M k ω a * M k ω b))
        hint2 hint3,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_mul_const,
      integral_finsetSum Finset.univ fun l _ ↦ ((hMk l).integrable one_le_two).const_mul _,
      integral_finsetSum Finset.univ fun l _ ↦ ((hMk l).integrable one_le_two).const_mul _,
      integral_finsetSum (f := fun a ω ↦ ∑ b : Fin m, (G i a * G j b) * (M k ω a * M k ω b))
        Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun b _ ↦ ((hMk a).integrable_mul (hMk b)).const_mul _]
    have hsum_b :
        (∑ a : Fin m, ∫ ω, ∑ b : Fin m, (G i a * G j b) * (M k ω a * M k ω b) ∂P) =
          ∑ a : Fin m, ∑ b : Fin m, G i a * G j b * ∫ ω, M k ω a * M k ω b ∂P := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum (f := fun b ω ↦ (G i a * G j b) * (M k ω a * M k ω b))
        Finset.univ fun b _ ↦ ((hMk a).integrable_mul (hMk b)).const_mul _]
      simp_rw [integral_const_mul]
    rw [hsum_b]
    simp_rw [integral_const_mul, ← processMean_apply]
    have hquad :
        (∑ a : Fin m, ∑ b : Fin m, G i a * G j b * ∫ ω, M k ω a * M k ω b ∂P) =
          (G * processSecondMoment P M k * Gᵀ) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, processSecondMoment_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hquad]
    simp only [Matrix.mulVec, dotProduct]
    ring
  ext i j
  rw [processSecondMoment_apply]
  have hexp : (fun ω ↦ M (k + 1) ω i * M (k + 1) ω j) = fun ω ↦
      (U i ω * U j ω + U i ω * V j ω) + (V i ω * U j ω + V i ω * V j ω) := by
    funext ω; rw [hM_split i ω, hM_split j ω]; ring
  have hVU_int : ∫ ω, V i ω * U j ω ∂P = 0 := by
    simpa only [mul_comm] using hUV_int j i
  rw [hexp,
    integral_add (f := fun ω ↦ U i ω * U j ω + U i ω * V j ω)
      (g := fun ω ↦ V i ω * U j ω + V i ω * V j ω)
      (((hU_lp i).integrable_mul (hU_lp j)).add ((hU_lp i).integrable_mul (hV_lp j)))
      (((hV_lp i).integrable_mul (hU_lp j)).add ((hV_lp i).integrable_mul (hV_lp j))),
    integral_add (f := fun ω ↦ U i ω * U j ω) (g := fun ω ↦ U i ω * V j ω)
      ((hU_lp i).integrable_mul (hU_lp j)) ((hU_lp i).integrable_mul (hV_lp j)),
    integral_add (f := fun ω ↦ V i ω * U j ω) (g := fun ω ↦ V i ω * V j ω)
      ((hV_lp i).integrable_mul (hU_lp j)) ((hV_lp i).integrable_mul (hV_lp j)),
    hUU_int i j, hUV_int i j, hVU_int, hVV_int i j]
  dsimp only [ω₀, G, Acal]
  simp only [Matrix.add_apply, secondMomentOp_apply, secondMomentForcing_apply,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.diag_apply,
    Finset.sum_mul]
  have hdiag :
      (∑ x : Fin m, ∑ x_1 : Fin m,
        hawkesScaledExcitation A Δt i x_1 *
          (if x_1 = x then processSecondMoment P M k x_1 x_1 else 0) *
          hawkesScaledExcitation A Δt j x) =
      ∑ l : Fin m,
        hawkesScaledExcitation A Δt i l * processSecondMoment P M k l l *
          hawkesScaledExcitation A Δt j l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single l (fun b _ hbl ↦ by simp [hbl.symm]) (absurd (Finset.mem_univ l))]
    simp
  rw [hdiag]
  have hsum_eq :
      (∑ l : Fin m,
        (hawkesScaledExcitation A Δt i l *
          (processMean P M k l + processSecondMoment P M k l l / r) *
          hawkesScaledExcitation A Δt j l)) =
      ∑ l : Fin m,
        (r⁻¹ * (hawkesScaledExcitation A Δt i l * processSecondMoment P M k l l *
          hawkesScaledExcitation A Δt j l) +
          hawkesScaledExcitation A Δt i l * processMean P M k l *
          hawkesScaledExcitation A Δt j l) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [div_eq_inv_mul]
    ring
  rw [hsum_eq]
  simp only [Finset.mul_sum, Finset.sum_add_distrib]
  ring

private theorem secondMomentOp_sub_vecMulVec_eq {m : ℕ} (μ β : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (Δt r : ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    (secondMomentOp (hawkesMeanMatrix β A Δt) (hawkesScaledExcitation A Δt) r Q +
        secondMomentForcing μ β A Δt v) -
      Matrix.vecMulVec (hawkesDrift μ β Δt + hawkesMeanMatrix β A Δt *ᵥ v)
        (hawkesDrift μ β Δt + hawkesMeanMatrix β A Δt *ᵥ v) =
      secondMomentOp (hawkesMeanMatrix β A Δt) (hawkesScaledExcitation A Δt) r
          (Q - Matrix.vecMulVec v v) +
        covarianceForcing A Δt r v := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, secondMomentOp_apply, secondMomentForcing_apply,
    covarianceForcing_apply, Matrix.vecMulVec_apply, Pi.add_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.diag_apply, Finset.sum_mul]
  have hGvv :
      (∑ x : Fin m, ∑ x_1 : Fin m,
        hawkesMeanMatrix β A Δt i x_1 * (Q x_1 x - v x_1 * v x) *
          hawkesMeanMatrix β A Δt j x) =
      (∑ x : Fin m, ∑ x_1 : Fin m,
        hawkesMeanMatrix β A Δt i x_1 * Q x_1 x * hawkesMeanMatrix β A Δt j x) -
      (hawkesMeanMatrix β A Δt *ᵥ v) i * (hawkesMeanMatrix β A Δt *ᵥ v) j := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Matrix.mulVec, dotProduct]
    congr 1
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hAvv :
      (∑ x : Fin m, ∑ x_1 : Fin m,
        hawkesScaledExcitation A Δt i x_1 *
          (if x_1 = x then Q x_1 x_1 - v x_1 * v x_1 else 0) *
          hawkesScaledExcitation A Δt j x) =
      (∑ x : Fin m, ∑ x_1 : Fin m,
        hawkesScaledExcitation A Δt i x_1 *
          (if x_1 = x then Q x_1 x_1 else 0) * hawkesScaledExcitation A Δt j x) -
      ∑ l : Fin m,
        hawkesScaledExcitation A Δt i l * (v l * v l) * hawkesScaledExcitation A Δt j l := by
    have hsplit : ∀ x x_1 : Fin m,
        hawkesScaledExcitation A Δt i x_1 *
          (if x_1 = x then Q x_1 x_1 - v x_1 * v x_1 else 0) *
          hawkesScaledExcitation A Δt j x =
        hawkesScaledExcitation A Δt i x_1 *
          (if x_1 = x then Q x_1 x_1 else 0) * hawkesScaledExcitation A Δt j x -
          hawkesScaledExcitation A Δt i x_1 *
            (if x_1 = x then v x_1 * v x_1 else 0) * hawkesScaledExcitation A Δt j x :=
      fun x x_1 ↦ by split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single l (fun b _ hbl ↦ by simp [hbl.symm]) (absurd (Finset.mem_univ l))]
    simp
  rw [hGvv, hAvv, mul_sub]
  have htail :
      (∑ l : Fin m, hawkesScaledExcitation A Δt i l * v l * hawkesScaledExcitation A Δt j l) +
        r⁻¹ * ∑ l : Fin m,
          hawkesScaledExcitation A Δt i l * (v l * v l) * hawkesScaledExcitation A Δt j l =
      ∑ l : Fin m,
        hawkesScaledExcitation A Δt i l * (v l + v l ^ 2 / r) *
          hawkesScaledExcitation A Δt j l := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [div_eq_inv_mul]
    ring
  linarith [htail]

/-- Exact one-step covariance recursion
`\Sigma_{k+1} = \mathcal L(\Sigma_k) + C_k` (`eq:app_Sigma_recursion`, `nbhawkes.tex:658`). -/
theorem IsNBHawkesProcess.processCov_succ {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, MemLp (fun ω ↦ M 0 ω i) 2 P) (k : ℕ) :
    processCov P M (k + 1) =
      secondMomentOp (hawkesMeanMatrix β A Δt) (hawkesScaledExcitation A Δt) r
        (processCov P M k) +
      covarianceForcing A Δt r (processMean P M k) := by
  have hM0_int : ∀ i, Integrable (fun ω ↦ M 0 ω i) P := fun i ↦ (hM0 i).integrable one_le_two
  have hMk : ∀ i, MemLp (fun ω ↦ M k ω i) 2 P := fun i ↦ (h.memLp_two_step hΔt hr hdom hM0 k i).1
  have hMk1 : ∀ i, MemLp (fun ω ↦ M (k + 1) ω i) 2 P :=
    fun i ↦ (h.memLp_two_step hΔt hr hdom hM0 (k + 1) i).1
  rw [processCov_eq_secondMoment_sub_vecMulVec hMk1, processCov_eq_secondMoment_sub_vecMulVec hMk,
    h.processSecondMoment_succ hΔt hr hdom hM0 k, h.processMean_succ hΔt hr hdom hM0_int k]
  exact secondMomentOp_sub_vecMulVec_eq μ β A Δt r (processSecondMoment P M k) (processMean P M k)

/-! ### Proposition 1(i): First-moment stability (`prop:stability(i)`) -/

/-- Sufficiency of `\rho(G) < 1` for mean convergence (`prop:stability(i)`). -/
theorem IsNBHawkesProcess.tendsto_processMean_of_perronRoot_lt_one {m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, Integrable (fun ω ↦ M 0 ω i) P)
    (hG : perronRoot (hawkesMeanMatrix β A Δt) < 1) :
    Tendsto (processMean P M) atTop
      (𝓝 ((1 - hawkesMeanMatrix β A Δt)⁻¹ *ᵥ hawkesDrift μ β Δt)) :=
  tendsto_affineVec_of_perronRoot_lt_one hG tendsto_const_nhds
    fun k ↦ (h.processMean_succ hΔt hr hdom hM0 k).trans (add_comm _ _)

/-- Row-sum sufficient condition (`eq:first_order`) for mean convergence (`prop:stability(i)`). -/
theorem IsNBHawkesProcess.tendsto_processMean_of_rowSum {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, Integrable (fun ω ↦ M 0 ω i) P)
    (hrow : ∀ i : Fin m, 1 - β i * Δt + Δt * ∑ j : Fin m, A i j < 1) :
    Tendsto (processMean P M) atTop
      (𝓝 ((1 - hawkesMeanMatrix β A Δt)⁻¹ *ᵥ hawkesDrift μ β Δt)) :=
  h.tendsto_processMean_of_perronRoot_lt_one hΔt hr hdom hM0
    (perronRoot_hawkesMeanMatrix_lt_one_of_rowSum hΔt.le hdom hrow)

private theorem tendsto_atTop_of_ge_add_const {x : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hstep : ∀ k, x k + c ≤ x (k + 1)) : Tendsto x atTop atTop := by
  have hlin : ∀ k : ℕ, x 0 + (k : ℝ) * c ≤ x k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hstep k
      push_cast
      linarith
  have ht : Tendsto (fun k : ℕ ↦ x 0 + (k : ℝ) * c) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
  exact tendsto_atTop_mono hlin ht

/-- Necessity of `\rho(G) < 1` for mean convergence (`prop:stability(i)`, `nbhawkes.tex:651`). -/
theorem IsNBHawkesProcess.perronRoot_lt_one_of_tendsto_processMean {m : ℕ} [NeZero m]
    {Ω : Type*} [MeasurableSpace Ω] {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, Integrable (fun ω ↦ M 0 ω i) P)
    {m_inf : Fin m → ℝ} (hm : Tendsto (processMean P M) atTop (𝓝 m_inf)) :
    perronRoot (hawkesMeanMatrix β A Δt) < 1 := by
  by_contra hge
  push Not at hge
  obtain ⟨v, hv0, hvne, hvG⟩ :=
    exists_vecMul_eq_smul_of_nonneg (hawkesMeanMatrix_nonneg hΔt.le hdom)
  have hc : 0 < v ⬝ᵥ hawkesDrift μ β Δt :=
    dotProduct_pos_of_pos_of_nonneg_ne_zero hv0 hvne (hawkesDrift_pos hΔt hdom)
  let x : ℕ → ℝ := fun k ↦ v ⬝ᵥ processMean P M k
  have hx0 : ∀ k, 0 ≤ x k := fun k ↦
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hv0 i) (processMean_nonneg (h.ae_nonneg_M hΔt hdom k) i)
  have hstep : ∀ k, x k + v ⬝ᵥ hawkesDrift μ β Δt ≤ x (k + 1) := by
    intro k
    dsimp only [x]
    rw [h.processMean_succ hΔt hr hdom hM0 k, dotProduct_add, Matrix.dotProduct_mulVec, hvG,
      smul_dotProduct, smul_eq_mul]
    nlinarith [hx0 k]
  have hdiv : Tendsto x atTop atTop := tendsto_atTop_of_ge_add_const hc hstep
  have hconv : Tendsto x atTop (𝓝 (v ⬝ᵥ m_inf)) :=
    (continuous_const.dotProduct continuous_id).continuousAt.tendsto.comp hm
  exact not_tendsto_nhds_of_tendsto_atTop hdiv _ hconv

/-- Any strictly stationary solution with finite mean satisfies `\rho(G) < 1`
(`prop:stability(i)`). -/
theorem IsNBHawkesProcess.perronRoot_lt_one_of_isStrictlyStationary {m : ℕ} [NeZero m]
    {Ω : Type*} [MeasurableSpace Ω] {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (hstat : IsStrictlyStationary P M)
    (hM0 : ∀ i, Integrable (fun ω ↦ M 0 ω i) P) :
    perronRoot (hawkesMeanMatrix β A Δt) < 1 := by
  have hM_meas : ∀ k, Measurable (M k) := fun k ↦ (h.measurable_M k).mono (h.filtration_le k) le_rfl
  have hm_const : ∀ k, processMean P M k = processMean P M 0 := by
    intro k
    ext i
    have hmap := hstat.map_eq_zero hM_meas k
    rw [processMean_apply, processMean_apply,
      ← integral_map (hM_meas k).aemeasurable (measurable_pi_apply i).aestronglyMeasurable,
      ← integral_map (hM_meas 0).aemeasurable (measurable_pi_apply i).aestronglyMeasurable, hmap]
  have hm_lim : Tendsto (processMean P M) atTop (𝓝 (processMean P M 0)) := by
    have heq : processMean P M = fun _ ↦ processMean P M 0 := funext hm_const
    rw [heq]
    exact tendsto_const_nhds
  exact h.perronRoot_lt_one_of_tendsto_processMean hΔt hr hdom hM0 hm_lim

/-! ### Proposition 1(ii): Second-moment stability and divergence (`prop:stability(ii)`) -/

private theorem tendsto_finsetSum {α ι : Type*} {f : ι → α → ℝ} {l : Filter α}
    (s : Finset ι) {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Sufficiency of `\rho(L) < 1` for covariance convergence (`prop:stability(ii)`,
`nbhawkes.tex:682`). -/
theorem IsNBHawkesProcess.tendsto_processCov_of_perronRoot_lt_one {m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, MemLp (fun ω ↦ M 0 ω i) 2 P)
    (hL : perronRoot
      (secondMomentMatrix (hawkesMeanMatrix β A Δt) (hawkesScaledExcitation A Δt) r) < 1) :
    let G := hawkesMeanMatrix β A Δt
    let Acal := hawkesScaledExcitation A Δt
    let L := secondMomentMatrix G Acal r
    let m_inf := (1 - G)⁻¹ *ᵥ hawkesDrift μ β Δt
    let C_inf := covarianceForcing A Δt r m_inf
    ∃ S_inf : Matrix (Fin m) (Fin m) ℝ,
      Tendsto (processCov P M) atTop (𝓝 S_inf) ∧
      S_inf = secondMomentOp G Acal r S_inf + C_inf ∧
      S_inf.vec = (1 - L)⁻¹ *ᵥ C_inf.vec := by
  dsimp only
  have hG : perronRoot (hawkesMeanMatrix β A Δt) < 1 :=
    perronRoot_lt_one_of_secondMomentMatrix_perronRoot_lt_one
      (hawkesMeanMatrix_nonneg hΔt.le hdom) (hawkesScaledExcitation_nonneg hΔt.le hdom) hr.le hL
  have hM0_int : ∀ i, Integrable (fun ω ↦ M 0 ω i) P := fun i ↦ (hM0 i).integrable one_le_two
  have hm_lim := h.tendsto_processMean_of_perronRoot_lt_one hΔt hr hdom hM0_int hG
  have hC_lim :
      Tendsto (fun k ↦ covarianceForcing A Δt r (processMean P M k)) atTop
        (𝓝 (covarianceForcing A Δt r
          ((1 - hawkesMeanMatrix β A Δt)⁻¹ *ᵥ hawkesDrift μ β Δt))) := by
    change Tendsto (fun k (i j : Fin m) ↦ covarianceForcing A Δt r (processMean P M k) i j) atTop
      (𝓝 fun i j ↦ covarianceForcing A Δt r
        ((1 - hawkesMeanMatrix β A Δt)⁻¹ *ᵥ hawkesDrift μ β Δt) i j)
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
    simp only [covarianceForcing_apply]
    refine tendsto_finsetSum Finset.univ fun l _ ↦ ?_
    have hml := (tendsto_pi_nhds.mp hm_lim) l
    exact (tendsto_const_nhds.mul (hml.add ((hml.pow 2).div_const r))).mul tendsto_const_nhds
  obtain ⟨S_inf, hS_lim, hS_fp, hS_vec, _⟩ :=
    tendsto_affineMatrix_of_perronRoot_lt_one hL hC_lim (h.processCov_succ hΔt hr hdom hM0)
  exact ⟨S_inf, hS_lim, hS_fp, hS_vec⟩

/-- Per-row sufficient condition (`eq:second_order_row`) for covariance convergence
(`prop:stability(ii)`). -/
theorem IsNBHawkesProcess.tendsto_processCov_of_rowSum {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, MemLp (fun ω ↦ M 0 ω i) 2 P)
    (hrow : ∀ i : Fin m,
      (1 - β i * Δt + Δt * ∑ j : Fin m, A i j) ^ 2 +
        (Δt ^ 2 / r) * (∑ j : Fin m, A i j) ^ 2 < 1) :
    let G := hawkesMeanMatrix β A Δt
    let Acal := hawkesScaledExcitation A Δt
    let L := secondMomentMatrix G Acal r
    let m_inf := (1 - G)⁻¹ *ᵥ hawkesDrift μ β Δt
    let C_inf := covarianceForcing A Δt r m_inf
    ∃ S_inf : Matrix (Fin m) (Fin m) ℝ,
      Tendsto (processCov P M) atTop (𝓝 S_inf) ∧
      S_inf = secondMomentOp G Acal r S_inf + C_inf ∧
      S_inf.vec = (1 - L)⁻¹ *ᵥ C_inf.vec :=
  h.tendsto_processCov_of_perronRoot_lt_one hΔt hr hdom hM0
    (perronRoot_secondMomentMatrix_hawkes_lt_one_of_rowSum hΔt.le hr hdom hrow)

private theorem tendsto_norm_processSecondMoment_atTop_of_perronRoot_ge_one {m : ℕ} [NeZero m]
    {Ω : Type*} [MeasurableSpace Ω] {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, MemLp (fun ω ↦ M 0 ω i) 2 P)
    (hL : 1 ≤ perronRoot
      (secondMomentMatrix (hawkesMeanMatrix β A Δt) (hawkesScaledExcitation A Δt) r)) :
    Tendsto (fun k ↦ ‖processSecondMoment P M k‖) atTop atTop := by
  let Ω₀ := Matrix.vecMulVec (hawkesDrift μ β Δt) (hawkesDrift μ β Δt)
  obtain ⟨w, hw0, hwne, hwL⟩ :=
    exists_vecMul_eq_smul_of_nonneg
      (secondMomentMatrix_nonneg (hawkesMeanMatrix_nonneg hΔt.le hdom)
        (hawkesScaledExcitation_nonneg hΔt.le hdom) hr.le)
  have hΩ₀_pos : ∀ p : Fin m × Fin m, 0 < Ω₀.vec p := fun p ↦ by
    simp only [Ω₀, Matrix.vec, Matrix.vecMulVec_apply]
    exact mul_pos (hawkesDrift_pos hΔt hdom p.2) (hawkesDrift_pos hΔt hdom p.1)
  have hc : 0 < w ⬝ᵥ Ω₀.vec := dotProduct_pos_of_pos_of_nonneg_ne_zero hw0 hwne hΩ₀_pos
  let z : ℕ → ℝ := fun k ↦ w ⬝ᵥ (processSecondMoment P M k).vec
  have hz0 : ∀ k, 0 ≤ z k := fun k ↦
    Finset.sum_nonneg fun p _ ↦
      mul_nonneg (hw0 p) (processSecondMoment_nonneg (h.ae_nonneg_M hΔt hdom k) p.2 p.1)
  have hstep : ∀ k, z k + w ⬝ᵥ Ω₀.vec ≤ z (k + 1) := by
    intro k
    dsimp only [z]
    rw [h.processSecondMoment_succ hΔt hr hdom hM0 k, Matrix.vec_add, vec_secondMomentOp_eq,
      dotProduct_add, Matrix.dotProduct_mulVec, hwL, smul_dotProduct, smul_eq_mul]
    have hH_le : w ⬝ᵥ Ω₀.vec ≤ w ⬝ᵥ (secondMomentForcing μ β A Δt (processMean P M k)).vec :=
      Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
        (vecMulVec_drift_le_secondMomentForcing hΔt hdom
          (processMean_nonneg (h.ae_nonneg_M hΔt hdom k)) p.2 p.1) (hw0 p)
    nlinarith [hz0 k]
  have hz_div : Tendsto z atTop atTop := tendsto_atTop_of_ge_add_const hc hstep
  let nw : ℝ := √(∑ p : Fin m × Fin m, w p ^ 2)
  have hnw_pos : 0 < nw := by
    obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hwne
    refine Real.sqrt_pos.mpr (Finset.sum_pos' (fun p _ ↦ sq_nonneg (w p)) ?_)
    exact ⟨p₀, Finset.mem_univ p₀, sq_pos_of_ne_zero hp₀⟩
  have hbound : ∀ k, z k ≤ nw * ‖processSecondMoment P M k‖ := fun k ↦
    (le_abs_self (z k)).trans (abs_dotProduct_vec_le_frobenius w (processSecondMoment P M k))
  have hmul_div : Tendsto (fun k ↦ nw * ‖processSecondMoment P M k‖) atTop atTop :=
    tendsto_atTop_mono hbound hz_div
  have hinv := hmul_div.const_mul_atTop (inv_pos.mpr hnw_pos)
  simpa [nw, inv_mul_cancel_left₀ hnw_pos.ne'] using hinv

private theorem tendsto_norm_processCov_atTop_of_perronRoot_ge_one_of_mean_ge_one {m : ℕ}
    [NeZero m] {Ω : Type*} [MeasurableSpace Ω] {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {Δt r : ℝ} (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, MemLp (fun ω ↦ M 0 ω i) 2 P)
    (hG : 1 ≤ perronRoot (hawkesMeanMatrix β A Δt)) :
    Tendsto (fun k ↦ ‖processCov P M k‖) atTop atTop := by
  let G := hawkesMeanMatrix β A Δt
  let Acal := hawkesScaledExcitation A Δt
  obtain ⟨v, hv0, hvne, hvG⟩ :=
    exists_vecMul_eq_smul_of_nonneg (hawkesMeanMatrix_nonneg hΔt.le hdom)
  have hvA : v ᵥ* Acal ≠ 0 :=
    vecMul_scaledExcitation_ne_zero_of_perronRoot_ge_one hdom hG hvne hvG
  let c : ℝ := ∑ i : Fin m, (v ᵥ* Acal) i ^ 2 * hawkesDrift μ β Δt i
  have hc : 0 < c := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hvA
    refine Finset.sum_pos' (fun i _ ↦
      mul_nonneg (sq_nonneg _) (hawkesDrift_pos hΔt hdom i).le) ?_
    exact ⟨i₀, Finset.mem_univ i₀, mul_pos (sq_pos_of_ne_zero hi₀) (hawkesDrift_pos hΔt hdom i₀)⟩
  let z : ℕ → ℝ := fun k ↦ v ⬝ᵥ (processCov P M k *ᵥ v)
  have hz0 : ∀ k, 0 ≤ z k := by
    intro k
    have hMk := fun i ↦ (h.memLp_two_step hΔt hr hdom hM0 k i).1
    have hquad : z k = ∫ ω, (∑ i : Fin m, v i * (M k ω i - processMean P M k i)) ^ 2 ∂P := by
      have hsq_eq : (fun ω ↦ (∑ i : Fin m, v i * (M k ω i - processMean P M k i)) ^ 2) =
          fun ω ↦ ∑ i : Fin m, ∑ j : Fin m,
            (v i * v j) * ((M k ω i - processMean P M k i) * (M k ω j - processMean P M k j)) := by
        funext ω
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hint_ij : ∀ i j : Fin m,
          Integrable (fun ω ↦ (v i * v j) *
            ((M k ω i - processMean P M k i) * (M k ω j - processMean P M k j))) P :=
        fun i j ↦
          (((hMk i).sub (memLp_const _)).integrable_mul
            ((hMk j).sub (memLp_const _))).const_mul _
      rw [hsq_eq, integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
      dsimp only [z, Matrix.mulVec, dotProduct]
      simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij _ j, integral_const_mul,
        ← processCov_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hM0_int : ∀ i, Integrable (fun ω ↦ M 0 ω i) P := fun i ↦ (hM0 i).integrable one_le_two
  have hstep : ∀ n : ℕ, z (n + 1) + c ≤ z (n + 2) := by
    intro n
    dsimp only [z, G, Acal]
    rw [h.processCov_succ hΔt hr hdom hM0 (n + 1), Matrix.add_mulVec, dotProduct_add,
      dotProduct_secondMomentOp_mulVec, hvG, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    have hρ_sq : 1 ≤ perronRoot (hawkesMeanMatrix β A Δt) ^ 2 := by nlinarith
    have hterm1 : v ⬝ᵥ (processCov P M (n + 1) *ᵥ v) ≤
        perronRoot (hawkesMeanMatrix β A Δt) *
          (perronRoot (hawkesMeanMatrix β A Δt) * (v ⬝ᵥ (processCov P M (n + 1) *ᵥ v))) := by
      have hz := hz0 (n + 1)
      dsimp only [z] at hz
      nlinarith
    have hterm2 : 0 ≤ r⁻¹ * ∑ i : Fin m,
        (v ᵥ* hawkesScaledExcitation A Δt) i ^ 2 * processCov P M (n + 1) i i :=
      mul_nonneg (inv_nonneg.mpr hr.le) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (sq_nonneg _) (processCov_diag_nonneg P M (n + 1) i))
    have hterm3 : c ≤ v ⬝ᵥ (covarianceForcing A Δt r (processMean P M (n + 1)) *ᵥ v) := by
      have hquadC : v ⬝ᵥ (covarianceForcing A Δt r (processMean P M (n + 1)) *ᵥ v) =
          ∑ l : Fin m, (v ᵥ* hawkesScaledExcitation A Δt) l ^ 2 *
            (processMean P M (n + 1) l + processMean P M (n + 1) l ^ 2 / r) := by
        simp only [Matrix.mulVec, dotProduct, covarianceForcing_apply, Matrix.vecMul,
          Finset.mul_sum, Finset.sum_mul]
        calc
          (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
              v i * (hawkesScaledExcitation A Δt i l *
                (processMean P M (n + 1) l + processMean P M (n + 1) l ^ 2 / r) *
                hawkesScaledExcitation A Δt j l * v j))
              = ∑ i : Fin m, ∑ l : Fin m, ∑ j : Fin m,
                  v i * (hawkesScaledExcitation A Δt i l *
                    (processMean P M (n + 1) l + processMean P M (n + 1) l ^ 2 / r) *
                    hawkesScaledExcitation A Δt j l * v j) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m,
                v i * (hawkesScaledExcitation A Δt i l *
                  (processMean P M (n + 1) l + processMean P M (n + 1) l ^ 2 / r) *
                  hawkesScaledExcitation A Δt j l * v j) :=
                Finset.sum_comm
          _ = ∑ l : Fin m, (∑ i : Fin m, v i * hawkesScaledExcitation A Δt i l) ^ 2 *
                (processMean P M (n + 1) l + processMean P M (n + 1) l ^ 2 / r) := by
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                simp only [sq, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hquadC]
      refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      linarith [h.processMean_succ_ge_drift hΔt hr hdom hM0_int n l,
        div_nonneg (sq_nonneg (processMean P M (n + 1) l)) hr.le]
    linarith
  have hz_shift : Tendsto (fun n ↦ z (n + 1)) atTop atTop :=
    tendsto_atTop_of_ge_add_const hc hstep
  have hz_div : Tendsto z atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mp hz_shift
  have hvv_pos : 0 < v ⬝ᵥ v := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hvne
    refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i)) ?_
    exact ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hbound : ∀ k, z k ≤ (v ⬝ᵥ v) * ‖processCov P M k‖ := fun k ↦
    (le_abs_self (z k)).trans (abs_quadratic_le_frobenius v (processCov P M k))
  have hmul_div : Tendsto (fun k ↦ (v ⬝ᵥ v) * ‖processCov P M k‖) atTop atTop :=
    tendsto_atTop_mono hbound hz_div
  have hinv := hmul_div.const_mul_atTop (inv_pos.mpr hvv_pos)
  simpa [inv_mul_cancel_left₀ hvv_pos.ne'] using hinv

/-- Frobenius norm divergence `‖\Sigma_k‖_F → ∞` whenever `\rho(L) ≥ 1`, covering both cases
`\rho(G) < 1` and `\rho(G) ≥ 1` (`prop:stability(ii)`, `nbhawkes.tex:684-712`). -/
theorem IsNBHawkesProcess.tendsto_norm_processCov_atTop_of_perronRoot_ge_one {m : ℕ} [NeZero m]
    {Ω : Type*} [MeasurableSpace Ω] {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, MemLp (fun ω ↦ M 0 ω i) 2 P)
    (hL : 1 ≤ perronRoot
      (secondMomentMatrix (hawkesMeanMatrix β A Δt) (hawkesScaledExcitation A Δt) r)) :
    Tendsto (fun k ↦ ‖processCov P M k‖) atTop atTop := by
  by_cases hG : perronRoot (hawkesMeanMatrix β A Δt) < 1
  · have hM0_int : ∀ i, Integrable (fun ω ↦ M 0 ω i) P := fun i ↦ (hM0 i).integrable one_le_two
    have hm_lim := h.tendsto_processMean_of_perronRoot_lt_one hΔt hr hdom hM0_int hG
    let m_inf := (1 - hawkesMeanMatrix β A Δt)⁻¹ *ᵥ hawkesDrift μ β Δt
    have houter_lim :
        Tendsto (fun k ↦ ‖Matrix.vecMulVec (processMean P M k) (processMean P M k)‖) atTop
          (𝓝 ‖Matrix.vecMulVec m_inf m_inf‖) := by
      refine Tendsto.norm ?_
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      simp only [Matrix.vecMulVec_apply]
      exact ((tendsto_pi_nhds.mp hm_lim) i).mul ((tendsto_pi_nhds.mp hm_lim) j)
    have hQ_div := tendsto_norm_processSecondMoment_atTop_of_perronRoot_ge_one hΔt hr hdom h hM0 hL
    have hdiff_div :
        Tendsto (fun k ↦ ‖processSecondMoment P M k‖ -
          ‖Matrix.vecMulVec (processMean P M k) (processMean P M k)‖) atTop atTop := by
      simpa only [sub_eq_add_neg] using hQ_div.atTop_add houter_lim.neg
    refine tendsto_atTop_mono (fun k ↦ ?_) hdiff_div
    have hMk := fun i ↦ (h.memLp_two_step hΔt hr hdom hM0 k i).1
    rw [processCov_eq_secondMoment_sub_vecMulVec hMk]
    exact norm_sub_norm_le _ _
  · push Not at hG
    exact tendsto_norm_processCov_atTop_of_perronRoot_ge_one_of_mean_ge_one hΔt hr hdom h hM0 hG

/-- Necessity of `\rho(L) < 1` for covariance convergence (`prop:stability(ii)`). -/
theorem IsNBHawkesProcess.perronRoot_secondMomentMatrix_lt_one_of_tendsto_processCov {m : ℕ}
    [NeZero m] {Ω : Type*} [MeasurableSpace Ω] {μ β : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, MemLp (fun ω ↦ M 0 ω i) 2 P)
    {S_inf : Matrix (Fin m) (Fin m) ℝ} (hS : Tendsto (processCov P M) atTop (𝓝 S_inf)) :
    perronRoot
      (secondMomentMatrix (hawkesMeanMatrix β A Δt) (hawkesScaledExcitation A Δt) r) < 1 := by
  by_contra hge
  push Not at hge
  have hdiv := h.tendsto_norm_processCov_atTop_of_perronRoot_ge_one hΔt hr hdom hM0 hge
  exact not_tendsto_nhds_of_tendsto_atTop hdiv _ hS.norm

/-- Any strictly stationary solution with finite covariance satisfies `\rho(L) < 1`
(`prop:stability(ii)`, `nbhawkes.tex:714`). -/
theorem IsNBHawkesProcess.perronRoot_secondMomentMatrix_lt_one_of_isStrictlyStationary {m : ℕ}
    [NeZero m] {Ω : Type*} [MeasurableSpace Ω] {μ β : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (hstat : IsStrictlyStationary P M)
    (hM0 : ∀ i, MemLp (fun ω ↦ M 0 ω i) 2 P) :
    perronRoot
      (secondMomentMatrix (hawkesMeanMatrix β A Δt) (hawkesScaledExcitation A Δt) r) < 1 := by
  have hM_meas : ∀ k, Measurable (M k) := fun k ↦ (h.measurable_M k).mono (h.filtration_le k) le_rfl
  have hm_const : ∀ k, processMean P M k = processMean P M 0 := by
    intro k
    ext i
    have hmap := hstat.map_eq_zero hM_meas k
    rw [processMean_apply, processMean_apply,
      ← integral_map (hM_meas k).aemeasurable (measurable_pi_apply i).aestronglyMeasurable,
      ← integral_map (hM_meas 0).aemeasurable (measurable_pi_apply i).aestronglyMeasurable, hmap]
  have hS_const : ∀ k, processCov P M k = processCov P M 0 := by
    intro k
    ext i j
    have hmap := hstat.map_eq_zero hM_meas k
    rw [processCov_apply, processCov_apply, hm_const k]
    have hcont : Continuous fun x : Fin m → ℝ ↦
        (x i - processMean P M 0 i) * (x j - processMean P M 0 j) :=
      ((continuous_apply i).sub continuous_const).mul ((continuous_apply j).sub continuous_const)
    rw [← integral_map (hM_meas k).aemeasurable hcont.aestronglyMeasurable,
      ← integral_map (hM_meas 0).aemeasurable hcont.aestronglyMeasurable, hmap]
  have hS_lim : Tendsto (processCov P M) atTop (𝓝 (processCov P M 0)) := by
    have heq : processCov P M = fun _ ↦ processCov P M 0 := funext hS_const
    rw [heq]
    exact tendsto_const_nhds
  exact h.perronRoot_secondMomentMatrix_lt_one_of_tendsto_processCov hΔt hr hdom hM0 hS_lim

/-- Bundled equivalence for Proposition 1 (`prop:stability(i)` and `(ii)`). -/
theorem IsNBHawkesProcess.prop_stability_iff {m : ℕ} [NeZero m] {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, MemLp (fun ω ↦ M 0 ω i) 2 P) :
    (perronRoot (hawkesMeanMatrix β A Δt) < 1 ↔
      Tendsto (processMean P M) atTop
        (𝓝 ((1 - hawkesMeanMatrix β A Δt)⁻¹ *ᵥ hawkesDrift μ β Δt))) ∧
    (perronRoot
        (secondMomentMatrix (hawkesMeanMatrix β A Δt) (hawkesScaledExcitation A Δt) r) < 1 ↔
      ∃ S_inf : Matrix (Fin m) (Fin m) ℝ,
        Tendsto (processCov P M) atTop (𝓝 S_inf) ∧
        S_inf =
          secondMomentOp (hawkesMeanMatrix β A Δt) (hawkesScaledExcitation A Δt) r S_inf +
            covarianceForcing A Δt r
              ((1 - hawkesMeanMatrix β A Δt)⁻¹ *ᵥ hawkesDrift μ β Δt) ∧
        S_inf.vec =
          (1 -
            secondMomentMatrix (hawkesMeanMatrix β A Δt)
              (hawkesScaledExcitation A Δt) r)⁻¹ *ᵥ
            (covarianceForcing A Δt r
              ((1 - hawkesMeanMatrix β A Δt)⁻¹ *ᵥ hawkesDrift μ β Δt)).vec) := by
  have hM0_int : ∀ i, Integrable (fun ω ↦ M 0 ω i) P := fun i ↦ (hM0 i).integrable one_le_two
  refine ⟨⟨h.tendsto_processMean_of_perronRoot_lt_one hΔt hr hdom hM0_int,
      fun hm ↦ h.perronRoot_lt_one_of_tendsto_processMean hΔt hr hdom hM0_int hm⟩,
    ⟨h.tendsto_processCov_of_perronRoot_lt_one hΔt hr hdom hM0, ?_⟩⟩
  rintro ⟨S_inf, hS, _, _⟩
  exact h.perronRoot_secondMomentMatrix_lt_one_of_tendsto_processCov hΔt hr hdom hM0 hS

/-! ### Lag-`h` count autocovariance (`nbhawkes.tex:262`) -/

private theorem IsNBHawkesProcess.crossCov_Y_eq_crossCov_M {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (hp : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, MemLp (fun ω ↦ M 0 ω i) 2 P) {k n : ℕ} (hkn : k + 1 ≤ n) :
    crossCov P (fun ω j ↦ (Y n ω j : ℝ)) (fun ω j ↦ (Y k ω j : ℝ)) =
      crossCov P (M n) (fun ω j ↦ (Y k ω j : ℝ)) := by
  ext i j
  simp only [crossCov_apply]
  have hYn : MemLp (fun ω ↦ (Y n ω i : ℝ)) 2 P := (hp.memLp_two_step hΔt hr hdom hM0 n i).2
  have hYk : MemLp (fun ω ↦ (Y k ω j : ℝ)) 2 P := (hp.memLp_two_step hΔt hr hdom hM0 k j).2
  have hMn : MemLp (fun ω ↦ M n ω i) 2 P := (hp.memLp_two_step hΔt hr hdom hM0 n i).1
  have hYk_meas : Measurable[ℱ n] fun ω ↦ (Y k ω j : ℝ) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      ((measurable_pi_apply j).comp ((hp.measurable_Y k).mono (hp.monotone_filtration hkn) le_rfl))
  have htot :=
    integral_condCov_add_covariance_condExp (hp.filtration_le n) hYn hYk
  have hcc0 : cov[fun ω ↦ (Y n ω i : ℝ), fun ω ↦ (Y k ω j : ℝ); P | ℱ n] = 0 := by
    rw [condCov_comm]
    exact @condCov_of_stronglyMeasurable_left _ _ _ _ _ _ (hp.filtration_le n) _
      hYk_meas.stronglyMeasurable (hYk.integrable one_le_two)
  have hceZ : P[fun ω ↦ (Y k ω j : ℝ) | ℱ n] = fun ω ↦ (Y k ω j : ℝ) :=
    condExp_of_stronglyMeasurable (hp.filtration_le n) hYk_meas.stronglyMeasurable
      (hYk.integrable one_le_two)
  have hceX := condExp_Y_eval_ae hΔt hr hdom hp n i (hYn.integrable one_le_two)
  have hcov_ae :
      cov[P[fun ω ↦ (Y n ω i : ℝ) | ℱ n], fun ω ↦ (Y k ω j : ℝ); P] =
        cov[fun ω ↦ M n ω i, fun ω ↦ (Y k ω j : ℝ); P] := by
    rw [covariance_eq_sub (hYn.condExp one_le_two) hYk, covariance_eq_sub hMn hYk,
      integral_congr_ae hceX]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hceX] with ω hω
    simp only [Pi.mul_apply] at hω ⊢
    rw [hω]
  rw [hcc0] at htot
  simp only [Pi.zero_apply, integral_zero, zero_add, hceZ, hcov_ae] at htot
  exact htot.symm

private theorem IsNBHawkesProcess.crossCov_M_Y_add {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (hp : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, MemLp (fun ω ↦ M 0 ω i) 2 P) (k d : ℕ) :
    crossCov P (M ((k + 1) + d)) (fun ω j ↦ (Y k ω j : ℝ)) =
      (hawkesMeanMatrix β A Δt ^ d) * crossCov P (M (k + 1)) (fun ω j ↦ (Y k ω j : ℝ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    let n := (k + 1) + d
    have hstep_idx : (k + 1) + (d + 1) = n + 1 := by omega
    rw [hstep_idx, pow_succ', Matrix.mul_assoc, ← ih]
    ext i j
    simp only [crossCov_apply, Matrix.mul_apply]
    have hMn : ∀ l, MemLp (fun ω ↦ M n ω l) 2 P := fun l ↦ (hp.memLp_two_step hΔt hr hdom hM0 n l).1
    have hYn : ∀ l, MemLp (fun ω ↦ (Y n ω l : ℝ)) 2 P :=
      fun l ↦ (hp.memLp_two_step hΔt hr hdom hM0 n l).2
    have hYk : MemLp (fun ω ↦ (Y k ω j : ℝ)) 2 P := (hp.memLp_two_step hΔt hr hdom hM0 k j).2
    have hMn1 : MemLp (fun ω ↦ M (n + 1) ω i) 2 P :=
      (hp.memLp_two_step hΔt hr hdom hM0 (n + 1) i).1
    rw [covariance_eq_sub hMn1 hYk]
    have hrew : (fun ω ↦ M (n + 1) ω i) = fun ω ↦
        μ i * β i * Δt ^ 2 + (1 - β i * Δt) * M n ω i +
          Δt * ∑ l : Fin m, A i l * (Y n ω l : ℝ) := by
      funext ω
      rw [hp.step_eq n ω, hawkesCountMeanStep_apply]
    have hprod_rew :
        (fun ω ↦ M (n + 1) ω i * (Y k ω j : ℝ)) = fun ω ↦
          (μ i * β i * Δt ^ 2) * (Y k ω j : ℝ) +
            ((1 - β i * Δt) * (M n ω i * (Y k ω j : ℝ)) +
              ∑ l : Fin m, (Δt * A i l) * ((Y n ω l : ℝ) * (Y k ω j : ℝ))) := by
      funext ω
      rw [congrFun hrew ω]
      simp only [add_mul, mul_assoc, Finset.mul_sum, Finset.sum_mul, add_assoc]
    have hsum_int : Integrable
        (fun ω ↦ ∑ l : Fin m, (Δt * A i l) * ((Y n ω l : ℝ) * (Y k ω j : ℝ))) P :=
      integrable_finsetSum Finset.univ fun l _ ↦ ((hYn l).integrable_mul hYk).const_mul _
    have h1 : Integrable (fun ω ↦ (μ i * β i * Δt ^ 2) * (Y k ω j : ℝ)) P :=
      (hYk.integrable one_le_two).const_mul _
    have h2 : Integrable (fun ω ↦ (1 - β i * Δt) * (M n ω i * (Y k ω j : ℝ))) P :=
      ((hMn i).integrable_mul hYk).const_mul _
    have hEY_prod :
        (∫ ω, M (n + 1) ω i * (Y k ω j : ℝ) ∂P) =
          (μ i * β i * Δt ^ 2) * (∫ ω, (Y k ω j : ℝ) ∂P) +
            (1 - β i * Δt) * (∫ ω, M n ω i * (Y k ω j : ℝ) ∂P) +
            ∑ l : Fin m, (Δt * A i l) * (∫ ω, (Y n ω l : ℝ) * (Y k ω j : ℝ) ∂P) := by
      rw [hprod_rew,
        integral_add (f := fun ω ↦ (μ i * β i * Δt ^ 2) * (Y k ω j : ℝ))
          (g := fun ω ↦ (1 - β i * Δt) * (M n ω i * (Y k ω j : ℝ)) +
            ∑ l : Fin m, (Δt * A i l) * ((Y n ω l : ℝ) * (Y k ω j : ℝ))) h1 (h2.add hsum_int),
        integral_add (f := fun ω ↦ (1 - β i * Δt) * (M n ω i * (Y k ω j : ℝ)))
          (g := fun ω ↦ ∑ l : Fin m, (Δt * A i l) * ((Y n ω l : ℝ) * (Y k ω j : ℝ))) h2 hsum_int,
        integral_const_mul, integral_const_mul,
        integral_finsetSum (f := fun l ω ↦ (Δt * A i l) * ((Y n ω l : ℝ) * (Y k ω j : ℝ)))
          Finset.univ fun l _ ↦ ((hYn l).integrable_mul hYk).const_mul _]
      simp_rw [integral_const_mul]; ring
    have h3 : Integrable (fun _ : Ω ↦ μ i * β i * Δt ^ 2) P := integrable_const _
    have h4 : Integrable (fun ω ↦ (1 - β i * Δt) * M n ω i) P :=
      ((hMn i).integrable one_le_two).const_mul _
    have h5 : Integrable (fun ω ↦ Δt * ∑ l : Fin m, A i l * (Y n ω l : ℝ)) P :=
      (integrable_finsetSum Finset.univ fun l _ ↦
        ((hYn l).integrable one_le_two).const_mul _).const_mul _
    have hEM :
        (∫ ω, M (n + 1) ω i ∂P) =
          μ i * β i * Δt ^ 2 + (1 - β i * Δt) * (∫ ω, M n ω i ∂P) +
            ∑ l : Fin m, (Δt * A i l) * (∫ ω, (Y n ω l : ℝ) ∂P) := by
      rw [hrew,
        integral_add (f := fun ω ↦ μ i * β i * Δt ^ 2 + (1 - β i * Δt) * M n ω i)
          (g := fun ω ↦ Δt * ∑ l : Fin m, A i l * (Y n ω l : ℝ)) (h3.add h4) h5,
        integral_add (f := fun _ : Ω ↦ μ i * β i * Δt ^ 2)
          (g := fun ω ↦ (1 - β i * Δt) * M n ω i) h3 h4,
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_const_mul,
        integral_finsetSum (f := fun l ω ↦ A i l * (Y n ω l : ℝ))
          Finset.univ fun l _ ↦ (hYn l).integrable one_le_two |>.const_mul _,
        Finset.mul_sum]
      simp_rw [integral_const_mul]; ring_nf
    have hcov_M : cov[fun ω ↦ M n ω i, fun ω ↦ (Y k ω j : ℝ); P] =
        (∫ ω, M n ω i * (Y k ω j : ℝ) ∂P) - (∫ ω, M n ω i ∂P) * ∫ ω, (Y k ω j : ℝ) ∂P :=
      covariance_eq_sub (hMn i) hYk
    have hcov_Y : ∀ l : Fin m,
        (∫ ω, (Y n ω l : ℝ) * (Y k ω j : ℝ) ∂P) -
          (∫ ω, (Y n ω l : ℝ) ∂P) * ∫ ω, (Y k ω j : ℝ) ∂P =
        cov[fun ω ↦ M n ω l, fun ω ↦ (Y k ω j : ℝ); P] := fun l ↦
      (covariance_eq_sub (hYn l) hYk).symm.trans <| congrFun (congrFun
        (hp.crossCov_Y_eq_crossCov_M hΔt hr hdom hM0 (n := n) (Nat.le_add_right (k + 1) d)) l) j
    rw [show (∫ ω, ((fun ω ↦ M (n + 1) ω i) * fun ω ↦ (Y k ω j : ℝ)) ω ∂P) =
      ∫ ω, M (n + 1) ω i * (Y k ω j : ℝ) ∂P from rfl, hEY_prod, hEM]
    simp only [hawkesMeanMatrix_apply, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [show k + 1 + d = n from rfl, hcov_M]
    have hsum_combine :
        (∑ l : Fin m, Δt * A i l * ∫ ω, (Y n ω l : ℝ) * (Y k ω j : ℝ) ∂P) -
          ∑ l : Fin m, Δt * A i l * (∫ ω, (Y n ω l : ℝ) ∂P) * ∫ ω, (Y k ω j : ℝ) ∂P =
        ∑ l : Fin m, Δt * A i l * cov[fun ω ↦ M n ω l, fun ω ↦ (Y k ω j : ℝ); P] := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by rw [← hcov_Y l]; ring
    linarith [hsum_combine]

/-- Lag-`h` count autocovariance identity
`\mathrm{Cov}(\bm Y_{k+h}, \bm Y_k) = G^{h-1} \mathrm{Cov}(\bm M_{k+1}, \bm Y_k)`
for `h ≥ 1` (`nbhawkes.tex:262`). -/
theorem IsNBHawkesProcess.cov_count_lag {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hr : 0 < r) (hdom : MemHawkesDomain μ β A Δt)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (hp : IsNBHawkesProcess μ β A Δt r P ℱ M Y)
    (hM0 : ∀ i, MemLp (fun ω ↦ M 0 ω i) 2 P) (k : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    crossCov P (fun ω j ↦ (Y (k + h) ω j : ℝ)) (fun ω j ↦ (Y k ω j : ℝ)) =
      (hawkesMeanMatrix β A Δt ^ (h - 1)) *
        crossCov P (M (k + 1)) (fun ω j ↦ (Y k ω j : ℝ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [show k + (1 + d) = (k + 1) + d by omega, show 1 + d - 1 = d by omega,
    hp.crossCov_Y_eq_crossCov_M hΔt hr hdom hM0 (Nat.le_add_right (k + 1) d),
    hp.crossCov_M_Y_add hΔt hr hdom hM0 k d]

end Papers.arxiv_2610_22742
