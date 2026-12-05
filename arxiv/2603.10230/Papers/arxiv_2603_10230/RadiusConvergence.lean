module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Fang, Jihun Kim, Sen Na, James
   Demmel, Javad Lavaei, "A Trust-Region Interior-Point Stochastic Sequential Quadratic
   Programming Method", arXiv:2603.10230, https://arxiv.org/abs/2603.10230v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10230.LyapunovConvergence

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Almost-Sure Convergence of the Trust-Region Radius

Unconditional almost-sure square-summability and convergence to zero of the trust-region radii
`Δ_k` for the TR-IP-SSQP method of Fang, Kim, Na, Demmel, and Lavaei (`arXiv:2603.10230v1`,
Section 4.1):

1. **Geometric-power values of `barMu` (`barMu_mem_powers`)**: at every iteration `k` and outcome
   `ω`, the merit parameter `μ̄_k(ω)` lies in the countable geometric grid `{ρ^l μ̄_0 : l ∈ ℕ}`.
2. **Countable localization and stopped-event Robbins–Siegmund supermartingale**: for each
   `(k₀, l, M) : ℕ × ℕ × ℕ`, intersecting an `ℱ_{k₀-1}`-measurable initial-state box at step `k₀`
   with the `ℱ_{k₀+j-1/2}`-measurable stabilization event `E_j` makes the shifted Lyapunov
   potential `1_{E_j} (Φ^{k₀+j}_{μ, θ_{k₀+j}} - ν f_inf)` deterministically bounded and integrable
   without any extra integrability hypotheses on `(x_0, s_0, ε̄_0)`, yielding a Robbins–Siegmund
   almost-supermartingale on the shifted mid-iteration filtration `ℱ_{k₀+j-1/2}`.
3. **Almost-sure square-summability and convergence to zero (`ae_summable_delta_sq`,
   `ae_tendsto_delta_zero`)**: intersecting the Robbins–Siegmund dissipation-summability events
   over all `(k₀, l, M) : ℕ × ℕ × ℕ` yields `∑_k Δ_k² < ∞` almost surely and hence `Δ_k → 0`
   almost surely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_10230.barMu_mem_powers`
- `Papers.arxiv_2603_10230.ae_summable_delta_sq`
- `Papers.arxiv_2603_10230.ae_tendsto_delta_zero`

## Source correspondence

Anchored to `arXiv:2603.10230v1` (`sec4_fundamental_lemmas.tex:297-311`):

- `sec4_fundamental_lemmas.tex:297-311`:
  `barMu_mem_powers`, `ae_summable_delta_sq`, `ae_tendsto_delta_zero`.

## Formalization notes

In `sec4_fundamental_lemmas.tex:272-311`, `barMu_k` is `ℱ_{k-1/2}`-measurable rather than
`ℱ_{k-1}`-measurable and `K̄` is not assumed deterministic or measurable; conditioning on the
shifted mid-iteration filtration `ℱ_{k₀+j-1/2}` and localizing over the countable grid
`(k₀, l, M) : ℕ × ℕ × ℕ` recovers `\label{coro:radius_conv_zero}` unconditionally without extra
integrability or measurability hypotheses; see `Papers/arxiv_2603_10230/Counterexamples.lean` and
`Papers/arxiv_2603_10230/README.md`.
-/

public section

namespace Papers.arxiv_2603_10230

open Filter Matrix MeasureTheory Optimization Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal Topology

/-! ### 1. Geometric-Power Values of the Merit Parameter -/

/-- At every iteration `k` and outcome `ω`, the merit parameter `barMu k ω` equals `ρ^l * μ̄_0`
for some natural number `l : ℕ`. -/
theorem barMu_mem_powers {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) (k : ℕ) (ω : Ω) :
    ∃ l : ℕ, run.barMu k ω = run.inp.rho ^ l * run.inp.mu0 := by
  classical
  induction k with
  | zero =>
      rw [run.barMu_eq 0 ω, run.prevMu_zero]
      by_cases hacc : run.acc1At 0 ω
      · simp only [hacc, ↓reduceIte]
        rw [whileUpdateMu_def]
        split_ifs with hex
        · exact ⟨Nat.find hex, rfl⟩
        · exact ⟨0, by simp⟩
      · simp only [hacc, ↓reduceIte]
        exact ⟨0, by simp⟩
  | succ k ih =>
      obtain ⟨l, hl⟩ := ih
      rw [run.barMu_eq (k + 1) ω, run.prevMu_succ, hl]
      by_cases hacc : run.acc1At (k + 1) ω
      · simp only [hacc, ↓reduceIte]
        rw [whileUpdateMu_def]
        split_ifs with hex
        · exact ⟨Nat.find hex + l, by rw [pow_add, mul_assoc]⟩
        · exact ⟨l, rfl⟩
      · simp only [hacc, ↓reduceIte]
        exact ⟨l, rfl⟩

/-! ### 2. Local Measurability Helpers for `lyapunovPhi` and `predThreshAt` -/

private lemma stronglyMeasurable_euclidean_iff {Ω ι : Type*} [Finite ι]
    {m : MeasurableSpace Ω} {u : Ω → EuclideanSpace ℝ ι} :
    StronglyMeasurable[m] u ↔ ∀ i : ι, Measurable[m] (fun ω ↦ u ω i) := by
  cases nonempty_fintype ι
  constructor
  · intro hu i
    exact ((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable hu).measurable
  · intro hcoord
    let _ : MeasurableSpace Ω := m
    exact (EuclideanSpace.equiv ι ℝ).symm.continuous.comp_stronglyMeasurable
      (Measurable.of_eval hcoord).stronglyMeasurable

private lemma measurable_matrix_mul {Ω ι₁ ι₂ ι₃ : Type*} [Fintype ι₂]
    {m : MeasurableSpace Ω} {M : Ω → Matrix ι₁ ι₂ ℝ} {N : Ω → Matrix ι₂ ι₃ ℝ}
    (hM : ∀ i j, Measurable[m] (fun ω ↦ M ω i j))
    (hN : ∀ j k, Measurable[m] (fun ω ↦ N ω j k)) :
    ∀ i k, Measurable[m] (fun ω ↦ (M ω * N ω) i k) := fun i k ↦ by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ (hM i j).mul (hN j k)

private lemma measurable_matrix_det {Ω κ : Type*} [Fintype κ] [DecidableEq κ]
    {m : MeasurableSpace Ω} {M : Ω → Matrix κ κ ℝ}
    (hM : ∀ i j, Measurable[m] (fun ω ↦ M ω i j)) :
    Measurable[m] (fun ω ↦ (M ω).det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
  exact measurable_const.mul
    (Finset.measurable_prod (Finset.univ : Finset κ) fun i _ ↦ hM (σ i) i)

private lemma measurable_matrix_inv {Ω κ : Type*} [Fintype κ] [DecidableEq κ]
    {m : MeasurableSpace Ω} {M : Ω → Matrix κ κ ℝ}
    (hM : ∀ i j, Measurable[m] (fun ω ↦ M ω i j)) :
    ∀ i j, Measurable[m] (fun ω ↦ (M ω)⁻¹ i j) := by
  intro i j
  have hdet : Measurable[m] (fun ω ↦ (M ω).det) := measurable_matrix_det hM
  have hadj : Measurable[m] (fun ω ↦ (M ω).adjugate i j) := by
    let v : κ → ℝ := Pi.single i 1
    have heq : (fun ω ↦ (M ω).adjugate i j) = fun ω ↦ ((M ω).updateRow j v).det := by
      ext ω; exact Matrix.adjugate_apply (M ω) i j
    rw [heq]
    refine measurable_matrix_det fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr
      have hconst : (fun ω ↦ ((M ω).updateRow r v) r c) = fun _ ↦ v c := by
        ext ω; exact congrFun Matrix.updateRow_self c
      rw [hconst]; exact measurable_const
    · have hne : (fun ω ↦ ((M ω).updateRow j v) r c) = fun ω ↦ M ω r c := by
        ext ω; exact congrFun (Matrix.updateRow_ne hr) c
      rw [hne]; exact hM r c
  have heq : (fun ω ↦ (M ω)⁻¹ i j) = fun ω ↦ ((M ω).det)⁻¹ * (M ω).adjugate i j := by
    ext ω; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact hdet.inv.mul hadj

private lemma stronglyMeasurable_toEuclideanLin {Ω ι₁ ι₂ : Type*}
    [Finite ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {m : MeasurableSpace Ω} {M : Ω → Matrix ι₁ ι₂ ℝ} {u : Ω → EuclideanSpace ℝ ι₂}
    (hM : ∀ i j, Measurable[m] (fun ω ↦ M ω i j)) (hu : StronglyMeasurable[m] u) :
    StronglyMeasurable[m] (fun ω ↦ (M ω).toEuclideanLin (u ω)) := by
  cases nonempty_fintype ι₁
  rw [stronglyMeasurable_euclidean_iff] at hu ⊢
  intro i
  have heq : (fun ω ↦ (M ω).toEuclideanLin (u ω) i) = fun ω ↦ ∑ j, M ω i j * u ω j := rfl
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ (hM i j).mul (hu j)

private lemma measurable_opNorm_matrix {Ω ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {m : MeasurableSpace Ω} {M : Ω → Matrix ι₁ ι₂ ℝ}
    (hM : ∀ i j, Measurable[m] (fun ω ↦ M ω i j)) :
    Measurable[m] (fun ω ↦ ‖M ω‖) := by
  let _ : MeasurableSpace Ω := m
  have hmA : StronglyMeasurable M :=
    (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hM i j).stronglyMeasurable
  exact (continuous_norm.comp_stronglyMeasurable hmA).measurable

private lemma measurable_lyapunovPhi_const {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (ν μ : ℝ)
    (thetaIdx iterIdx : ℕ) :
    Measurable[run.ℱ_prev iterIdx] (lyapunovPhi reg ν μ thetaIdx iterIdx) := by
  have hx := reg.stronglyMeasurable_x iterIdx
  have hs := reg.stronglyMeasurable_s iterIdx
  have hf : Measurable[run.ℱ_prev iterIdx] (fun ω ↦ run.f (run.x iterIdx ω)) :=
    (reg.hf_c1.continuous.comp_stronglyMeasurable hx).measurable
  have hlog : Measurable[run.ℱ_prev iterIdx]
      (fun ω ↦ ∑ i : Fin n, Real.log (run.s iterIdx ω i / reg.upsilonS)) :=
    Finset.measurable_sum _ fun i _ ↦
      ((((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable hs).measurable).div_const
        reg.upsilonS).log
  have hviol : Measurable[run.ℱ_prev iterIdx]
      (fun ω ↦ ‖constraintResidual run.c run.h (run.x iterIdx ω) (run.s iterIdx ω)‖) := by
    have hc := reg.hc_c1.continuous.comp_stronglyMeasurable hx
    have hh := reg.hh_c1.continuous.comp_stronglyMeasurable hx
    have heq :
        (fun ω ↦ ‖constraintResidual run.c run.h (run.x iterIdx ω) (run.s iterIdx ω)‖) =
          fun ω ↦ Real.sqrt
            (‖run.c (run.x iterIdx ω)‖ ^ 2 +
              ‖run.h (run.x iterIdx ω) + run.s iterIdx ω‖ ^ 2) := by
      ext ω; rw [constraintResidual_def, ← norm_vcat_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    exact ((hc.norm.measurable.pow_const 2).add ((hh.add hs).norm.measurable.pow_const 2)).sqrt
  have heq :
      lyapunovPhi reg ν μ thetaIdx iterIdx =
        fun ω ↦ ν * (run.f (run.x iterIdx ω) -
              run.inp.theta thetaIdx *
                (∑ i : Fin n, Real.log (run.s iterIdx ω i / reg.upsilonS)) +
              μ * ‖constraintResidual run.c run.h (run.x iterIdx ω) (run.s iterIdx ω)‖) +
          ((1 - ν) / 2) * (run.delta iterIdx ω) ^ 2 +
          ((1 - ν) / 2) * run.barEps iterIdx ω := by
    ext ω; rw [lyapunovPhi_def, rescaledMerit_def]
  rw [heq]
  exact ((measurable_const.mul
      ((hf.sub (measurable_const.mul hlog)).add (measurable_const.mul hviol))).add
    (measurable_const.mul ((reg.measurable_delta iterIdx).pow_const 2))).add
      (measurable_const.mul (reg.measurable_barEps iterIdx))

private lemma measurable_predThreshAt {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (k : ℕ) :
    Measurable[run.ℱ_half k] (run.predThreshAt k) := by
  have hhalf := run.h_filt_half k
  have hxk := reg.stronglyMeasurable_x k
  have hsk := reg.stronglyMeasurable_s k
  have hδk := reg.measurable_delta k
  have hs_coord := stronglyMeasurable_euclidean_iff.mp hsk
  have hG_meas : ∀ i j, Measurable[run.ℱ_prev k]
      (fun ω ↦ jacobianMatrix run.c (run.x k ω) i j) := fun i j ↦ by
    have hcont : Continuous (fun x ↦ jacobianMatrix run.c x i j) := by
      simp only [jacobianMatrix_apply]
      exact (EuclideanSpace.proj i).continuous.comp
        ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          (reg.hc_c1.continuous_fderiv one_ne_zero))
    exact (hcont.comp_stronglyMeasurable hxk).measurable
  have hJ_meas : ∀ i j, Measurable[run.ℱ_prev k]
      (fun ω ↦ jacobianMatrix run.h (run.x k ω) i j) := fun i j ↦ by
    have hcont : Continuous (fun x ↦ jacobianMatrix run.h x i j) := by
      simp only [jacobianMatrix_apply]
      exact (EuclideanSpace.proj i).continuous.comp
        ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          (reg.hh_c1.continuous_fderiv one_ne_zero))
    exact (hcont.comp_stronglyMeasurable hxk).measurable
  have hA_meas : ∀ i j, Measurable[run.ℱ_prev k] (fun ω ↦ run.A k ω i j) := by
    intro i j
    cases i with
    | inl i1 =>
        cases j with
        | inl j1 => simpa [TRIPSQPRun.A_def, augmentedJacobian_def] using hG_meas i1 j1
        | inr j2 => simp [TRIPSQPRun.A_def, augmentedJacobian_def]
    | inr i2 =>
        cases j with
        | inl j1 => simpa [TRIPSQPRun.A_def, augmentedJacobian_def] using hJ_meas i2 j1
        | inr j2 =>
            by_cases hij : i2 = j2
            · subst hij
              simpa [TRIPSQPRun.A_def, augmentedJacobian_def, slackDiag_def] using hs_coord i2
            · simp [TRIPSQPRun.A_def, augmentedJacobian_def, slackDiag_def, hij]
  have hAt_meas : ∀ i j, Measurable[run.ℱ_prev k] (fun ω ↦ (run.A k ω)ᵀ i j) :=
    fun i j ↦ hA_meas j i
  have hAAt_inv : ∀ i j, Measurable[run.ℱ_prev k]
      (fun ω ↦ (run.A k ω * (run.A k ω)ᵀ)⁻¹ i j) :=
    measurable_matrix_inv (measurable_matrix_mul hA_meas hAt_meas)
  have hP_meas : ∀ i j, Measurable[run.ℱ_prev k]
      (fun ω ↦ nullProjector run.c run.h (run.x k ω) (run.s k ω) i j) := by
    intro i j
    have hprod := measurable_matrix_mul
      (measurable_matrix_mul hAt_meas hAAt_inv) hA_meas i j
    have heq : (fun ω ↦ nullProjector run.c run.h (run.x k ω) (run.s k ω) i j) =
        fun ω ↦ (1 : Matrix _ _ ℝ) i j -
          ((run.A k ω)ᵀ * (run.A k ω * (run.A k ω)ᵀ)⁻¹ * run.A k ω) i j := by
      ext ω; rw [reg.nullProjector_eq k ω, Matrix.sub_apply]
    rw [heq]
    exact measurable_const.sub hprod
  have hϑ_meas : StronglyMeasurable[run.ℱ_prev k] (run.vartheta k) := by
    rw [stronglyMeasurable_euclidean_iff]
    intro idx
    cases idx with
    | inl i =>
        have hcont : Continuous (fun x ↦ run.c x i) :=
          (EuclideanSpace.proj i).continuous.comp reg.hc_c1.continuous
        simpa [TRIPSQPRun.vartheta_def, constraintResidual_def] using
          (hcont.comp_stronglyMeasurable hxk).measurable
    | inr j =>
        have hcont : Continuous (fun x ↦ run.h x j) :=
          (EuclideanSpace.proj j).continuous.comp reg.hh_c1.continuous
        have heq : (fun ω ↦ run.vartheta k ω (Sum.inr j)) =
            fun ω ↦ run.h (run.x k ω) j + run.s k ω j := by
          ext ω; simp [TRIPSQPRun.vartheta_def, constraintResidual_def]
        rw [heq]
        exact (hcont.comp_stronglyMeasurable hxk).measurable.add (hs_coord j)
  have hestPsi_meas : StronglyMeasurable[run.ℱ_half k]
      (fun ω ↦ estPsi (n := n) (run.barG k ω) (run.inp.theta k)) := by
    rw [stronglyMeasurable_euclidean_iff]
    intro idx
    cases idx with
    | inl i =>
        simpa [estPsi_def] using (stronglyMeasurable_euclidean_iff.mp (run.hbarG_meas k)) i
    | inr j =>
        simp [estPsi_def, measurable_const]
  have hbarQ_meas : StronglyMeasurable[run.ℱ_half k] (run.barQ k) := by
    have hpPsi := stronglyMeasurable_toEuclideanLin
      (fun i j ↦ (hP_meas i j).mono hhalf le_rfl) hestPsi_meas
    rw [stronglyMeasurable_euclidean_iff]
    intro idx
    cases idx with
    | inl i =>
        simpa [TRIPSQPRun.barQ_def, estStationarity_def] using
          (stronglyMeasurable_euclidean_iff.mp hpPsi) i
    | inr j =>
        simpa [TRIPSQPRun.barQ_def, estStationarity_def, ← run.vartheta_def] using
          ((stronglyMeasurable_euclidean_iff.mp hϑ_meas) j).mono hhalf le_rfl
  have hbarW_entry : ∀ i j, Measurable[run.ℱ_half k] (fun ω ↦ run.barW k ω i j) := by
    intro i j
    cases i with
    | inl i1 =>
        cases j with
        | inl j1 => simpa [TRIPSQPRun.barW_def, augmentedHessian_def] using run.hbarH_meas k i1 j1
        | inr j2 => simp [TRIPSQPRun.barW_def, augmentedHessian_def]
    | inr i2 =>
        cases j with
        | inl j1 => simp [TRIPSQPRun.barW_def, augmentedHessian_def]
        | inr j2 => simp [TRIPSQPRun.barW_def, augmentedHessian_def, Matrix.one_apply]
  have hbarW_norm : Measurable[run.ℱ_half k] (fun ω ↦ ‖run.barW k ω‖) :=
    measurable_opNorm_matrix hbarW_entry
  have hq_norm := hbarQ_meas.norm.measurable
  have hmin : Measurable[run.ℱ_half k] (fun ω ↦ min (run.delta k ω) run.inp.epsS) :=
    (hδk.mono hhalf le_rfl).min measurable_const
  have hcr : Measurable[run.ℱ_half k]
      (fun ω ↦ cauchyRadius (min (run.delta k ω) run.inp.epsS)
        ‖run.barQ k ω‖ ‖run.barW k ω‖) := by
    have heq : (fun ω ↦ cauchyRadius (min (run.delta k ω) run.inp.epsS)
        ‖run.barQ k ω‖ ‖run.barW k ω‖) =
        {ω | ‖run.barW k ω‖ = 0}.piecewise
          (fun ω ↦ min (run.delta k ω) run.inp.epsS)
          (fun ω ↦ min (min (run.delta k ω) run.inp.epsS)
            (‖run.barQ k ω‖ / ‖run.barW k ω‖)) := by
      ext ω; rw [cauchyRadius_def]
      by_cases hw0 : run.barW k ω = 0 <;> simp [Set.piecewise, norm_eq_zero, hw0]
    rw [heq]
    exact Measurable.piecewise (measurableSet_eq_fun hbarW_norm measurable_const)
      hmin (hmin.min (hq_norm.div hbarW_norm))
  have heq : run.predThreshAt k = fun ω ↦
      -(run.inp.kappaFcd / 2) * ‖run.barQ k ω‖ *
        cauchyRadius (min (run.delta k ω) run.inp.epsS) ‖run.barQ k ω‖ ‖run.barW k ω‖ := by
    ext ω; rw [TRIPSQPRun.predThreshAt_def, predThreshold_def]
  rw [heq]
  exact (measurable_const.mul hq_norm).mul hcr

/-! ### 3. Initial-State Box, Stopped Events, and Deterministic Lyapunov Bounds -/

private def initBox {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) (k₀ M : ℕ) : Set Ω :=
  {ω | run.f (run.x k₀ ω) ≤ (M : ℝ) ∧
    (∀ i : Fin n, ((M : ℝ) + 1)⁻¹ ≤ run.s k₀ ω i) ∧
    run.barEps k₀ ω ≤ (M : ℝ)}

private def stoppedEvent {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) (k₀ M : ℕ) (μ : ℝ) (j : ℕ) : Set Ω :=
  initBox run k₀ M ∩
    ⋂ r ∈ Finset.Icc k₀ (k₀ + j),
      {ω | run.barMu r ω = μ ∧ (run.acc1At r ω → run.predVal r ω ≤ run.predThreshAt r ω)}

private lemma measurableSet_initBox {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (k₀ M : ℕ) :
    MeasurableSet[run.ℱ_prev k₀] (initBox run k₀ M) := by
  have hf : Measurable[run.ℱ_prev k₀] (fun ω ↦ run.f (run.x k₀ ω)) :=
    (reg.hf_c1.continuous.comp_stronglyMeasurable (reg.stronglyMeasurable_x k₀)).measurable
  have hs : ∀ i : Fin n, Measurable[run.ℱ_prev k₀] (fun ω ↦ run.s k₀ ω i) := fun i ↦
    ((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable
      (reg.stronglyMeasurable_s k₀)).measurable
  have heq : initBox run k₀ M =
      {ω | run.f (run.x k₀ ω) ≤ (M : ℝ)} ∩
        ((⋂ i : Fin n, {ω | ((M : ℝ) + 1)⁻¹ ≤ run.s k₀ ω i}) ∩
          {ω | run.barEps k₀ ω ≤ (M : ℝ)}) := by
    ext ω; simp [initBox]
  rw [heq]
  exact (measurableSet_le hf measurable_const).inter
    ((MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (hs i)).inter
      (measurableSet_le (reg.measurable_barEps k₀) measurable_const))

private lemma measurableSet_stoppedEvent {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    (k₀ M : ℕ) (μ : ℝ) (j : ℕ) :
    MeasurableSet[run.ℱ_half (k₀ + j)] (stoppedEvent run k₀ M μ j) := by
  have hinit : MeasurableSet[run.ℱ_half (k₀ + j)] (initBox run k₀ M) :=
    ((run.h_filt_half k₀).trans (run.ℱ_half.mono (Nat.le_add_right k₀ j))) _
      (measurableSet_initBox reg k₀ M)
  refine hinit.inter (Finset.measurableSet_biInter _ fun r hr ↦ ?_)
  have hle : run.ℱ_half r ≤ run.ℱ_half (k₀ + j) :=
    run.ℱ_half.mono (Finset.mem_Icc.mp hr).2
  have heq :
      {ω | run.barMu r ω = μ ∧ (run.acc1At r ω → run.predVal r ω ≤ run.predThreshAt r ω)} =
        {ω | run.barMu r ω = μ} ∩
          ({ω | run.acc1At r ω}ᶜ ∪ {ω | run.predVal r ω ≤ run.predThreshAt r ω}) := by
    ext ω; simp [imp_iff_not_or]
  rw [heq]
  exact hle _ ((measurableSet_eq_fun (reg.measurable_barMu r) measurable_const).inter
    ((reg.measurableSet_acc1At r).compl.union
      (measurableSet_le (reg.measurable_predVal r) (measurable_predThreshAt reg r))))

private lemma stoppedEvent_succ_subset {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) (k₀ M : ℕ) (μ : ℝ) (j : ℕ) :
    stoppedEvent run k₀ M μ (j + 1) ⊆ stoppedEvent run k₀ M μ j := by
  rintro ω ⟨hinit, hmem⟩
  refine ⟨hinit, ?_⟩
  simp only [Set.mem_iInter] at hmem ⊢
  intro r hr
  exact hmem r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
    (Finset.mem_Icc.mp hr).2.trans (Nat.le_succ _)⟩)

private lemma f_step_le {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (k : ℕ) (ω : Ω) :
    run.f (run.x (k + 1) ω) ≤
      run.f (run.x k ω) +
        (reg.kappaGradF * run.inp.deltaMax + (reg.LGradF / 2) * run.inp.deltaMax ^ 2) := by
  have hcf_nonneg :
      0 ≤ reg.kappaGradF * run.inp.deltaMax + (reg.LGradF / 2) * run.inp.deltaMax ^ 2 := by
    have := reg.hkappaGradF_nonneg
    have := reg.hLGradF_nonneg
    have := run.inp.hdeltaMax
    positivity
  by_cases hsucc : run.IsSuccessfulIter k ω
  · have hacc : run.acc1At k ω := (run.isSuccessfulIter_def k ω ▸ hsucc).1
    have hx1 : run.x (k + 1) ω = run.x k ω + (1 : ℝ) • run.deltaX k ω := by
      rw [(run.step_of_successful hsucc).1, run.xTrial_def, one_smul]
    have hdesc := Optimization.descent_lemma_of_gradient_lipschitzOn_segment (α := (1 : ℝ))
      zero_le_one (fun t ht ↦ reg.segment_mem_domX k ω ht)
      (fun z _ ↦ reg.hf_c1.differentiable one_ne_zero z) reg.hlip_gradF
    have hdx_le : ‖run.deltaX k ω‖ ≤ run.inp.deltaMax :=
      (run.norm_dTilde_le_delta hacc).2.trans (run.delta_bounds k ω).2
    have hinner :
        ⟪gradient run.f (run.x k ω), run.deltaX k ω⟫_ℝ ≤ reg.kappaGradF * run.inp.deltaMax :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul (reg.hgradF_bdd k ω) hdx_le (norm_nonneg _) reg.hkappaGradF_nonneg)
    have hdx_sq : ‖run.deltaX k ω‖ ^ 2 ≤ run.inp.deltaMax ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) run.inp.hdeltaMax.le).mpr hdx_le
    have hquad : (reg.LGradF / 2) * ‖run.deltaX k ω‖ ^ 2 ≤
        (reg.LGradF / 2) * run.inp.deltaMax ^ 2 :=
      mul_le_mul_of_nonneg_left hdx_sq (div_nonneg reg.hLGradF_nonneg two_pos.le)
    rw [hx1]
    simp only [one_mul, one_pow] at hdesc
    linarith
  · rw [(run.step_of_unsuccessful hsucc).1]
    linarith

private lemma f_add_le_of_mem_initBox {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    {k₀ M : ℕ} {ω : Ω} (hω : ω ∈ initBox run k₀ M) (r : ℕ) :
    run.f (run.x (k₀ + r) ω) ≤
      (M : ℝ) +
        (r : ℝ) * (reg.kappaGradF * run.inp.deltaMax +
          (reg.LGradF / 2) * run.inp.deltaMax ^ 2) := by
  induction r with
  | zero => simpa using hω.1
  | succ r ih =>
      have hstep := f_step_le reg (k₀ + r) ω
      rw [← Nat.add_assoc]
      push_cast
      linarith

private lemma slack_add_ge_of_mem_initBox {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} {k₀ M : ℕ} {ω : Ω} (hω : ω ∈ initBox run k₀ M)
    (r : ℕ) (i : Fin n) :
    (1 - run.inp.epsS) ^ r * ((M : ℝ) + 1)⁻¹ ≤ run.s (k₀ + r) ω i := by
  have h1mε : 0 < 1 - run.inp.epsS := sub_pos.mpr run.inp.hepsS.2
  induction r with
  | zero => simpa using hω.2.1 i
  | succ r ih =>
      have hstep : (1 - run.inp.epsS) * run.s (k₀ + r) ω i ≤ run.s (k₀ + r + 1) ω i := by
        by_cases hsucc : run.IsSuccessfulIter (k₀ + r) ω
        · rw [(run.step_of_successful hsucc).2.1]
          exact (run.slack_pos_and_fraction_to_boundary (k₀ + r) ω).2.1 i
        · rw [(run.step_of_unsuccessful hsucc).2.1]
          nlinarith [(run.slack_pos_and_fraction_to_boundary (k₀ + r) ω).1.pos i, run.inp.hepsS.1]
      calc (1 - run.inp.epsS) ^ (r + 1) * ((M : ℝ) + 1)⁻¹
          = (1 - run.inp.epsS) * ((1 - run.inp.epsS) ^ r * ((M : ℝ) + 1)⁻¹) := by
            rw [pow_succ']; ring
        _ ≤ (1 - run.inp.epsS) * run.s (k₀ + r) ω i := mul_le_mul_of_nonneg_left ih h1mε.le
        _ ≤ run.s (k₀ + r + 1) ω i := hstep

private lemma barEps_add_le_of_mem_initBox {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} {k₀ M : ℕ} {ω : Ω} (hω : ω ∈ initBox run k₀ M) (r : ℕ) :
    run.barEps (k₀ + r) ω ≤ run.inp.gamma ^ r * (M : ℝ) := by
  have hγ_pos : 0 < run.inp.gamma := zero_lt_one.trans run.inp.hgamma
  induction r with
  | zero => simpa using hω.2.2
  | succ r ih =>
      have hstep : run.barEps (k₀ + r + 1) ω ≤ run.inp.gamma * run.barEps (k₀ + r) ω := by
        have hdiv_le : run.barEps (k₀ + r) ω / run.inp.gamma ≤
            run.inp.gamma * run.barEps (k₀ + r) ω := by
          have h1 := div_le_self (run.barEps_pos (k₀ + r) ω).le run.inp.hgamma.le
          have h2 := le_mul_of_one_le_left (run.barEps_pos (k₀ + r) ω).le run.inp.hgamma.le
          exact h1.trans h2
        by_cases hsucc : run.IsSuccessfulIter (k₀ + r) ω
        · rw [(run.step_of_successful hsucc).2.2.2]
          split_ifs
          · exact le_rfl
          · exact hdiv_le
        · rw [(run.step_of_unsuccessful hsucc).2.2.2]
          exact hdiv_le
      calc run.barEps (k₀ + r + 1) ω
          ≤ run.inp.gamma * run.barEps (k₀ + r) ω := hstep
        _ ≤ run.inp.gamma * (run.inp.gamma ^ r * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left ih hγ_pos.le
        _ = run.inp.gamma ^ (r + 1) * (M : ℝ) := by rw [pow_succ']; ring

private lemma lyapunovPhi_sub_fInf_nonneg {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) {ν μ : ℝ}
    (hν : IsLyapunovWeight run.inp ν) (hμ : 0 ≤ μ) (k : ℕ) (ω : Ω) :
    0 ≤ lyapunovPhi reg ν μ k k ω - ν * reg.fInf := by
  rw [isLyapunovWeight_def] at hν
  obtain ⟨hν0, hν1, _⟩ := hν
  have hf := reg.fInf_le_rescaledMerit hμ (run.inp.htheta_pos k).le k ω
  have h1 : 0 ≤ ((1 - ν) / 2) * (run.delta k ω) ^ 2 := by
    have h1mν : 0 < 1 - ν := sub_pos.mpr hν1
    positivity
  have h2 : 0 ≤ ((1 - ν) / 2) * run.barEps k ω := by
    have h1mν : 0 < 1 - ν := sub_pos.mpr hν1
    have hε := run.barEps_pos k ω
    positivity
  rw [lyapunovPhi_def]
  nlinarith

private lemma lyapunovPhi_le_of_mem_initBox {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) {ν μ : ℝ}
    (hν : IsLyapunovWeight run.inp ν) (hμ : 0 ≤ μ) (k₀ M r : ℕ) :
    ∃ B : ℝ, ∀ ω ∈ initBox run k₀ M,
      |lyapunovPhi reg ν μ (k₀ + r) (k₀ + r) ω| ≤ B := by
  have hν_def := hν
  rw [isLyapunovWeight_def] at hν_def
  obtain ⟨hν0, hν1, _⟩ := hν_def
  have h1mν : 0 < 1 - ν := sub_pos.mpr hν1
  let low : ℝ := (1 - run.inp.epsS) ^ r * ((M : ℝ) + 1)⁻¹ / reg.upsilonS
  let U : ℝ :=
    ν * ((M : ℝ) +
          (r : ℝ) * (reg.kappaGradF * run.inp.deltaMax +
            (reg.LGradF / 2) * run.inp.deltaMax ^ 2) +
          run.inp.theta (k₀ + r) * (n : ℝ) * |Real.log low| +
          μ * (reg.kappaC + reg.kappaH + reg.upsilonS)) +
      ((1 - ν) / 2) * run.inp.deltaMax ^ 2 +
      ((1 - ν) / 2) * (run.inp.gamma ^ r * (M : ℝ))
  refine ⟨max |ν * reg.fInf| |U|, fun ω hω ↦ ?_⟩
  have hlow_bd : ν * reg.fInf ≤ lyapunovPhi reg ν μ (k₀ + r) (k₀ + r) ω := by
    linarith [lyapunovPhi_sub_fInf_nonneg reg hν hμ (k₀ + r) ω]
  have hf_bd := f_add_le_of_mem_initBox reg hω r
  have hlog_bd :
      -run.inp.theta (k₀ + r) *
          (∑ i : Fin n, Real.log (run.s (k₀ + r) ω i / reg.upsilonS)) ≤
        run.inp.theta (k₀ + r) * (n : ℝ) * |Real.log low| := by
    rcases reg.upsilonS_zero_or_pos with hn0 | hups_pos
    · subst hn0; simp
    · have h1mε : 0 < 1 - run.inp.epsS := sub_pos.mpr run.inp.hepsS.2
      have hlow_pos : 0 < low := by
        dsimp only [low]
        positivity
      have hsum_le :
          -(∑ i : Fin n, Real.log (run.s (k₀ + r) ω i / reg.upsilonS)) ≤
            (n : ℝ) * |Real.log low| := by
        rw [← Finset.sum_neg_distrib]
        have hterm : ∀ i : Fin n,
            -Real.log (run.s (k₀ + r) ω i / reg.upsilonS) ≤ |Real.log low| := fun i ↦ by
          have hdiv : low ≤ run.s (k₀ + r) ω i / reg.upsilonS :=
            div_le_div_of_nonneg_right (slack_add_ge_of_mem_initBox hω r i) hups_pos.le
          have hlg := Real.log_le_log hlow_pos hdiv
          linarith [neg_le_abs (Real.log low)]
        calc ∑ i : Fin n, -Real.log (run.s (k₀ + r) ω i / reg.upsilonS)
            ≤ ∑ _i : Fin n, |Real.log low| := Finset.sum_le_sum fun i _ ↦ hterm i
          _ = (n : ℝ) * |Real.log low| := by simp
      have hθ_pos := (run.inp.htheta_pos (k₀ + r)).le
      have hmul := mul_le_mul_of_nonneg_left hsum_le hθ_pos
      linarith
  have hviol_bd :
      μ * ‖constraintResidual run.c run.h (run.x (k₀ + r) ω) (run.s (k₀ + r) ω)‖ ≤
        μ * (reg.kappaC + reg.kappaH + reg.upsilonS) := by
    rw [← run.vartheta_def]
    exact mul_le_mul_of_nonneg_left (reg.norm_vartheta_le (k₀ + r) ω) hμ
  have hmerit_bd :
      rescaledMerit run.f run.c run.h reg.upsilonS μ (run.inp.theta (k₀ + r))
          (run.x (k₀ + r) ω) (run.s (k₀ + r) ω) ≤
        (M : ℝ) +
          (r : ℝ) * (reg.kappaGradF * run.inp.deltaMax +
            (reg.LGradF / 2) * run.inp.deltaMax ^ 2) +
          run.inp.theta (k₀ + r) * (n : ℝ) * |Real.log low| +
          μ * (reg.kappaC + reg.kappaH + reg.upsilonS) := by
    rw [rescaledMerit_def]; linarith
  have hδ_bd : (run.delta (k₀ + r) ω) ^ 2 ≤ run.inp.deltaMax ^ 2 :=
    (sq_le_sq₀ (run.delta_bounds (k₀ + r) ω).1.le run.inp.hdeltaMax.le).mpr
      (run.delta_bounds (k₀ + r) ω).2
  have hε_bd := barEps_add_le_of_mem_initBox hω r
  have hup_bd : lyapunovPhi reg ν μ (k₀ + r) (k₀ + r) ω ≤ U := by
    rw [lyapunovPhi_def]
    have h1 := mul_le_mul_of_nonneg_left hmerit_bd hν0.le
    have h2 := mul_le_mul_of_nonneg_left hδ_bd (half_pos h1mν).le
    have h3 := mul_le_mul_of_nonneg_left hε_bd (half_pos h1mν).le
    dsimp only [U]
    linarith
  exact abs_le.mpr ⟨by linarith [neg_abs_le (ν * reg.fInf), le_max_left |ν * reg.fInf| |U|],
    hup_bd.trans ((le_abs_self U).trans (le_max_right |ν * reg.fInf| |U|))⟩

private lemma integrable_indicator_lyapunovPhi_of_subset_initBox
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) {ν μ : ℝ}
    (hν : IsLyapunovWeight run.inp ν) (hμ : 0 ≤ μ) (k₀ M r : ℕ)
    {E : Set Ω} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ initBox run k₀ M) :
    Integrable (E.indicator (lyapunovPhi reg ν μ (k₀ + r) (k₀ + r))) P := by
  obtain ⟨B, hB⟩ := lyapunovPhi_le_of_mem_initBox reg hν hμ k₀ M r
  have hmeas : Measurable (E.indicator (lyapunovPhi reg ν μ (k₀ + r) (k₀ + r))) :=
    ((measurable_lyapunovPhi_const reg ν μ (k₀ + r) (k₀ + r)).mono
      (run.ℱ_prev.le (k₀ + r)) le_rfl).indicator hE_meas
  refine Integrable.of_bound hmeas.aestronglyMeasurable (max B 0) (ae_of_all P fun ω ↦ ?_)
  by_cases h : ω ∈ E
  · simp only [Set.indicator_of_mem h, Real.norm_eq_abs]
    exact (hB ω (hE_sub h)).trans (le_max_left B 0)
  · simp [h]

/-! ### 4. Localized Robbins–Siegmund Supermartingale and Almost-Sure Convergence -/

private lemma ae_summable_stopped_delta_sq
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    (hZO : IsZerothOrderOracle run P)
    {ν : ℝ} (hν : IsLyapunovWeight run.inp ν)
    (hpf : run.inp.pf ≤ ((1 - ν) ^ 2 / (16 * ν ^ 2)) * (1 - 1 / run.inp.gamma) ^ 2)
    (k₀ l M : ℕ) :
    ∀ᵐ ω ∂P, Summable (fun j : ℕ ↦
      (stoppedEvent run k₀ M (run.inp.rho ^ l * run.inp.mu0) j).indicator
        (fun ω' ↦ ((1 - ν) / 2) * (1 - 1 / run.inp.gamma ^ 2) *
          (run.delta (k₀ + j) ω') ^ 2) ω) := by
  have hν_def := hν
  rw [isLyapunovWeight_def] at hν_def
  obtain ⟨_, hν1, _⟩ := hν_def
  have h1mν : 0 < 1 - ν := sub_pos.mpr hν1
  have hγ_pos : 0 < run.inp.gamma := zero_lt_one.trans run.inp.hgamma
  have hγ_sq_gt : 1 < run.inp.gamma ^ 2 := one_lt_pow₀ run.inp.hgamma two_ne_zero
  have hcD_pos : 0 < ((1 - ν) / 2) * (1 - 1 / run.inp.gamma ^ 2) := by
    have hinv_lt : 1 / run.inp.gamma ^ 2 < 1 := (div_lt_one (by positivity)).mpr hγ_sq_gt
    exact mul_pos (half_pos h1mν) (sub_pos.mpr hinv_lt)
  let μ : ℝ := run.inp.rho ^ l * run.inp.mu0
  have hμ_pos : 0 < μ := mul_pos (pow_pos (zero_lt_one.trans run.inp.hrho) l) run.inp.hmu0
  let ℱ_shift : Filtration ℕ ‹MeasurableSpace Ω› :=
    { seq := fun j ↦ run.ℱ_half (k₀ + j)
      mono' := fun _ _ hij ↦ run.ℱ_half.mono (Nat.add_le_add_left hij k₀)
      le' := fun j ↦ run.ℱ_half.le (k₀ + j) }
  let E : ℕ → Set Ω := fun j ↦ stoppedEvent run k₀ M μ j
  let Φ : ℕ → Ω → ℝ := fun j ω ↦
    lyapunovPhi reg ν μ (k₀ + j) (k₀ + j) ω - ν * reg.fInf
  let V : ℕ → Ω → ℝ := fun j ↦ (E j).indicator (Φ j)
  let β : ℕ → Ω → ℝ := fun _ _ ↦ 0
  let D : ℕ → Ω → ℝ := fun j ↦
    (E j).indicator (fun ω ↦
      ((1 - ν) / 2) * (1 - 1 / run.inp.gamma ^ 2) * (run.delta (k₀ + j) ω) ^ 2)
  let ξ : ℕ → Ω → ℝ := fun _ _ ↦ 0
  have hE_meas : ∀ j, MeasurableSet[ℱ_shift j] (E j) := fun j ↦
    measurableSet_stoppedEvent reg k₀ M μ j
  have hE_amb : ∀ j, MeasurableSet (E j) := fun j ↦
    ℱ_shift.le j _ (hE_meas j)
  have hE_sub : ∀ j, E j ⊆ initBox run k₀ M := fun _ _ h ↦ h.1
  have hV_adp : StronglyAdapted ℱ_shift V := fun j ↦
    ((((measurable_lyapunovPhi_const reg ν μ (k₀ + j) (k₀ + j)).mono
        (run.h_filt_half (k₀ + j)) le_rfl).sub measurable_const).indicator
      (hE_meas j)).stronglyMeasurable
  have hD_adp : StronglyAdapted ℱ_shift D := fun j ↦
    ((measurable_const.mul
        (((reg.measurable_delta (k₀ + j)).mono
          (run.h_filt_half (k₀ + j)) le_rfl).pow_const 2)).indicator
      (hE_meas j)).stronglyMeasurable
  have hΦ_int : ∀ j r, Integrable ((E j).indicator (Φ r)) P := fun j r ↦ by
    have heq : (E j).indicator (Φ r) =
        (E j).indicator (lyapunovPhi reg ν μ (k₀ + r) (k₀ + r)) -
          (E j).indicator (fun _ ↦ ν * reg.fInf) := by
      ext ω; by_cases h : ω ∈ E j <;> simp [Φ, h]
    rw [heq]
    exact (integrable_indicator_lyapunovPhi_of_subset_initBox reg hν hμ_pos.le k₀ M r
      (hE_amb j) (hE_sub j)).sub ((integrable_const _).indicator (hE_amb j))
  have hV_nonneg : ∀ j, 0 ≤ᵐ[P] V j := fun j ↦ ae_of_all P fun ω ↦ by
    by_cases h : ω ∈ E j
    · simp only [V, Φ, Set.indicator_of_mem h]
      exact lyapunovPhi_sub_fInf_nonneg reg hν hμ_pos.le (k₀ + j) ω
    · simp [V, h]
  have hD_nonneg : ∀ j, 0 ≤ᵐ[P] D j := fun j ↦ ae_of_all P fun ω ↦ by
    by_cases h : ω ∈ E j
    · simp only [D, Set.indicator_of_mem h]
      exact mul_nonneg hcD_pos.le (sq_nonneg _)
    · simp [D, h]
  have hcond : ∀ j,
      P[V (j + 1) | ℱ_shift j] ≤ᵐ[P] fun ω ↦ (1 + β j ω) * V j ω - D j ω + ξ j ω := by
    intro j
    have hpwise : ∀ ω, V (j + 1) ω ≤ (E j).indicator (Φ (j + 1)) ω := fun ω ↦ by
      by_cases h1 : ω ∈ E (j + 1)
      · have h0 : ω ∈ E j := stoppedEvent_succ_subset run k₀ M μ j h1
        simp [V, Set.indicator_of_mem h1, Set.indicator_of_mem h0]
      · simp only [V, Set.indicator_of_notMem h1]
        by_cases h0 : ω ∈ E j
        · simp only [Set.indicator_of_mem h0, Φ]
          exact lyapunovPhi_sub_fInf_nonneg reg hν hμ_pos.le (k₀ + (j + 1)) ω
        · simp [h0]
    have hmono := condExp_mono (m := ℱ_shift j) (hΦ_int (j + 1) (j + 1))
      (hΦ_int j (j + 1)) (ae_of_all P hpwise)
    let diff : Ω → ℝ := fun ω ↦
      lyapunovPhi reg ν μ (k₀ + j + 1) (k₀ + j + 1) ω -
        lyapunovPhi reg ν μ (k₀ + j) (k₀ + j) ω
    have hsplit : (E j).indicator (Φ (j + 1)) = (E j).indicator diff + V j := by
      ext ω
      by_cases h : ω ∈ E j
      · simp only [Set.indicator_of_mem h, Pi.add_apply, V, Φ, diff, Nat.add_assoc]
        ring
      · simp [V, h]
    have hint_cur : Integrable ((E j).indicator (lyapunovPhi reg ν μ (k₀ + j) (k₀ + j))) P :=
      integrable_indicator_lyapunovPhi_of_subset_initBox reg hν hμ_pos.le k₀ M j
        (hE_amb j) (hE_sub j)
    have hint_next :
        Integrable ((E j).indicator (lyapunovPhi reg ν μ (k₀ + j + 1) (k₀ + j + 1))) P :=
      integrable_indicator_lyapunovPhi_of_subset_initBox reg hν hμ_pos.le k₀ M (j + 1)
        (hE_amb j) (hE_sub j)
    have hdiff_int : Integrable ((E j).indicator diff) P := by
      have heq : (E j).indicator diff =
          (E j).indicator (lyapunovPhi reg ν μ (k₀ + j + 1) (k₀ + j + 1)) -
            (E j).indicator (lyapunovPhi reg ν μ (k₀ + j) (k₀ + j)) := by
        ext ω; by_cases h : ω ∈ E j <;> simp [diff, h]
      rw [heq]; exact hint_next.sub hint_cur
    have hadd := condExp_add hdiff_int (hΦ_int j j) (ℱ_shift j)
    have hce_V : P[V j | ℱ_shift j] = V j :=
      condExp_of_stronglyMeasurable (ℱ_shift.le j) (hV_adp j) (hΦ_int j j)
    have hE_stab : ∀ ω ∈ E j, run.barMu (k₀ + j) ω = μ ∧
        (run.acc1At (k₀ + j) ω →
          run.predVal (k₀ + j) ω ≤ run.predThreshAt (k₀ + j) ω) := fun ω hω ↦ by
      have hmem := hω.2
      simp only [Set.mem_iInter] at hmem
      exact hmem (k₀ + j) (Finset.mem_Icc.mpr ⟨Nat.le_add_right k₀ j, le_rfl⟩)
    have hdrift := condExp_half_lyapunovPhi_diff_le reg hZO hν hpf (k₀ + j) hμ_pos.le
      (hE_meas j) hE_stab hint_cur hint_next
    filter_upwards [hmono, hadd, hdrift] with ω hmon ha hd
    rw [hsplit] at hmon
    rw [hce_V] at ha
    simp only [Pi.add_apply] at ha
    have hnegD :
        (E j).indicator (fun ω' ↦ ((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1) *
          (run.delta (k₀ + j) ω') ^ 2) ω = -D j ω := by
      by_cases h : ω ∈ E j
      · simp only [D, Set.indicator_of_mem h]; ring
      · simp [D, h]
    rw [hnegD] at hd
    dsimp only [β, ξ]
    linarith
  have hASM : IsAlmostSupermartingale V β D ξ ℱ_shift P := by
    rw [isAlmostSupermartingale_iff]
    exact ⟨hV_adp, fun _ ↦ stronglyMeasurable_const, hD_adp, fun _ ↦ stronglyMeasurable_const,
      fun j ↦ hΦ_int j j, hV_nonneg, fun _ ↦ ae_of_all P fun _ ↦ le_rfl,
      hD_nonneg, fun _ ↦ ae_of_all P fun _ ↦ le_rfl, hcond⟩
  exact (hASM.ae_summable_and_exists_tendsto
    (ae_of_all P fun _ ↦ summable_zero) (ae_of_all P fun _ ↦ summable_zero)).1

/-- Almost-sure square-summability of trust-region radii: under `BarrierRegularity`,
`MeritStabilizes`, `IsZerothOrderOracle`, an admissible weight `ν`, and
`p_f ≤ ((1 - ν)² / (16 ν²)) (1 - 1 / γ)²`, we have `∑_k Δ_k² < ∞` almost surely. -/
theorem ae_summable_delta_sq
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    {KBar : Ω → ℕ} {muHat ν : ℝ}
    (hStab : MeritStabilizes run KBar muHat)
    (hZO : IsZerothOrderOracle run P)
    (hν : IsLyapunovWeight run.inp ν)
    (hpf : run.inp.pf ≤ ((1 - ν) ^ 2 / (16 * ν ^ 2)) * (1 - 1 / run.inp.gamma) ^ 2) :
    ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ (run.delta k ω) ^ 2) := by
  have hν_def := hν
  rw [isLyapunovWeight_def] at hν_def
  obtain ⟨_, hν1, _⟩ := hν_def
  have h1mν : 0 < 1 - ν := sub_pos.mpr hν1
  have hγ_pos : 0 < run.inp.gamma := zero_lt_one.trans run.inp.hgamma
  have hγ_sq_gt : 1 < run.inp.gamma ^ 2 := one_lt_pow₀ run.inp.hgamma two_ne_zero
  have hcD_pos : 0 < ((1 - ν) / 2) * (1 - 1 / run.inp.gamma ^ 2) := by
    have hinv_lt : 1 / run.inp.gamma ^ 2 < 1 := (div_lt_one (by positivity)).mpr hγ_sq_gt
    exact mul_pos (half_pos h1mν) (sub_pos.mpr hinv_lt)
  have hall :
      ∀ᵐ ω ∂P, ∀ (k₀ l M : ℕ), Summable (fun j : ℕ ↦
        (stoppedEvent run k₀ M (run.inp.rho ^ l * run.inp.mu0) j).indicator
          (fun ω' ↦ ((1 - ν) / 2) * (1 - 1 / run.inp.gamma ^ 2) *
            (run.delta (k₀ + j) ω') ^ 2) ω) :=
    ae_all_iff.mpr fun k₀ ↦ ae_all_iff.mpr fun l ↦ ae_all_iff.mpr fun M ↦
      ae_summable_stopped_delta_sq reg hZO hν hpf k₀ l M
  rw [meritStabilizes_def] at hStab
  filter_upwards [hall] with ω hω
  let k₀ : ℕ := KBar ω
  obtain ⟨l, hl⟩ := barMu_mem_powers run k₀ ω
  let Sinv : ℝ := ∑ i : Fin n, (run.s k₀ ω i)⁻¹
  let M : ℕ := ⌈max (run.f (run.x k₀ ω)) (max Sinv (run.barEps k₀ ω))⌉₊
  have hinit : ω ∈ initBox run k₀ M := by
    have hM_ge : max (run.f (run.x k₀ ω)) (max Sinv (run.barEps k₀ ω)) ≤ (M : ℝ) :=
      Nat.le_ceil _
    refine ⟨(le_max_left _ _).trans hM_ge, fun i ↦ ?_,
      ((le_max_right _ _).trans (le_max_right _ _)).trans hM_ge⟩
    have hs_pos : 0 < run.s k₀ ω i := (run.slack_pos_and_fraction_to_boundary k₀ ω).1.pos i
    have hinv_le : (run.s k₀ ω i)⁻¹ ≤ Sinv :=
      Finset.single_le_sum (fun r _ ↦
        inv_nonneg.mpr ((run.slack_pos_and_fraction_to_boundary k₀ ω).1.pos r).le)
        (Finset.mem_univ i)
    have hinv_M : (run.s k₀ ω i)⁻¹ ≤ (M : ℝ) + 1 := by
      have hS : Sinv ≤ (M : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hM_ge
      linarith
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    exact (inv_le_comm₀ hM1_pos hs_pos).mpr hinv_M
  have hmem_all : ∀ j : ℕ, ω ∈ stoppedEvent run k₀ M (run.inp.rho ^ l * run.inp.mu0) j := by
    intro j
    refine ⟨hinit, ?_⟩
    simp only [Set.mem_iInter]
    intro r hr
    obtain ⟨hmu_eq, _, hthresh⟩ := hStab.2 ω r (Finset.mem_Icc.mp hr).1
    exact ⟨hmu_eq.trans hl, hthresh⟩
  have hsum_scaled :
      Summable (fun j : ℕ ↦
        ((1 - ν) / 2) * (1 - 1 / run.inp.gamma ^ 2) * (run.delta (k₀ + j) ω) ^ 2) := by
    have h := hω k₀ l M
    refine h.congr fun j ↦ ?_
    simp [Set.indicator_of_mem (hmem_all j)]
  have hsum_shift : Summable (fun j : ℕ ↦ (run.delta (j + k₀) ω) ^ 2) := by
    have h := hsum_scaled.mul_left (((1 - ν) / 2) * (1 - 1 / run.inp.gamma ^ 2))⁻¹
    refine h.congr fun j ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ hcD_pos.ne', one_mul, Nat.add_comm]
  exact (summable_nat_add_iff k₀).mp hsum_shift

/-- Almost-sure convergence of the trust-region radius to zero: under `BarrierRegularity`,
`MeritStabilizes`, `IsZerothOrderOracle`, an admissible weight `ν`, and
`p_f ≤ ((1 - ν)² / (16 ν²)) (1 - 1 / γ)²`, we have `Δ_k → 0` almost surely. -/
theorem ae_tendsto_delta_zero
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    {KBar : Ω → ℕ} {muHat ν : ℝ}
    (hStab : MeritStabilizes run KBar muHat)
    (hZO : IsZerothOrderOracle run P)
    (hν : IsLyapunovWeight run.inp ν)
    (hpf : run.inp.pf ≤ ((1 - ν) ^ 2 / (16 * ν ^ 2)) * (1 - 1 / run.inp.gamma) ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ run.delta k ω) atTop (𝓝 0) := by
  filter_upwards [ae_summable_delta_sq reg hStab hZO hν hpf] with ω hsum
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (run.delta_bounds k ω).1.le

end Papers.arxiv_2603_10230
