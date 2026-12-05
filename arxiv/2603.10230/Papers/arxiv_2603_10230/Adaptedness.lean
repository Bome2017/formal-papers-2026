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

public import Papers.arxiv_2603_10230.Regularity

/-!
# Filtration Adaptedness and Event Measurability for TR-IP-SSQP

Inductive measurability and filtration-adaptedness theory for the stochastic iterates, merit
parameters, trial points, and oracle/acceptance events of the TR-IP-SSQP method
(`arXiv:2603.10230v1`, Sections 3 and 4):

1. **Euclidean and matrix Borel measurability helpers**: coordinate characterization of
   `StronglyMeasurable` on `EuclideanSpace ℝ`, entrywise measurability of matrix products,
   determinants, adjugates, and inverses, and countable-stopping measurability of `whileUpdateMu`.
2. **Interleaved filtration adaptedness (`adapted_state`)**: `(x_k, s_k, Δ_k, ε̄_k, prevMu_k)` are
   `ℱ_{k-1}`-measurable, `(barMu_k, xTrial_k, sTrial_k, predVal_k)` and `{acc1At_k}` are
   `ℱ_{k-1/2}`-measurable, and `{IsSuccessfulIter_k}` is `ℱ_k`-measurable.
3. **Oracle event measurability**: `eventA k` is `ℱ_{k-1/2}`-measurable and `errF k`, `errFs k`,
   `eventB k` are `ℱ_k`-measurable.

## Main declarations

- `Papers.arxiv_2603_10230.BarrierRegularity.adapted_state`
- `Papers.arxiv_2603_10230.BarrierRegularity.stronglyMeasurable_x`, `stronglyMeasurable_s`,
  `measurable_delta`, `measurable_barEps`, `measurable_prevMu`, `measurable_barMu`,
  `stronglyMeasurable_deltaX`, `stronglyMeasurable_deltaS`, `stronglyMeasurable_xTrial`,
  `stronglyMeasurable_sTrial`, `measurable_predVal`
- `Papers.arxiv_2603_10230.BarrierRegularity.measurableSet_eventA`, `measurable_errF`,
  `measurable_errFs`, `measurableSet_eventB`

## Source correspondence

Anchored to `arXiv:2603.10230v1` (`sec3.tex:11-40`, `sec3_alg_design.tex:4-36, 130-134`,
`sec4.tex:6-9`): provides the formal `ℱ_{k-1}` / `ℱ_{k-1/2}` / `ℱ_k` adaptedness required by the
conditional expectation and martingale arguments in Section 4.

## Formalization notes

In `sec4_fundamental_lemmas.tex:272-278`, `barMu_k` is
`ℱ_{k-1/2}`-measurable (`measurable_barMu`) rather than `ℱ_{k-1}`-measurable because the `while`
loop at Line 8 depends on `ḡ_k`; see `Papers/arxiv_2603_10230/Counterexamples.lean` and
`Papers/arxiv_2603_10230/README.md`.
-/

public section

namespace Papers.arxiv_2603_10230

open Filter Matrix MeasureTheory Optimization Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace BarrierRegularity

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
  exact measurable_const.mul (Finset.measurable_prod (Finset.univ : Finset κ) fun i _ ↦ hM (σ i) i)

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

private lemma measurable_whileUpdateMu {Ω : Type*} {m : MeasurableSpace Ω}
    {ρ : ℝ} {prev : Ω → ℝ} {a b : Ω → ℝ} {thresh : Ω → ℝ}
    (hprev : Measurable[m] prev) (ha : Measurable[m] a) (hb : Measurable[m] b)
    (hthresh : Measurable[m] thresh) :
    Measurable[m] (fun ω ↦ whileUpdateMu ρ (prev ω) (fun μ ↦ a ω + μ * b ω) (thresh ω)) := by
  classical
  let _ : MeasurableSpace Ω := m
  let P : ℕ → Set Ω := fun l ↦ {ω | a ω + (ρ ^ l * prev ω) * b ω ≤ thresh ω}
  have hP : ∀ l : ℕ, MeasurableSet (P l) := fun l ↦
    measurableSet_le (ha.add ((measurable_const.mul hprev).mul hb)) hthresh
  let firstAt : ℕ → Set Ω := fun l ↦ P l \ ⋃ j < l, P j
  have hfirst_meas : ∀ l : ℕ, MeasurableSet (firstAt l) := fun l ↦
    (hP l).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hP j)
  let gSeq : ℕ → Ω → ℝ := fun N ω ↦
    prev ω + ∑ l ∈ Finset.range N, (firstAt l).indicator (fun ω' ↦ ρ ^ l * prev ω' - prev ω') ω
  have hgSeq_meas : ∀ N : ℕ, Measurable (gSeq N) := fun N ↦
    hprev.add (Finset.measurable_sum _ fun l _ ↦
      Measurable.indicator ((measurable_const.mul hprev).sub hprev) (hfirst_meas l))
  refine measurable_of_tendsto_metrizable hgSeq_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  rw [whileUpdateMu_def]
  by_cases hex : ∃ l : ℕ, a ω + (ρ ^ l * prev ω) * b ω ≤ thresh ω
  · simp only [hex, ↓reduceDIte]
    let l₀ := Nat.find hex
    have hmem0 : ω ∈ firstAt l₀ := by
      refine ⟨Nat.find_spec hex, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro j hj
      exact Nat.find_min hex hj
    have hdisj : ∀ l ≠ l₀, ω ∉ firstAt l := by
      intro l hne hl
      rcases lt_trichotomy l l₀ with hlt | rfl | hgt
      · exact Nat.find_min hex hlt hl.1
      · exact hne rfl
      · exact hl.2 (Set.mem_iUnion₂.mpr ⟨l₀, hgt, hmem0.1⟩)
    refine tendsto_atTop_of_eventually_const (i₀ := l₀ + 1) fun N hN ↦ ?_
    dsimp only [gSeq]
    rw [Finset.sum_eq_single l₀]
    · rw [Set.indicator_of_mem hmem0]; ring
    · intro l _ hne; exact Set.indicator_of_notMem (hdisj l hne) _
    · intro hnot; exact absurd (Finset.mem_range.mpr hN) hnot
  · simp only [hex, ↓reduceDIte]
    have hnot : ∀ l : ℕ, ω ∉ firstAt l := fun l hl ↦ hex ⟨l, hl.1⟩
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ ?_
    dsimp only [gSeq]
    simp [Set.indicator_of_notMem (hnot _)]

variable {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {run : TRIPSQPRun d m n Ω}
  (reg : BarrierRegularity run)

private lemma adapted_step_aux (reg : BarrierRegularity run) (k : ℕ)
    (hxk : StronglyMeasurable[run.ℱ_prev k] (run.x k))
    (hsk : StronglyMeasurable[run.ℱ_prev k] (run.s k))
    (hδk : Measurable[run.ℱ_prev k] (run.delta k))
    (hεk : Measurable[run.ℱ_prev k] (run.barEps k))
    (hprevk : Measurable[run.ℱ_prev k] (run.prevMu k)) :
    StronglyMeasurable[run.ℱ_prev k] (run.x k) ∧
    StronglyMeasurable[run.ℱ_prev k] (run.s k) ∧
    Measurable[run.ℱ_prev k] (run.delta k) ∧
    Measurable[run.ℱ_prev k] (run.barEps k) ∧
    Measurable[run.ℱ_prev k] (run.prevMu k) ∧
    Measurable[run.ℱ_half k] (run.barMu k) ∧
    StronglyMeasurable[run.ℱ_half k] (run.xTrial k) ∧
    StronglyMeasurable[run.ℱ_half k] (run.sTrial k) ∧
    Measurable[run.ℱ_half k] (run.predVal k) ∧
    MeasurableSet[run.ℱ_half k] {ω | run.acc1At k ω} ∧
    MeasurableSet[run.ℱ_prev (k + 1)] {ω | run.IsSuccessfulIter k ω} := by
  classical
  have hhalf := run.h_filt_half k
  have hnext := run.h_filt_next k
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
  have hs_coord := stronglyMeasurable_euclidean_iff.mp hsk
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
  have hvDir_meas : StronglyMeasurable[run.ℱ_prev k] (run.vDir k) := by
    have heq : run.vDir k = fun ω ↦ -(((run.A k ω)ᵀ * (run.A k ω * (run.A k ω)ᵀ)⁻¹).toEuclideanLin
        (run.vartheta k ω)) := by
      ext ω i; rw [TRIPSQPRun.vDir_def, unscaledNormalDir_def]
    rw [heq]
    exact (stronglyMeasurable_toEuclideanLin
      (measurable_matrix_mul hAt_meas hAAt_inv) hϑ_meas).neg
  have hbarGamma_meas : Measurable[run.ℱ_prev k] (run.barGamma k) := by
    have hv_norm : Measurable[run.ℱ_prev k] (fun ω ↦ ‖run.vDir k ω‖) :=
      hvDir_meas.norm.measurable
    have hvs_meas : StronglyMeasurable[run.ℱ_prev k] (fun ω ↦ vsnd (run.vDir k ω)) := by
      rw [stronglyMeasurable_euclidean_iff]
      intro j
      simp only [vsnd_apply]
      exact (stronglyMeasurable_euclidean_iff.mp hvDir_meas) (Sum.inr j)
    have hvs_norm : Measurable[run.ℱ_prev k] (fun ω ↦ ‖vsnd (run.vDir k ω)‖) :=
      hvs_meas.norm.measurable
    have heq : run.barGamma k =
        {ω | ‖vsnd (run.vDir k ω)‖ = 0}.piecewise
          ({ω | ‖run.vDir k ω‖ = 0}.piecewise (fun _ ↦ 1)
            (fun ω ↦ min (run.inp.zeta * run.delta k ω / ‖run.vDir k ω‖) 1))
          (fun ω ↦ min (min (run.inp.zeta * run.inp.epsS / ‖vsnd (run.vDir k ω)‖)
            (run.inp.zeta * run.delta k ω / ‖run.vDir k ω‖)) 1) := by
      ext ω
      rw [TRIPSQPRun.barGamma_def, normalStepScale_def]
      by_cases h1 : vsnd (run.vDir k ω) = 0
      · by_cases h2 : run.vDir k ω = 0 <;> simp [Set.piecewise, norm_eq_zero, h1, h2]
      · simp [Set.piecewise, norm_eq_zero, h1]
    rw [heq]
    exact Measurable.piecewise (measurableSet_eq_fun hvs_norm measurable_const)
      (Measurable.piecewise (measurableSet_eq_fun hv_norm measurable_const) measurable_const
        (((measurable_const.mul hδk).div hv_norm).min measurable_const))
      ((((measurable_const.div hvs_norm).min
        ((measurable_const.mul hδk).div hv_norm)).min measurable_const))
  have hwStep_meas : StronglyMeasurable[run.ℱ_prev k] (run.wStep k) := by
    have heq : run.wStep k = fun ω ↦ run.barGamma k ω • run.vDir k ω := by
      ext ω i
      rw [TRIPSQPRun.wStep_def, rescaledNormalStep_def, ← run.vDir_def, ← run.barGamma_def]
    rw [heq]
    exact hbarGamma_meas.stronglyMeasurable.smul hvDir_meas
  have hdTilde_meas : StronglyMeasurable[run.ℱ_half k] (run.dTilde k) := by
    have heq : run.dTilde k = fun ω ↦ run.wStep k ω + run.tangentialStep k ω := by
      ext ω i; rw [TRIPSQPRun.dTilde_def]
    rw [heq]
    exact (hwStep_meas.mono hhalf).add (run.htang_meas k)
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
  have hacc_set : MeasurableSet[run.ℱ_half k] {ω | run.acc1At k ω} := by
    have heq : {ω | run.acc1At k ω} =
        {ω | run.inp.eta * run.delta k ω ≤ ‖run.barQ k ω‖ / max 1 ‖run.barW k ω‖} := by
      ext ω; simp [TRIPSQPRun.acc1At_def]
    rw [heq]
    exact measurableSet_le (measurable_const.mul (hδk.mono hhalf le_rfl))
      (hbarQ_meas.norm.measurable.div (measurable_const.max hbarW_norm))
  have hquad_meas : Measurable[run.ℱ_half k]
      (fun ω ↦ ⟪estPsi (run.barG k ω) (run.inp.theta k), run.dTilde k ω⟫_ℝ +
        (1 / 2 : ℝ) * ⟪run.dTilde k ω, (run.barW k ω).toEuclideanLin (run.dTilde k ω)⟫_ℝ) := by
    have hWd := stronglyMeasurable_toEuclideanLin hbarW_entry hdTilde_meas
    exact (hestPsi_meas.inner hdTilde_meas).measurable.add
      (measurable_const.mul (hdTilde_meas.inner hWd).measurable)
  have hviol_diff_meas : Measurable[run.ℱ_half k]
      (fun ω ↦ ‖run.vartheta k ω + (run.A k ω).toEuclideanLin (run.dTilde k ω)‖ -
        ‖run.vartheta k ω‖) := by
    have hAd := stronglyMeasurable_toEuclideanLin
      (fun i j ↦ (hA_meas i j).mono hhalf le_rfl) hdTilde_meas
    exact ((hϑ_meas.mono hhalf).add hAd).norm.measurable.sub
      (hϑ_meas.mono hhalf).norm.measurable
  have hthresh_meas : Measurable[run.ℱ_half k] (run.predThreshAt k) := by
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
  have hbarMu_meas : Measurable[run.ℱ_half k] (run.barMu k) := by
    have hw := measurable_whileUpdateMu (ρ := run.inp.rho)
      (hprevk.mono hhalf le_rfl) hquad_meas hviol_diff_meas hthresh_meas
    have heq : run.barMu k = {ω | run.acc1At k ω}.piecewise
        (fun ω ↦ whileUpdateMu run.inp.rho (run.prevMu k ω)
          (fun μ ↦ (⟪estPsi (run.barG k ω) (run.inp.theta k), run.dTilde k ω⟫_ℝ +
            (1 / 2 : ℝ) * ⟪run.dTilde k ω, (run.barW k ω).toEuclideanLin (run.dTilde k ω)⟫_ℝ) +
            μ * (‖run.vartheta k ω + (run.A k ω).toEuclideanLin (run.dTilde k ω)‖ -
              ‖run.vartheta k ω‖))
          (run.predThreshAt k ω))
        (run.prevMu k) := by
      ext ω
      rw [run.barMu_eq]
      have hp : run.predAt k ω = fun μ ↦
          (⟪estPsi (run.barG k ω) (run.inp.theta k), run.dTilde k ω⟫_ℝ +
            (1 / 2 : ℝ) * ⟪run.dTilde k ω, (run.barW k ω).toEuclideanLin (run.dTilde k ω)⟫_ℝ) +
            μ * (‖run.vartheta k ω + (run.A k ω).toEuclideanLin (run.dTilde k ω)‖ -
              ‖run.vartheta k ω‖) := by
        ext μ
        rw [TRIPSQPRun.predAt_def, predReduction_def, ← run.barW_def, ← run.vartheta_def,
          ← run.A_def]
      rw [hp]
      by_cases hacc : run.acc1At k ω <;> simp [Set.piecewise, hacc]
    rw [heq]
    exact Measurable.piecewise hacc_set hw (hprevk.mono hhalf le_rfl)
  have hpredVal_meas : Measurable[run.ℱ_half k] (run.predVal k) := by
    have heq : run.predVal k = {ω | run.acc1At k ω}.piecewise
        (fun ω ↦
          (⟪estPsi (run.barG k ω) (run.inp.theta k), run.dTilde k ω⟫_ℝ +
            (1 / 2 : ℝ) * ⟪run.dTilde k ω, (run.barW k ω).toEuclideanLin (run.dTilde k ω)⟫_ℝ) +
            run.barMu k ω * (‖run.vartheta k ω + (run.A k ω).toEuclideanLin (run.dTilde k ω)‖ -
              ‖run.vartheta k ω‖))
        (fun _ ↦ 0) := by
      ext ω
      rw [TRIPSQPRun.predVal_def, TRIPSQPRun.predAt_def, predReduction_def, ← run.barW_def,
        ← run.vartheta_def, ← run.A_def]
      by_cases ha : run.acc1At k ω <;> simp [Set.piecewise, ha]
    rw [heq]
    exact Measurable.piecewise hacc_set
      (hquad_meas.add (hbarMu_meas.mul hviol_diff_meas)) measurable_const
  have hxTr_meas : StronglyMeasurable[run.ℱ_half k] (run.xTrial k) := by
    have hdx : StronglyMeasurable[run.ℱ_half k] (run.deltaX k) := by
      rw [stronglyMeasurable_euclidean_iff]
      intro i
      have hd_i := (stronglyMeasurable_euclidean_iff.mp hdTilde_meas) (Sum.inl i)
      have heq : (fun ω ↦ run.deltaX k ω i) =
          {ω | run.acc1At k ω}.piecewise (fun ω ↦ run.dTilde k ω (Sum.inl i)) (fun _ ↦ 0) := by
        ext ω; rw [TRIPSQPRun.deltaX_def]
        by_cases ha : run.acc1At k ω <;> simp [Set.piecewise, ha]
      rw [heq]
      exact Measurable.piecewise hacc_set hd_i measurable_const
    have heq : run.xTrial k = fun ω ↦ run.x k ω + run.deltaX k ω := by
      ext ω i; rw [TRIPSQPRun.xTrial_def]
    rw [heq]
    exact (hxk.mono hhalf).add hdx
  have hsTr_meas : StronglyMeasurable[run.ℱ_half k] (run.sTrial k) := by
    have hds : StronglyMeasurable[run.ℱ_half k] (run.deltaS k) := by
      rw [stronglyMeasurable_euclidean_iff]
      intro j
      have hd_j := (stronglyMeasurable_euclidean_iff.mp hdTilde_meas) (Sum.inr j)
      have heq : (fun ω ↦ run.deltaS k ω j) =
          {ω | run.acc1At k ω}.piecewise
            (fun ω ↦ run.s k ω j * run.dTilde k ω (Sum.inr j)) (fun _ ↦ 0) := by
        ext ω; rw [TRIPSQPRun.deltaS_def]
        by_cases ha : run.acc1At k ω <;> simp [Set.piecewise, ha]
      rw [heq]
      exact Measurable.piecewise hacc_set (((hs_coord j).mono hhalf le_rfl).mul hd_j)
        measurable_const
    have heq : run.sTrial k = fun ω ↦ run.s k ω + run.deltaS k ω := by
      ext ω j; rw [TRIPSQPRun.sTrial_def]
    rw [heq]
    exact (hsk.mono hhalf).add hds
  have hϑTr_meas : StronglyMeasurable[run.ℱ_half k]
      (fun ω ↦ constraintResidual run.c run.h (run.xTrial k ω) (run.sTrial k ω)) := by
    rw [stronglyMeasurable_euclidean_iff]
    intro idx
    cases idx with
    | inl i =>
        have hcont : Continuous (fun x ↦ run.c x i) :=
          (EuclideanSpace.proj i).continuous.comp reg.hc_c1.continuous
        simpa [constraintResidual_def] using (hcont.comp_stronglyMeasurable hxTr_meas).measurable
    | inr j =>
        have hcont : Continuous (fun x ↦ run.h x j) :=
          (EuclideanSpace.proj j).continuous.comp reg.hh_c1.continuous
        have heq :
            (fun ω ↦ constraintResidual run.c run.h (run.xTrial k ω) (run.sTrial k ω) (Sum.inr j)) =
              fun ω ↦ run.h (run.xTrial k ω) j + run.sTrial k ω j := by
          ext ω; simp [constraintResidual_def]
        rw [heq]
        exact (hcont.comp_stronglyMeasurable hxTr_meas).measurable.add
          ((stronglyMeasurable_euclidean_iff.mp hsTr_meas) j)
  have haredVal_meas : Measurable[run.ℱ_prev (k + 1)] (run.aredVal k) := by
    have heq : run.aredVal k = fun ω ↦
        run.barFs k ω - run.barF k ω -
          run.inp.theta k *
            (∑ i : Fin n, (Real.log (run.sTrial k ω i) - Real.log (run.s k ω i))) +
          run.barMu k ω *
            (‖constraintResidual run.c run.h (run.xTrial k ω) (run.sTrial k ω)‖ -
              ‖run.vartheta k ω‖) := by
      ext ω
      rw [TRIPSQPRun.aredVal_def, aredReduction_eq, ← run.vartheta_def]
    rw [heq]
    have hlog : Measurable[run.ℱ_half k]
        (fun ω ↦ ∑ i : Fin n, (Real.log (run.sTrial k ω i) - Real.log (run.s k ω i))) :=
      Finset.measurable_sum _ fun i _ ↦
        (((stronglyMeasurable_euclidean_iff.mp hsTr_meas) i).log).sub
          (((hs_coord i).mono hhalf le_rfl).log)
    exact (((run.hbarFs_meas k).sub (run.hbarF_meas k)).sub
      (measurable_const.mul (hlog.mono hnext le_rfl))).add
        ((hbarMu_meas.mono hnext le_rfl).mul
          ((hϑTr_meas.norm.measurable.sub (hϑ_meas.mono hhalf).norm.measurable).mono hnext le_rfl))
  have hsucc_set : MeasurableSet[run.ℱ_prev (k + 1)] {ω | run.IsSuccessfulIter k ω} := by
    have heq : {ω | run.IsSuccessfulIter k ω} =
        {ω | run.acc1At k ω} ∩ {ω | run.inp.eta ≤ run.aredVal k ω / run.predVal k ω} := by
      ext ω; simp [TRIPSQPRun.isSuccessfulIter_def]
    rw [heq]
    exact (hnext _ hacc_set).inter
      (measurableSet_le measurable_const (haredVal_meas.div (hpredVal_meas.mono hnext le_rfl)))
  exact ⟨hxk, hsk, hδk, hεk, hprevk, hbarMu_meas, hxTr_meas, hsTr_meas, hpredVal_meas,
    hacc_set, hsucc_set⟩

/-- Joint adaptedness of iterates, radii, merit parameters, trial points, and reductions along the
interleaved filtrations `ℱ_{k-1}` and `ℱ_{k-1/2}`. -/
theorem adapted_state (reg : BarrierRegularity run) :
    ∀ k : ℕ,
      StronglyMeasurable[run.ℱ_prev k] (run.x k) ∧
      StronglyMeasurable[run.ℱ_prev k] (run.s k) ∧
      Measurable[run.ℱ_prev k] (run.delta k) ∧
      Measurable[run.ℱ_prev k] (run.barEps k) ∧
      Measurable[run.ℱ_prev k] (run.prevMu k) ∧
      Measurable[run.ℱ_half k] (run.barMu k) ∧
      StronglyMeasurable[run.ℱ_half k] (run.xTrial k) ∧
      StronglyMeasurable[run.ℱ_half k] (run.sTrial k) ∧
      Measurable[run.ℱ_half k] (run.predVal k) ∧
      MeasurableSet[run.ℱ_half k] {ω | run.acc1At k ω} ∧
      MeasurableSet[run.ℱ_prev (k + 1)] {ω | run.IsSuccessfulIter k ω} := by
  classical
  intro k
  induction k with
  | zero =>
      have hprev0 : Measurable[run.ℱ_prev 0] (run.prevMu 0) := by
        have heq : run.prevMu 0 = fun _ ↦ run.inp.mu0 := by ext ω; simp
        rw [heq]; exact measurable_const
      exact reg.adapted_step_aux 0 run.hx0_meas run.hs0_meas run.hdelta0_meas
        run.hbarEps0_meas hprev0
  | succ k ih =>
      obtain ⟨hxk, hsk, hδk, hεk, _, hbarMuk, hxTr, hsTr, hpredk, _, hsucc_set⟩ := ih
      have hle_prev : run.ℱ_prev k ≤ run.ℱ_prev (k + 1) :=
        (run.h_filt_half k).trans (run.h_filt_next k)
      have hle_half : run.ℱ_half k ≤ run.ℱ_prev (k + 1) := run.h_filt_next k
      have hxk1 : StronglyMeasurable[run.ℱ_prev (k + 1)] (run.x (k + 1)) := by
        rw [stronglyMeasurable_euclidean_iff]
        intro i
        have h1 := (stronglyMeasurable_euclidean_iff.mp (hxTr.mono hle_half)) i
        have h2 := (stronglyMeasurable_euclidean_iff.mp (hxk.mono hle_prev)) i
        have heq : (fun ω ↦ run.x (k + 1) ω i) =
            {ω | run.IsSuccessfulIter k ω}.piecewise
              (fun ω ↦ run.xTrial k ω i) (fun ω ↦ run.x k ω i) := by
          ext ω
          by_cases hs : run.IsSuccessfulIter k ω
          · simp [Set.piecewise, hs, (run.step_of_successful hs).1]
          · simp [Set.piecewise, hs, (run.step_of_unsuccessful hs).1]
        rw [heq]
        exact Measurable.piecewise hsucc_set h1 h2
      have hsk1 : StronglyMeasurable[run.ℱ_prev (k + 1)] (run.s (k + 1)) := by
        rw [stronglyMeasurable_euclidean_iff]
        intro i
        have h1 := (stronglyMeasurable_euclidean_iff.mp (hsTr.mono hle_half)) i
        have h2 := (stronglyMeasurable_euclidean_iff.mp (hsk.mono hle_prev)) i
        have heq : (fun ω ↦ run.s (k + 1) ω i) =
            {ω | run.IsSuccessfulIter k ω}.piecewise
              (fun ω ↦ run.sTrial k ω i) (fun ω ↦ run.s k ω i) := by
          ext ω
          by_cases hs : run.IsSuccessfulIter k ω
          · simp [Set.piecewise, hs, (run.step_of_successful hs).2.1]
          · simp [Set.piecewise, hs, (run.step_of_unsuccessful hs).2.1]
        rw [heq]
        exact Measurable.piecewise hsucc_set h1 h2
      have hδk1 : Measurable[run.ℱ_prev (k + 1)] (run.delta (k + 1)) := by
        have heq : run.delta (k + 1) = {ω | run.IsSuccessfulIter k ω}.piecewise
            (fun ω ↦ min (run.inp.gamma * run.delta k ω) run.inp.deltaMax)
            (fun ω ↦ run.delta k ω / run.inp.gamma) := by
          ext ω
          by_cases hs : run.IsSuccessfulIter k ω
          · simp [Set.piecewise, hs, (run.step_of_successful hs).2.2.1]
          · simp [Set.piecewise, hs, (run.step_of_unsuccessful hs).2.2.1]
        rw [heq]
        exact Measurable.piecewise hsucc_set
          ((measurable_const.mul (hδk.mono hle_prev le_rfl)).min measurable_const)
          ((hδk.mono hle_prev le_rfl).div_const _)
      have hεk1 : Measurable[run.ℱ_prev (k + 1)] (run.barEps (k + 1)) := by
        have hrel_set : MeasurableSet[run.ℱ_prev (k + 1)] {ω | run.IsReliableIter k ω} := by
          have heq : {ω | run.IsReliableIter k ω} =
              {ω | run.IsSuccessfulIter k ω} ∩ {ω | run.barEps k ω ≤ -run.predVal k ω} := by
            ext ω; simp [TRIPSQPRun.isReliableIter_def]
          rw [heq]
          exact hsucc_set.inter
            (measurableSet_le (hεk.mono hle_prev le_rfl) (hpredk.neg.mono hle_half le_rfl))
        have heq : run.barEps (k + 1) = {ω | run.IsReliableIter k ω}.piecewise
            (fun ω ↦ run.inp.gamma * run.barEps k ω)
            (fun ω ↦ run.barEps k ω / run.inp.gamma) := by
          ext ω
          by_cases hrel : run.IsReliableIter k ω
          · have hrel' := hrel
            rw [TRIPSQPRun.isReliableIter_def] at hrel'
            simp [Set.piecewise, hrel, (run.step_of_successful hrel'.1).2.2.2, hrel'.2]
          · simp only [Set.piecewise, Set.mem_ofPred_eq, hrel, ↓reduceIte]
            by_cases hs : run.IsSuccessfulIter k ω
            · have hnot : ¬ run.barEps k ω ≤ -run.predVal k ω := by
                intro hle; apply hrel; rw [TRIPSQPRun.isReliableIter_def]; exact ⟨hs, hle⟩
              simp [(run.step_of_successful hs).2.2.2, hnot]
            · exact (run.step_of_unsuccessful hs).2.2.2
        rw [heq]
        exact Measurable.piecewise hrel_set
          (measurable_const.mul (hεk.mono hle_prev le_rfl))
          ((hεk.mono hle_prev le_rfl).div_const _)
      have hprevk1 : Measurable[run.ℱ_prev (k + 1)] (run.prevMu (k + 1)) := by
        have heq : run.prevMu (k + 1) = run.barMu k := by ext ω; simp
        rw [heq]; exact hbarMuk.mono hle_half le_rfl
      exact reg.adapted_step_aux (k + 1) hxk1 hsk1 hδk1 hεk1 hprevk1

theorem stronglyMeasurable_x (reg : BarrierRegularity run) (k : ℕ) :
    StronglyMeasurable[run.ℱ_prev k] (run.x k) :=
  (reg.adapted_state k).1

theorem stronglyMeasurable_s (reg : BarrierRegularity run) (k : ℕ) :
    StronglyMeasurable[run.ℱ_prev k] (run.s k) :=
  (reg.adapted_state k).2.1

theorem measurable_delta (reg : BarrierRegularity run) (k : ℕ) :
    Measurable[run.ℱ_prev k] (run.delta k) :=
  (reg.adapted_state k).2.2.1

theorem measurable_barEps (reg : BarrierRegularity run) (k : ℕ) :
    Measurable[run.ℱ_prev k] (run.barEps k) :=
  (reg.adapted_state k).2.2.2.1

theorem measurable_prevMu (reg : BarrierRegularity run) (k : ℕ) :
    Measurable[run.ℱ_prev k] (run.prevMu k) :=
  (reg.adapted_state k).2.2.2.2.1

theorem measurable_barMu (reg : BarrierRegularity run) (k : ℕ) :
    Measurable[run.ℱ_half k] (run.barMu k) :=
  (reg.adapted_state k).2.2.2.2.2.1

theorem stronglyMeasurable_xTrial (reg : BarrierRegularity run) (k : ℕ) :
    StronglyMeasurable[run.ℱ_half k] (run.xTrial k) :=
  (reg.adapted_state k).2.2.2.2.2.2.1

theorem stronglyMeasurable_sTrial (reg : BarrierRegularity run) (k : ℕ) :
    StronglyMeasurable[run.ℱ_half k] (run.sTrial k) :=
  (reg.adapted_state k).2.2.2.2.2.2.2.1

/-- Primal trial step `Δx_k` is `ℱ_{k-1/2}`-measurable. -/
theorem stronglyMeasurable_deltaX (reg : BarrierRegularity run) (k : ℕ) :
    StronglyMeasurable[run.ℱ_half k] (run.deltaX k) := by
  have heq : run.deltaX k = fun ω ↦ run.xTrial k ω - run.x k ω := by
    ext ω; rw [TRIPSQPRun.xTrial_def, add_sub_cancel_left]
  rw [heq]
  exact (reg.stronglyMeasurable_xTrial k).sub
    ((reg.stronglyMeasurable_x k).mono (run.h_filt_half k))

/-- Slack trial step `Δs_k` is `ℱ_{k-1/2}`-measurable. -/
theorem stronglyMeasurable_deltaS (reg : BarrierRegularity run) (k : ℕ) :
    StronglyMeasurable[run.ℱ_half k] (run.deltaS k) := by
  have heq : run.deltaS k = fun ω ↦ run.sTrial k ω - run.s k ω := by
    ext ω; rw [TRIPSQPRun.sTrial_def, add_sub_cancel_left]
  rw [heq]
  exact (reg.stronglyMeasurable_sTrial k).sub
    ((reg.stronglyMeasurable_s k).mono (run.h_filt_half k))

theorem measurable_predVal (reg : BarrierRegularity run) (k : ℕ) :
    Measurable[run.ℱ_half k] (run.predVal k) :=
  (reg.adapted_state k).2.2.2.2.2.2.2.2.1

theorem measurableSet_acc1At (reg : BarrierRegularity run) (k : ℕ) :
    MeasurableSet[run.ℱ_half k] {ω | run.acc1At k ω} :=
  (reg.adapted_state k).2.2.2.2.2.2.2.2.2.1

theorem measurableSet_isSuccessfulIter (reg : BarrierRegularity run) (k : ℕ) :
    MeasurableSet[run.ℱ_prev (k + 1)] {ω | run.IsSuccessfulIter k ω} :=
  (reg.adapted_state k).2.2.2.2.2.2.2.2.2.2

/-- First-order oracle accuracy event `𝒜_k` is `ℱ_{k-1/2}`-measurable. -/
theorem measurableSet_eventA (reg : BarrierRegularity run) (k : ℕ) :
    MeasurableSet[run.ℱ_half k] (run.eventA k) := by
  have hgrad : StronglyMeasurable[run.ℱ_prev k] (fun ω ↦ gradient run.f (run.x k ω)) := by
    have hcont : Continuous (gradient run.f) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (reg.hf_c1.continuous_fderiv one_ne_zero)
    exact hcont.comp_stronglyMeasurable (reg.stronglyMeasurable_x k)
  have heq : run.eventA k =
      {ω | ‖run.barG k ω - gradient run.f (run.x k ω)‖ ≤ run.inp.kappaG * run.delta k ω} :=
    run.eventA_def k
  rw [heq]
  exact measurableSet_le
    ((run.hbarG_meas k).sub (hgrad.mono (run.h_filt_half k))).norm.measurable
    (measurable_const.mul ((reg.measurable_delta k).mono (run.h_filt_half k) le_rfl))

/-- Zeroth-order error `e_k` is `ℱ_k`-measurable. -/
theorem measurable_errF (reg : BarrierRegularity run) (k : ℕ) :
    Measurable[run.ℱ_prev (k + 1)] (run.errF k) := by
  have hle : run.ℱ_prev k ≤ run.ℱ_prev (k + 1) :=
    (run.h_filt_half k).trans (run.h_filt_next k)
  have hf : Measurable[run.ℱ_prev k] (fun ω ↦ run.f (run.x k ω)) :=
    (reg.hf_c1.continuous.comp_stronglyMeasurable (reg.stronglyMeasurable_x k)).measurable
  have heq : run.errF k = fun ω ↦ |run.barF k ω - run.f (run.x k ω)| := by
    ext ω; exact run.errF_def k ω
  rw [heq]
  exact continuous_abs.measurable.comp ((run.hbarF_meas k).sub (hf.mono hle le_rfl))

/-- Zeroth-order trial error `e_{s_k}` is `ℱ_k`-measurable. -/
theorem measurable_errFs (reg : BarrierRegularity run) (k : ℕ) :
    Measurable[run.ℱ_prev (k + 1)] (run.errFs k) := by
  have hf : Measurable[run.ℱ_half k] (fun ω ↦ run.f (run.xTrial k ω)) :=
    (reg.hf_c1.continuous.comp_stronglyMeasurable (reg.stronglyMeasurable_xTrial k)).measurable
  have heq : run.errFs k = fun ω ↦ |run.barFs k ω - run.f (run.xTrial k ω)| := by
    ext ω; exact run.errFs_def k ω
  rw [heq]
  exact continuous_abs.measurable.comp
    ((run.hbarFs_meas k).sub (hf.mono (run.h_filt_next k) le_rfl))

/-- Zeroth-order oracle accuracy event `ℬ_k` is `ℱ_k`-measurable. -/
theorem measurableSet_eventB (reg : BarrierRegularity run) (k : ℕ) :
    MeasurableSet[run.ℱ_prev (k + 1)] (run.eventB k) := by
  have hle : run.ℱ_prev k ≤ run.ℱ_prev (k + 1) :=
    (run.h_filt_half k).trans (run.h_filt_next k)
  have heq : run.eventB k =
      {ω | max (run.errF k ω) (run.errFs k ω) ≤ run.inp.kappaF * (run.delta k ω) ^ 2} :=
    run.eventB_def k
  rw [heq]
  exact measurableSet_le
    ((reg.measurable_errF k).max (reg.measurable_errFs k))
    (measurable_const.mul (((reg.measurable_delta k).mono hle le_rfl).pow_const 2))

end BarrierRegularity

end Papers.arxiv_2603_10230
