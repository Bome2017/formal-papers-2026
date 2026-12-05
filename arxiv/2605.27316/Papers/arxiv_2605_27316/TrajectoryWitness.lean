module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kukyoung Jang, Taehyun Cho, Junrui Zhang,
   Ping Xu, Kyungjae Lee, "Probabilistic Smoothing with Ratio-Monotone Transforms for Global
   Optimization", arXiv:2605.27316 (v1), https://arxiv.org/abs/2605.27316. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27316.ProMoTLoo
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Markov Optimization Trajectory Construction and Mean-Squared Tracking Bound

This module constructs genuine Markov optimization trajectories via the Ionescu-Tulcea kernel
trajectory measure (`ProbabilityTheory.Kernel.trajMeasure`), establishes a mean-squared deviation
bound against deterministic gradient ascent as batch size grows (`traj_mse_bound`), and derives a
trajectory-averaged lower bound on `R2Alignment` from a mean-squared tracking bound
(`integral_r2Alignment_ge_of_mse`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.27316».trajSeqFromBatches`, `Papers.«arxiv-2605.27316».promotTrajMeasure`,
  `Papers.«arxiv-2605.27316».isProbabilityMeasure_promotTrajMeasure`,
  `Papers.«arxiv-2605.27316».promotTrajMeasure_cond`: canonical stochastic optimization trajectory
  construction satisfying the conditional `batchKernel` Markov law at every time step.
- `Papers.«arxiv-2605.27316».detTraj`, `Papers.«arxiv-2605.27316».trajMseFactor`,
  `Papers.«arxiv-2605.27316».traj_mse_bound`: `L²` tracking bound between stochastic trajectory
  iterates and deterministic gradient ascent.
- `Papers.«arxiv-2605.27316».integral_r2Alignment_ge_of_mse`: lower bound `c₀ / 2 ≤ E[R²(μ)]`
  whenever `R² ≥ c₀` on a ball of radius `R₀` and `E[‖μ - μDet‖²] ≤ 1 / 2`.

## Source correspondence

- `arXiv:2605.27316v1`, Section 3 (`\label{eq:update-rule}`) and Section 4
  (`\label{thm:loo-simplified}`, `\label{cor:final-LOO-complexity}`).
-/

public section

namespace Papers.arxiv_2605_27316

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators RealInnerProductSpace Topology

/-! ### Section 1: Stochastic Markov Trajectory via `trajMeasure` -/

section StochasticTrajectory

/-- Deterministic recursion reconstructing the parameter trajectory `μ_t` from initial point
`μInit` and batch realizations `ω (t + 1)` at each step `t`. -/
noncomputable def trajSeqFromBatches {d B : ℕ} (μInit : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (est : EuclideanSpace ℝ (Fin d) → (Fin B → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (ω : ℕ → (Fin B → EuclideanSpace ℝ (Fin d))) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => μInit
  | t + 1 =>
      let prev := trajSeqFromBatches μInit η est ω t
      prev + η t • est prev (ω (t + 1))

@[simp]
lemma trajSeqFromBatches_zero {d B : ℕ} (μInit : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (est : EuclideanSpace ℝ (Fin d) → (Fin B → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (ω : ℕ → (Fin B → EuclideanSpace ℝ (Fin d))) :
    trajSeqFromBatches μInit η est ω 0 = μInit := by
  rw [trajSeqFromBatches]

lemma trajSeqFromBatches_succ {d B : ℕ} (μInit : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (est : EuclideanSpace ℝ (Fin d) → (Fin B → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (ω : ℕ → (Fin B → EuclideanSpace ℝ (Fin d))) (t : ℕ) :
    trajSeqFromBatches μInit η est ω (t + 1) =
      trajSeqFromBatches μInit η est ω t +
        η t • est (trajSeqFromBatches μInit η est ω t) (ω (t + 1)) := by
  rw [trajSeqFromBatches]

private noncomputable def trajPrefixMu {d B : ℕ} (μInit : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (est : EuclideanSpace ℝ (Fin d) → (Fin B → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)) :
    (t : ℕ) → (Π _i : Finset.Iic t, (Fin B → EuclideanSpace ℝ (Fin d))) →
      EuclideanSpace ℝ (Fin d)
  | 0, _ => μInit
  | t + 1, hist =>
      let prev := trajPrefixMu μInit η est t
        (Preorder.frestrictLe₂ (π := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) (Nat.le_succ t) hist)
      prev + η t • est prev (hist ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩)

private lemma trajPrefixMu_frestrictLe {d B : ℕ} (μInit : EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (est : EuclideanSpace ℝ (Fin d) → (Fin B → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : ℕ → (Fin B → EuclideanSpace ℝ (Fin d))) :
    trajPrefixMu μInit η est t
        (Preorder.frestrictLe (π := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) t ω) =
      trajSeqFromBatches μInit η est ω t := by
  induction t with
  | zero => simp [trajPrefixMu]
  | succ t ih =>
    have hstep : trajPrefixMu μInit η est (t + 1)
          (Preorder.frestrictLe (π := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) (t + 1) ω) =
        trajPrefixMu μInit η est t
          (Preorder.frestrictLe₂ (π := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) (Nat.le_succ t)
            (Preorder.frestrictLe (π := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) (t + 1) ω)) +
          η t • est (trajPrefixMu μInit η est t
            (Preorder.frestrictLe₂ (π := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d))
              (Nat.le_succ t) (Preorder.frestrictLe
                (π := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) (t + 1) ω)))
            (ω (t + 1)) := by
      simp only [trajPrefixMu, Preorder.frestrictLe_apply]
    have hrest : Preorder.frestrictLe₂ (π := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d))
        (Nat.le_succ t) (Preorder.frestrictLe
          (π := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) (t + 1) ω) =
        Preorder.frestrictLe (π := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) t ω := rfl
    rw [hstep, hrest, ih, trajSeqFromBatches_succ]

private lemma measurable_trajPrefixMu {d B : ℕ} (μInit : EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (est : EuclideanSpace ℝ (Fin d) → (Fin B → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (hest_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
      (Fin B → EuclideanSpace ℝ (Fin d)) ↦ est q.1 q.2)) (t : ℕ) :
    Measurable (trajPrefixMu μInit η est t) := by
  induction t with
  | zero =>
    rw [show trajPrefixMu μInit η est 0 = fun _ ↦ μInit from funext fun _ ↦ rfl]
    exact measurable_const
  | succ t ih =>
    have hrew : trajPrefixMu μInit η est (t + 1) =
        fun hist : Π _i : Finset.Iic (t + 1), (Fin B → EuclideanSpace ℝ (Fin d)) ↦
          trajPrefixMu μInit η est t
            (Preorder.frestrictLe₂ (π := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d))
              (Nat.le_succ t) hist) +
            η t • est (trajPrefixMu μInit η est t
              (Preorder.frestrictLe₂ (π := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d))
                (Nat.le_succ t) hist))
              (hist ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩) :=
      funext fun _ ↦ rfl
    rw [hrew]
    have hprev : Measurable (fun hist : Π _i : Finset.Iic (t + 1),
        (Fin B → EuclideanSpace ℝ (Fin d)) ↦
        trajPrefixMu μInit η est t
          (Preorder.frestrictLe₂ (π := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d))
            (Nat.le_succ t) hist)) :=
      ih.comp (Preorder.measurable_frestrictLe₂ (Nat.le_succ t))
    have hlast : Measurable (fun hist : Π _i : Finset.Iic (t + 1),
        (Fin B → EuclideanSpace ℝ (Fin d)) ↦ hist ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩) :=
      measurable_pi_apply (⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (t + 1))
    exact hprev.add ((hest_meas.comp (hprev.prodMk hlast)).const_smul (η t))

lemma measurable_trajSeqFromBatches {d B : ℕ} (μInit : EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (est : EuclideanSpace ℝ (Fin d) → (Fin B → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (hest_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
      (Fin B → EuclideanSpace ℝ (Fin d)) ↦ est q.1 q.2)) (t : ℕ) :
    Measurable (fun ω ↦ trajSeqFromBatches μInit η est ω t) := by
  have heq : (fun ω ↦ trajSeqFromBatches μInit η est ω t) =
      (trajPrefixMu μInit η est t) ∘ (Preorder.frestrictLe t) :=
    funext fun ω ↦ (trajPrefixMu_frestrictLe μInit η est t ω).symm
  rw [heq]
  exact (measurable_trajPrefixMu μInit η est hest_meas t).comp (Preorder.measurable_frestrictLe t)

private noncomputable def trajStepKernel {d B : ℕ} (p : ℝ → ℝ) (σ : Fin d → ℝ)
    (μInit : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (est : EuclideanSpace ℝ (Fin d) → (Fin B → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (hest_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
      (Fin B → EuclideanSpace ℝ (Fin d)) ↦ est q.1 q.2))
    (t : ℕ) :
    ProbabilityTheory.Kernel (Π _i : Finset.Iic t, (Fin B → EuclideanSpace ℝ (Fin d)))
      (Fin B → EuclideanSpace ℝ (Fin d)) :=
  (batchKernel d B p σ).comap (trajPrefixMu μInit η est t)
    (measurable_trajPrefixMu μInit η est hest_meas t)

private lemma isMarkovKernel_trajStepKernel {d B : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i)
    (μInit : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (est : EuclideanSpace ℝ (Fin d) → (Fin B → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (hest_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
      (Fin B → EuclideanSpace ℝ (Fin d)) ↦ est q.1 q.2)) (t : ℕ) :
    IsMarkovKernel (trajStepKernel p σ μInit η est hest_meas t) := by
  have := isMarkovKernel_batchKernel (B := B) hreg hσ
  dsimp only [trajStepKernel]
  infer_instance

/-- Canonical Ionescu-Tulcea trajectory probability measure for stochastic updates
`μ_{t+1} = μ_t + η_t • est(μ_t, X_t)` where `X_t ~ batchKernel d B p σ μ_t`. -/
noncomputable def promotTrajMeasure {d B : ℕ} (p : ℝ → ℝ) {I K : ℝ} (σ : Fin d → ℝ)
    (μInit : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (est : EuclideanSpace ℝ (Fin d) → (Fin B → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (hest_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
      (Fin B → EuclideanSpace ℝ (Fin d)) ↦ est q.1 q.2))
    (hreg : IsFisherRegularKernel p I K) (hσ : ∀ i : Fin d, 0 < σ i) :
    Measure (ℕ → (Fin B → EuclideanSpace ℝ (Fin d))) :=
  let _inst : ∀ t, IsMarkovKernel (trajStepKernel p σ μInit η est hest_meas t) :=
    fun t ↦ isMarkovKernel_trajStepKernel hreg hσ μInit η est hest_meas t
  ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ Fin B → EuclideanSpace ℝ (Fin d))
    (Measure.dirac (fun _ : Fin B ↦ (0 : EuclideanSpace ℝ (Fin d))))
    (trajStepKernel p σ μInit η est hest_meas)

lemma isProbabilityMeasure_promotTrajMeasure {d B : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i)
    (μInit : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (est : EuclideanSpace ℝ (Fin d) → (Fin B → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (hest_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
      (Fin B → EuclideanSpace ℝ (Fin d)) ↦ est q.1 q.2)) :
    IsProbabilityMeasure (promotTrajMeasure p σ μInit η est hest_meas hreg hσ) := by
  let _inst : ∀ t, IsMarkovKernel (trajStepKernel p σ μInit η est hest_meas t) :=
    fun t ↦ isMarkovKernel_trajStepKernel hreg hσ μInit η est hest_meas t
  dsimp only [promotTrajMeasure]
  infer_instance

/-- Under `promotTrajMeasure`, `(μ_t, X_t)` has exact conditional law `batchKernel d B p σ`
given `μ_t`. -/
theorem promotTrajMeasure_cond {d B : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i)
    (μInit : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (est : EuclideanSpace ℝ (Fin d) → (Fin B → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (hest_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
      (Fin B → EuclideanSpace ℝ (Fin d)) ↦ est q.1 q.2))
    (t : ℕ) :
    let P := promotTrajMeasure p σ μInit η est hest_meas hreg hσ
    P.map (fun ω ↦ (trajSeqFromBatches μInit η est ω t, ω (t + 1))) =
      (P.map (fun ω ↦ trajSeqFromBatches μInit η est ω t)) ⊗ₘ batchKernel d B p σ := by
  intro P
  let _instK : ∀ n, IsMarkovKernel (trajStepKernel p σ μInit η est hest_meas n) :=
    fun n ↦ isMarkovKernel_trajStepKernel hreg hσ μInit η est hest_meas n
  have := isMarkovKernel_batchKernel (B := B) hreg hσ
  have : IsProbabilityMeasure P := isProbabilityMeasure_promotTrajMeasure hreg hσ μInit η est
    hest_meas
  let φ := trajPrefixMu μInit η est t
  have hφ : Measurable φ := measurable_trajPrefixMu μInit η est hest_meas t
  have hμ_eq : (fun ω ↦ trajSeqFromBatches μInit η est ω t) =
      φ ∘ Preorder.frestrictLe (π := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) t :=
    funext fun ω ↦ (trajPrefixMu_frestrictLe μInit η est t ω).symm
  have hpair_eq : (fun ω ↦ (trajSeqFromBatches μInit η est ω t, ω (t + 1))) =
      Prod.map φ id ∘ (fun ω ↦
        (Preorder.frestrictLe (π := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) t ω, ω (t + 1))) :=
    funext fun ω ↦ Prod.ext (congrFun hμ_eq ω) rfl
  have hP_traj : P = ProbabilityTheory.Kernel.trajMeasure
      (X := fun _ : ℕ ↦ Fin B → EuclideanSpace ℝ (Fin d))
      (Measure.dirac (fun _ : Fin B ↦ (0 : EuclideanSpace ℝ (Fin d))))
      (trajStepKernel p σ μInit η est hest_meas) := rfl
  have hmap_traj := ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ ↦ Fin B → EuclideanSpace ℝ (Fin d))
    (μ₀ := Measure.dirac (fun _ : Fin B ↦ (0 : EuclideanSpace ℝ (Fin d))))
    (κ := trajStepKernel p σ μInit η est hest_meas) (a := t)
  rw [← hP_traj] at hmap_traj
  have hLHS : P.map (fun ω ↦ (trajSeqFromBatches μInit η est ω t, ω (t + 1))) =
      ((P.map (Preorder.frestrictLe t)) ⊗ₘ trajStepKernel p σ μInit η est hest_meas t).map
        (Prod.map φ id) := by
    rw [hpair_eq, ← Measure.map_map (hφ.prodMap measurable_id)
        ((Preorder.measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))),
      ← hmap_traj]
  have hmap_μ : P.map (fun ω ↦ trajSeqFromBatches μInit η est ω t) =
      (P.map (Preorder.frestrictLe t)).map φ := by
    rw [hμ_eq, ← Measure.map_map hφ (Preorder.measurable_frestrictLe t)]
  rw [hLHS, hmap_μ]
  ext s hs
  have hpre : MeasurableSet (Prod.map φ id ⁻¹' s) := hs.preimage (hφ.prodMap measurable_id)
  rw [Measure.map_apply (hφ.prodMap measurable_id) hs, Measure.compProd_apply hpre,
    Measure.compProd_apply hs,
    lintegral_map (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hs) hφ]
  refine lintegral_congr_ae (ae_of_all _ fun hist ↦ ?_)
  dsimp only [trajStepKernel, ProbabilityTheory.Kernel.comap_apply]
  congr 1

end StochasticTrajectory

/-! ### Section 2: Mean-Squared Tracking Bound and `R²` Trajectory Lower Bound -/

section TrajectoryMSEBound

/-- Deterministic gradient-ascent trajectory starting at `μInit` with step sizes `η`. -/
noncomputable def detTraj {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μInit : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => μInit
  | t + 1 => detTraj S f p g θ σ μInit η t +
      η t • smoothedGrad d S f p g θ σ (detTraj S f p g θ σ μInit η t)

@[simp]
lemma detTraj_zero {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μInit : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) :
    detTraj S f p g θ σ μInit η 0 = μInit := by
  rw [detTraj]

lemma detTraj_succ {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μInit : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (t : ℕ) :
    detTraj S f p g θ σ μInit η (t + 1) =
      detTraj S f p g θ σ μInit η t +
        η t • smoothedGrad d S f p g θ σ (detTraj S f p g θ σ μInit η t) := by
  rw [detTraj]

/-- Deterministic MSE growth factor `A_t` satisfying `E[‖μ_t - μ_t^{det}‖²] ≤ A_t * V_est`. -/
noncomputable def trajMseFactor (η : ℕ → ℝ) (L : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 + |η t| * L) ^ 2 * trajMseFactor η L t + η t ^ 2

lemma trajMseFactor_nonneg (η : ℕ → ℝ) (L : ℝ) (t : ℕ) : 0 ≤ trajMseFactor η L t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    dsimp only [trajMseFactor]
    exact add_nonneg (mul_nonneg (sq_nonneg _) ih) (sq_nonneg _)

lemma trajMseFactor_mono (η : ℕ → ℝ) {L : ℝ} (hL : 0 ≤ L) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    trajMseFactor η L t₁ ≤ trajMseFactor η L t₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i k _
    dsimp only [trajMseFactor]
    have h1 : 1 ≤ (1 + |η k| * L) ^ 2 := by
      nlinarith [mul_nonneg (abs_nonneg (η k)) hL]
    calc trajMseFactor η L t₁ ≤ trajMseFactor η L k := ih
      _ ≤ (1 + |η k| * L) ^ 2 * trajMseFactor η L k :=
          le_mul_of_one_le_left (trajMseFactor_nonneg η L k) h1
      _ ≤ (1 + |η k| * L) ^ 2 * trajMseFactor η L k + η k ^ 2 :=
          le_add_of_nonneg_right (sq_nonneg _)

/-- Mean-squared deviation bound `E[‖μ_t - μ_t^{det}‖²] ≤ trajMseFactor η L t * V_est` for any
unbiased measurable batch score estimator with uniform centered `L²` variance `≤ V_est`. -/
theorem traj_mse_bound {d B : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    {σ : Fin d → ℝ} (hreg : IsFisherRegularKernel p I K) (hσ : ∀ i : Fin d, 0 < σ i)
    {L V_est : ℝ}
    (hLip : TauCeti.HasLipschitzGrad L (smoothedObj d S f p g θ σ)
      (smoothedGrad d S f p g θ σ))
    (est : EuclideanSpace ℝ (Fin d) → (Fin B → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (hest_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
      (Fin B → EuclideanSpace ℝ (Fin d)) ↦ est q.1 q.2))
    (hest_unbiased : ∀ μ,
      ∫ X, est μ X ∂(batchMeasure d B p μ σ) = smoothedGrad d S f p g θ σ μ)
    (hest_var : ∀ μ,
      Integrable (fun X ↦ ‖est μ X - smoothedGrad d S f p g θ σ μ‖ ^ 2)
        (batchMeasure d B p μ σ) ∧
      ∫ X, ‖est μ X - smoothedGrad d S f p g θ σ μ‖ ^ 2 ∂(batchMeasure d B p μ σ) ≤ V_est)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (XSeq : ℕ → Ω → (Fin B → EuclideanSpace ℝ (Fin d)))
    (μInit : EuclideanSpace ℝ (Fin d)) (hμ_init : ∀ ω, μSeq 0 ω = μInit)
    (hμ_meas : ∀ t : ℕ, Measurable (μSeq t)) (hX_meas : ∀ t : ℕ, Measurable (XSeq t))
    (η : ℕ → ℝ)
    (hupd : ∀ t : ℕ, ∀ ω : Ω, μSeq (t + 1) ω = μSeq t ω + η t • est (μSeq t ω) (XSeq t ω))
    (hcond : ∀ t : ℕ,
      P.map (fun ω ↦ (μSeq t ω, XSeq t ω)) = (P.map (μSeq t)) ⊗ₘ batchKernel d B p σ)
    (t : ℕ) :
    Integrable (fun ω ↦ ‖μSeq t ω - detTraj S f p g θ σ μInit η t‖ ^ 2) P ∧
      ∫ ω, ‖μSeq t ω - detTraj S f p g θ σ μInit η t‖ ^ 2 ∂P ≤
        trajMseFactor η L t * V_est := by
  have := isMarkovKernel_batchKernel (B := B) hreg hσ
  set gradG := smoothedGrad d S f p g θ σ
  set μDet := detTraj S f p g θ σ μInit η
  induction t with
  | zero =>
    have h0 : (fun ω ↦ ‖μSeq 0 ω - μDet 0‖ ^ 2) = fun _ ↦ (0 : ℝ) := funext fun ω ↦ by
      dsimp only [μDet]
      rw [hμ_init ω, detTraj_zero, sub_self, norm_zero, zero_pow two_ne_zero]
    rw [h0]
    exact ⟨integrable_const 0, by simp [trajMseFactor]⟩
  | succ t ih =>
    let a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun μ ↦ (μ - μDet t) + η t • (gradG μ - gradG (μDet t))
    have ha_meas : Measurable a :=
      (measurable_id.sub measurable_const).add
        ((hLip.continuous_grad.measurable.sub measurable_const).const_smul (η t))
    have ha_bd : ∀ μ, ‖a μ‖ ≤ (1 + |η t| * L) * ‖μ - μDet t‖ := fun μ ↦ by
      calc ‖(μ - μDet t) + η t • (gradG μ - gradG (μDet t))‖
          ≤ ‖μ - μDet t‖ + ‖η t • (gradG μ - gradG (μDet t))‖ := norm_add_le _ _
        _ = ‖μ - μDet t‖ + |η t| * ‖gradG μ - gradG (μDet t)‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖μ - μDet t‖ + |η t| * (L * ‖μ - μDet t‖) := by
            gcongr; exact hLip.lipschitz μ (μDet t)
        _ = (1 + |η t| * L) * ‖μ - μDet t‖ := by ring
    let A : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ a (μSeq t ω)
    have h1L : 0 ≤ 1 + |η t| * L := add_nonneg zero_le_one (mul_nonneg (abs_nonneg _) hLip.nonneg)
    have hA2_int : Integrable (fun ω ↦ ‖A ω‖ ^ 2) P := by
      refine (ih.1.const_mul ((1 + |η t| * L) ^ 2)).mono'
        (((ha_meas.comp (hμ_meas t)).norm.pow_const 2).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hbd := ha_bd (μSeq t ω)
      have hnn := mul_nonneg h1L (norm_nonneg (μSeq t ω - μDet t))
      calc ‖A ω‖ ^ 2 ≤ ((1 + |η t| * L) * ‖μSeq t ω - μDet t‖) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (A ω)]) hbd
        _ = (1 + |η t| * L) ^ 2 * ‖μSeq t ω - μDet t‖ ^ 2 := by ring
    have hA2_le : ∫ ω, ‖A ω‖ ^ 2 ∂P ≤ (1 + |η t| * L) ^ 2 * (trajMseFactor η L t * V_est) := by
      calc ∫ ω, ‖A ω‖ ^ 2 ∂P
          ≤ ∫ ω, (1 + |η t| * L) ^ 2 * ‖μSeq t ω - μDet t‖ ^ 2 ∂P :=
            integral_mono hA2_int (ih.1.const_mul _) fun ω ↦ by
              have hbd := ha_bd (μSeq t ω)
              have hnn := mul_nonneg h1L (norm_nonneg (μSeq t ω - μDet t))
              calc ‖A ω‖ ^ 2 ≤ ((1 + |η t| * L) * ‖μSeq t ω - μDet t‖) ^ 2 :=
                    sq_le_sq' (by linarith [norm_nonneg (A ω)]) hbd
                _ = (1 + |η t| * L) ^ 2 * ‖μSeq t ω - μDet t‖ ^ 2 := by ring
        _ = (1 + |η t| * L) ^ 2 * ∫ ω, ‖μSeq t ω - μDet t‖ ^ 2 ∂P := integral_const_mul _ _
        _ ≤ (1 + |η t| * L) ^ 2 * (trajMseFactor η L t * V_est) :=
            mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _)
    let diff : EuclideanSpace ℝ (Fin d) × (Fin B → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) :=
      fun q ↦ est q.1 q.2 - gradG q.1
    have hdiff_meas : Measurable diff :=
      hest_meas.sub (hLip.continuous_grad.measurable.comp measurable_fst)
    have hmap_pair : Measurable (fun ω ↦ (μSeq t ω, XSeq t ω)) :=
      (hμ_meas t).prodMk (hX_meas t)
    have : IsProbabilityMeasure (P.map (μSeq t)) :=
      (Measure.isProbabilityMeasure_map_iff (hμ_meas t).aemeasurable).mpr inferInstance
    have hdiff_cp : Integrable (fun q ↦ ‖diff q‖ ^ 2)
        ((P.map (μSeq t)) ⊗ₘ batchKernel d B p σ) := by
      rw [Measure.integrable_compProd_iff (hdiff_meas.norm.pow_const 2).aestronglyMeasurable]
      refine ⟨ae_of_all _ fun μ ↦ ?_, ?_⟩
      · rw [batchKernel_apply_eq hreg μ hσ]; exact (hest_var μ).1
      · have hmeas_int : AEStronglyMeasurable
            (fun μ ↦ ∫ X, ‖‖diff (μ, X)‖ ^ 2‖ ∂(batchKernel d B p σ μ))
            (P.map (μSeq t)) :=
          ((hdiff_meas.norm.pow_const 2).norm.stronglyMeasurable.integral_kernel_prod_right
            (κ := batchKernel d B p σ)).aestronglyMeasurable
        refine (integrable_const V_est).mono' hmeas_int (ae_of_all _ fun μ ↦ ?_)
        have hnn : 0 ≤ ∫ X, ‖‖diff (μ, X)‖ ^ 2‖ ∂(batchKernel d B p σ μ) :=
          integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn, batchKernel_apply_eq hreg μ hσ]
        calc ∫ X, ‖‖diff (μ, X)‖ ^ 2‖ ∂(batchMeasure d B p μ σ)
            = ∫ X, ‖est μ X - gradG μ‖ ^ 2 ∂(batchMeasure d B p μ σ) :=
              integral_congr_ae (ae_of_all _ fun X ↦ by
                dsimp only [diff]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
          _ ≤ V_est := (hest_var μ).2
    have hdiff_P : Integrable (fun ω ↦ ‖diff (μSeq t ω, XSeq t ω)‖ ^ 2) P := by
      have h1 : Integrable (fun q ↦ ‖diff q‖ ^ 2) (P.map (fun ω ↦ (μSeq t ω, XSeq t ω))) := by
        rwa [hcond t]
      exact (integrable_map_measure h1.aestronglyMeasurable hmap_pair.aemeasurable).mp h1
    let E : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ η t • diff (μSeq t ω, XSeq t ω)
    have hE2_int : Integrable (fun ω ↦ ‖E ω‖ ^ 2) P := by
      have heq : (fun ω ↦ ‖E ω‖ ^ 2) = fun ω ↦ η t ^ 2 * ‖diff (μSeq t ω, XSeq t ω)‖ ^ 2 :=
        funext fun ω ↦ by simp only [E, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [heq]
      exact hdiff_P.const_mul _
    have hE2_le : ∫ ω, ‖E ω‖ ^ 2 ∂P ≤ η t ^ 2 * V_est := by
      have heq : (fun ω ↦ ‖E ω‖ ^ 2) = fun ω ↦ η t ^ 2 * ‖diff (μSeq t ω, XSeq t ω)‖ ^ 2 :=
        funext fun ω ↦ by simp only [E, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [heq, integral_const_mul]
      have hdiff_exp : ∫ ω, ‖diff (μSeq t ω, XSeq t ω)‖ ^ 2 ∂P ≤ V_est := by
        calc ∫ ω, ‖diff (μSeq t ω, XSeq t ω)‖ ^ 2 ∂P
            = ∫ q, ‖diff q‖ ^ 2 ∂(P.map (fun ω ↦ (μSeq t ω, XSeq t ω))) :=
              (integral_map hmap_pair.aemeasurable
                (hdiff_meas.norm.pow_const 2).aestronglyMeasurable).symm
          _ = ∫ q, ‖diff q‖ ^ 2 ∂((P.map (μSeq t)) ⊗ₘ batchKernel d B p σ) := by rw [hcond t]
          _ = ∫ μ, ∫ X, ‖diff (μ, X)‖ ^ 2 ∂(batchKernel d B p σ μ) ∂(P.map (μSeq t)) :=
              Measure.integral_compProd hdiff_cp
          _ ≤ ∫ _μ, V_est ∂(P.map (μSeq t)) := by
              refine integral_mono ?_ (integrable_const V_est) fun μ ↦ ?_
              · exact (integrable_const V_est).mono'
                  ((hdiff_meas.norm.pow_const 2).stronglyMeasurable.integral_kernel_prod_right
                    (κ := batchKernel d B p σ)).aestronglyMeasurable
                  (ae_of_all _ fun μ ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
                      batchKernel_apply_eq hreg μ hσ]
                    exact (hest_var μ).2)
              · rw [batchKernel_apply_eq hreg μ hσ]; exact (hest_var μ).2
          _ = V_est := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      exact mul_le_mul_of_nonneg_left hdiff_exp (sq_nonneg _)
    let φ : EuclideanSpace ℝ (Fin d) × (Fin B → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun q ↦ ⟪a q.1, η t • diff q⟫
    have hφ_meas : Measurable φ :=
      continuous_inner.measurable.comp
        ((ha_meas.comp measurable_fst).prodMk (hdiff_meas.const_smul (η t)))
    have hAE_int : Integrable (fun ω ↦ ⟪A ω, E ω⟫) P := by
      refine ((hA2_int.div_const 2).add (hE2_int.div_const 2)).mono'
        (hφ_meas.comp hmap_pair).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, Pi.add_apply]
      calc |⟪A ω, E ω⟫| ≤ ‖A ω‖ * ‖E ω‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖A ω‖ ^ 2 + ‖E ω‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖A ω‖ - ‖E ω‖)]
        _ = ‖A ω‖ ^ 2 / 2 + ‖E ω‖ ^ 2 / 2 := by ring
    have hAE_zero : ∫ ω, ⟪A ω, E ω⟫ ∂P = 0 := by
      have hφ_cp : Integrable φ ((P.map (μSeq t)) ⊗ₘ batchKernel d B p σ) := by
        rw [← hcond t]
        exact (integrable_map_measure hφ_meas.aestronglyMeasurable hmap_pair.aemeasurable).mpr
          hAE_int
      calc ∫ ω, ⟪A ω, E ω⟫ ∂P
          = ∫ q, φ q ∂(P.map (fun ω ↦ (μSeq t ω, XSeq t ω))) :=
            (integral_map hmap_pair.aemeasurable hφ_meas.aestronglyMeasurable).symm
        _ = ∫ q, φ q ∂((P.map (μSeq t)) ⊗ₘ batchKernel d B p σ) := by rw [hcond t]
        _ = ∫ μ, ∫ X, ⟪a μ, η t • (est μ X - gradG μ)⟫ ∂(batchKernel d B p σ μ)
              ∂(P.map (μSeq t)) := Measure.integral_compProd hφ_cp
        _ = ∫ _μ, (0 : ℝ) ∂(P.map (μSeq t)) := by
            refine integral_congr_ae (ae_of_all _ fun μ ↦ ?_)
            dsimp only
            rw [batchKernel_apply_eq hreg μ hσ]
            have : IsProbabilityMeasure (batchMeasure d B p μ σ) := by
              rw [← batchKernel_apply_eq hreg μ hσ]; infer_instance
            have hest_diff_int : Integrable (fun X ↦ est μ X - gradG μ)
                (batchMeasure d B p μ σ) := by
              have hm : Measurable (fun X ↦ est μ X - gradG μ) :=
                hdiff_meas.comp (measurable_const.prodMk measurable_id)
              exact ((integrable_const (1 / 2 : ℝ)).add ((hest_var μ).1.div_const 2)).mono'
                hm.aestronglyMeasurable (ae_of_all _ fun X ↦ by
                  rw [Pi.add_apply]; nlinarith [sq_nonneg (1 - ‖est μ X - gradG μ‖)])
            have hest_int : Integrable (est μ) (batchMeasure d B p μ σ) := by
              have heq : est μ = fun X ↦ (est μ X - gradG μ) + gradG μ :=
                funext fun X ↦ by simp
              rw [heq]; exact hest_diff_int.add (integrable_const _)
            have hmean0 : ∫ X, (est μ X - gradG μ) ∂(batchMeasure d B p μ σ) = 0 := by
              rw [integral_sub hest_int (integrable_const _), hest_unbiased μ, integral_const,
                probReal_univ, one_smul, sub_self]
            have hcomm : (fun X ↦ ⟪a μ, η t • (est μ X - gradG μ)⟫) =
                fun X ↦ (innerSL ℝ (η t • a μ)) (est μ X - gradG μ) := funext fun X ↦ by
              rw [innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right]
            rw [hcomm, (innerSL ℝ (η t • a μ)).integral_comp_comm hest_diff_int, hmean0, map_zero]
        _ = 0 := integral_zero _ _
    have hsplit : (fun ω ↦ ‖μSeq (t + 1) ω - μDet (t + 1)‖ ^ 2) =
        fun ω ↦ ‖A ω‖ ^ 2 + 2 * ⟪A ω, E ω⟫ + ‖E ω‖ ^ 2 := funext fun ω ↦ by
      have hdiff_eq : μSeq (t + 1) ω - μDet (t + 1) = A ω + E ω := by
        rw [hupd t ω]
        dsimp only [μDet]
        rw [detTraj_succ]
        dsimp only [A, a, E, diff, gradG]
        module
      rw [hdiff_eq, norm_add_sq_real]
    have hInt : Integrable (fun ω ↦ ‖μSeq (t + 1) ω - μDet (t + 1)‖ ^ 2) P := by
      rw [hsplit]
      exact (hA2_int.add (hAE_int.const_mul 2)).add hE2_int
    refine ⟨hInt, ?_⟩
    have hadd1 := integral_add (μ := P) (f := fun ω ↦ ‖A ω‖ ^ 2 + 2 * ⟪A ω, E ω⟫)
      (g := fun ω ↦ ‖E ω‖ ^ 2) (hA2_int.add (hAE_int.const_mul 2)) hE2_int
    have hadd2 := integral_add (μ := P) (f := fun ω ↦ ‖A ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪A ω, E ω⟫)
      hA2_int (hAE_int.const_mul 2)
    rw [hsplit, hadd1, hadd2, integral_const_mul, hAE_zero, mul_zero, add_zero]
    dsimp only [trajMseFactor]
    nlinarith

/-- If `c₀ ≤ R2Alignment ... μ` on the ball `‖μ‖ ≤ R₀` and a random iterate `μ` tracks
`μDet` (`‖μDet‖ ≤ R₀ - 1`) with `E[‖μ - μDet‖²] ≤ 1 / 2`, then `c₀ / 2 ≤ E[R2Alignment(μ)]`. -/
lemma integral_r2Alignment_ge_of_mse {d : ℕ} (hd : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ} {σ : Fin d → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hmono : Monotone (g θ))
    (hgMax : 0 ≤ gMax) (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hM4 : Integrable (fun z : ℝ ↦ p z * (kernelScore p z) ^ 4) volume)
    (hσ : ∀ i : Fin d, 0 < σ i) {R₀ c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hR2_ball : ∀ μ : EuclideanSpace ℝ (Fin d), ‖μ‖ ≤ R₀ → c₀ ≤ R2Alignment d S f p g θ σ μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Ω → EuclideanSpace ℝ (Fin d)) (hμ_meas : Measurable μ)
    {μDet : EuclideanSpace ℝ (Fin d)} (hDet : ‖μDet‖ ≤ R₀ - 1)
    (hMSE_int : Integrable (fun ω ↦ ‖μ ω - μDet‖ ^ 2) P)
    (hMSE_bd : ∫ ω, ‖μ ω - μDet‖ ^ 2 ∂P ≤ 1 / 2) :
    c₀ / 2 ≤ ∫ ω, R2Alignment d S f p g θ σ (μ ω) ∂P := by
  have hR2_le1 : ∀ ω : Ω, R2Alignment d S f p g θ σ (μ ω) ≤ 1 := fun ω ↦
    (one_sub_R2Alignment_mul hd hS hf hreg hmono hgMax hg_bound hM4 hσ (μ ω)).1
  have hR2_int : Integrable (fun ω ↦ R2Alignment d S f p g θ σ (μ ω)) P := by
    refine (integrable_const 1).mono'
      ((measurable_R2Alignment hS hf hreg hmono hσ).comp hμ_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_R2Alignment S f p g θ σ (μ ω))]
    exact hR2_le1 ω
  have hpt : ∀ ω : Ω, c₀ * (1 - ‖μ ω - μDet‖ ^ 2) ≤ R2Alignment d S f p g θ σ (μ ω) := by
    intro ω
    by_cases h1 : ‖μ ω - μDet‖ ≤ 1
    · have hball : ‖μ ω‖ ≤ R₀ := by
        calc ‖μ ω‖ = ‖(μ ω - μDet) + μDet‖ := by simp
          _ ≤ ‖μ ω - μDet‖ + ‖μDet‖ := norm_add_le _ _
          _ ≤ 1 + (R₀ - 1) := add_le_add h1 hDet
          _ = R₀ := by ring
      calc c₀ * (1 - ‖μ ω - μDet‖ ^ 2) ≤ c₀ * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖μ ω - μDet‖]) hc₀
        _ = c₀ := mul_one c₀
        _ ≤ R2Alignment d S f p g θ σ (μ ω) := hR2_ball (μ ω) hball
    · have hgt : 1 < ‖μ ω - μDet‖ := lt_of_not_ge h1
      have hneg : 1 - ‖μ ω - μDet‖ ^ 2 ≤ 0 := by nlinarith
      exact (mul_nonpos_of_nonneg_of_nonpos hc₀ hneg).trans
        (zero_le_R2Alignment S f p g θ σ (μ ω))
  have hlow_int : Integrable (fun ω ↦ c₀ * (1 - ‖μ ω - μDet‖ ^ 2)) P :=
    ((integrable_const 1).sub hMSE_int).const_mul c₀
  have hint_le := integral_mono hlow_int hR2_int hpt
  rw [integral_const_mul, integral_sub (integrable_const 1) hMSE_int, integral_const,
    probReal_univ, smul_eq_mul, mul_one] at hint_le
  nlinarith

end TrajectoryMSEBound

end Papers.arxiv_2605_27316
