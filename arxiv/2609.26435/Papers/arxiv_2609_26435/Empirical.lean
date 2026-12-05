module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Geissler, Shreya Jha, Ricardo
   Baptista, Benjamin Peherstorfer, "One-Step Generative Surrogate Models via Block-Triangular
   Joint Drifting", arXiv:2609.26435 (v1), https://arxiv.org/abs/2609.26435v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26435.BlockTriangular
public import Papers.arxiv_2609_26435.Loss

/-!
# Empirical Drifting Loss, Autoregressive Rollouts, and Trajectory Quantities of Interest

Formalizes the empirical mini-batch measures and projected drifting objective (Section 3.6),
autoregressive rollout marginal recovery, and trajectory-level evaluation metrics / quantities
of
interest (Section 4) of `arXiv:2609.26435v1`.

## Main declarations

- `Papers.arxiv_2609_26435.empiricalMeasure`,
  `Papers.arxiv_2609_26435.empiricalTargetLaw`,
  `Papers.arxiv_2609_26435.empiricalModelLaw`,
  `Papers.arxiv_2609_26435.fst_empiricalModelLaw_blockTriangular`: empirical target distribution
  `p̂_t`, empirical model distribution `q̂_θ(t)`, and first-marginal preservation on batches.
- `Papers.arxiv_2609_26435.empiricalProjectedJointLoss`,
  `Papers.arxiv_2609_26435.empiricalProjectedLoss`,
  `Papers.arxiv_2609_26435.empiricalProjectedJointLoss_eq_empiricalProjectedLoss`,
  `Papers.arxiv_2609_26435.empiricalProjectedLoss_nonneg`,
  `Papers.arxiv_2609_26435.empiricalProjectedLoss_eq_zero_iff`: mini-batch empirical projected
  joint and conditional drifting objectives and their exact equivalence.
- `Papers.arxiv_2609_26435.autoregressiveRolloutLaw`,
  `Papers.arxiv_2609_26435.autoregressiveRolloutLaw_eq_marginalLaw`: autoregressive one-step
  rollout distribution `X̂(t+1) = g(X̂(t), z(t), t)` and inductive recovery of all time marginals
  `marginalLaw μ₀ p t` from one-step conditional generation.
- `Papers.arxiv_2609_26435.stratonovichMidpointQoI`,
  `Papers.arxiv_2609_26435.ensembleStratonovichQoI`,
  `Papers.arxiv_2609_26435.relativeErrorStdErr`,
  `Papers.arxiv_2609_26435.duffingBarrierQoIField`,
  `Papers.arxiv_2609_26435.rayleighBenardRotationalField`,
  `Papers.arxiv_2609_26435.discreteEnergy`,
  `Papers.arxiv_2609_26435.discreteEnstrophy`: trajectory quantities of interest and discrete
  energy/enstrophy functionals from Section 4.

## Source correspondence

- `maintext.tex` (`arXiv:2609.26435v1`):
  - Section 3.6: `empiricalMeasure`, `empiricalTargetLaw`,
    `empiricalModelLaw`, `fst_empiricalModelLaw_blockTriangular`,
    `empiricalProjectedJointLoss`, `empiricalProjectedLoss`,
    `empiricalProjectedJointLoss_eq_empiricalProjectedLoss`, `autoregressiveRolloutLaw`,
    `autoregressiveRolloutLaw_eq_marginalLaw`.
  - Section 4:
    `stratonovichMidpointQoI`, `ensembleStratonovichQoI`, `relativeErrorStdErr`,
    `duffingBarrierQoIField`, `rayleighBenardRotationalField`, `discreteEnergy`,
    `discreteEnstrophy`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_26435

/-! ### Empirical batch measures and projected empirical drifting loss -/

/-- Uniform empirical measure `(1 / m) ∑_{b=1}^m δ_{pts b}` of an `m`-sample batch. -/
def empiricalMeasure {α : Type*} [MeasurableSpace α] {m : ℕ} (pts : Fin m → α) : Measure α :=
  (m : ℝ≥0∞)⁻¹ • ∑ b : Fin m, Measure.dirac (pts b)

/-- Definitional characterization of `empiricalMeasure`. -/
theorem empiricalMeasure_def {α : Type*} [MeasurableSpace α] {m : ℕ} (pts : Fin m → α) :
    empiricalMeasure pts = (m : ℝ≥0∞)⁻¹ • ∑ b : Fin m, Measure.dirac (pts b) := (rfl)

@[simp]
theorem empiricalMeasure_zero {α : Type*} [MeasurableSpace α] (pts : Fin 0 → α) :
    empiricalMeasure pts = 0 := by
  simp [empiricalMeasure_def]

/-- For `m ≠ 0`, `empiricalMeasure pts` is a probability measure. -/
instance instIsProbabilityMeasureEmpiricalMeasure {α : Type*} [MeasurableSpace α] {m : ℕ}
    [NeZero m] (pts : Fin m → α) :
    IsProbabilityMeasure (empiricalMeasure pts) := by
  refine ⟨?_⟩
  have hm : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hm_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  have hsum : (∑ b : Fin m, Measure.dirac (pts b)) Set.univ =
      ∑ b : Fin m, Measure.dirac (pts b) Set.univ := by
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  simp only [empiricalMeasure_def, smul_apply, hsum,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, smul_eq_mul, ENNReal.inv_mul_cancel hm hm_top]

/-- Pushing forward `empiricalMeasure pts` along a measurable map `φ` yields the empirical measure
of `φ ∘ pts`. -/
theorem map_empiricalMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : ℕ}
    (pts : Fin m → α) {φ : α → β} (hφ : Measurable φ) :
    (empiricalMeasure pts).map φ = empiricalMeasure (φ ∘ pts) := by
  ext s hs
  have hsum₁ : (∑ b : Fin m, Measure.dirac (pts b)) (φ ⁻¹' s) =
      ∑ b : Fin m, Measure.dirac (pts b) (φ ⁻¹' s) := by
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | insert a u ha ih => simp [Finset.sum_insert ha, ih]
  have hsum₂ : (∑ b : Fin m, Measure.dirac ((φ ∘ pts) b)) s =
      ∑ b : Fin m, Measure.dirac ((φ ∘ pts) b) s := by
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | insert a u ha ih => simp [Finset.sum_insert ha]
  simp only [empiricalMeasure_def, Measure.map_apply hφ hs, smul_apply, smul_eq_mul]
  congr 1
  calc (∑ b : Fin m, Measure.dirac (pts b)) (φ ⁻¹' s)
      = ∑ b : Fin m, Measure.dirac (pts b) (φ ⁻¹' s) := hsum₁
    _ = ∑ b : Fin m, Measure.dirac ((φ ∘ pts) b) s := by
          refine Finset.sum_congr (M := ℝ≥0∞) rfl fun b _ ↦ ?_
          by_cases h : φ (pts b) ∈ s <;>
            simp [Measure.dirac_apply' _ (hφ hs), Measure.dirac_apply' _ hs, h]
    _ = (∑ b : Fin m, Measure.dirac ((φ ∘ pts) b)) s := hsum₂.symm

/-- Empirical joint target distribution `p̂_t = (1 / n_B) ∑_{b=1}^{n_B} δ_{(x^b(t), x^b(t+1))}`. -/
def empiricalTargetLaw {n nB : ℕ} (pairs : Fin nB → Joint n) : Measure (Joint n) :=
  empiricalMeasure pairs

/-- Empirical joint model distribution `q̂_θ(t) = (1 / n_B) ∑_{b=1}^{n_B} δ_{f_θ(x̄^b(t), z^b,
t)}`. -/
def empiricalModelLaw {Z : Type*} {n nB : ℕ}
    (xBar : Fin nB → State n) (zBatch : Fin nB → Z)
    (f : State n → Z → ℕ → Joint n) (t : ℕ) : Measure (Joint n) :=
  empiricalMeasure fun b ↦ f (xBar b) (zBatch b) t

/-- First-marginal preservation on empirical mini-batches: pushing `empiricalModelLaw` for a
block-triangular generator `blockTriangularMap g` along `firstBlockProj n` recovers the empirical
conditioning measure `empiricalMeasure xBar`. -/
theorem fst_empiricalModelLaw_blockTriangular {Z : Type*} {n nB : ℕ}
    (xBar : Fin nB → State n) (zBatch : Fin nB → Z)
    (g : State n → Z → ℕ → State n) (t : ℕ) :
    (empiricalModelLaw xBar zBatch (blockTriangularMap g) t).map (firstBlockProj n) =
      empiricalMeasure xBar := by
  rw [empiricalModelLaw, map_empiricalMeasure _ (measurable_firstBlockProj n)]
  congr 1
  ext1 b
  exact firstBlockProj_blockTriangularMap g (xBar b) (zBatch b) t

/-- Mini-batch empirical projected joint drifting objective over `n_t` sampled time indices and
`n_B` particles per time index. -/
def empiricalProjectedJointLoss {Z : Type*} {n nt nB : ℕ}
    (tBatch : Fin nt → ℕ) (xBar : Fin nt → Fin nB → State n) (zBatch : Fin nt → Fin nB → Z)
    (h : ℝ) (VHat : Fin nt → Joint n → Joint n)
    (f_θ f_j : State n → Z → ℕ → Joint n) : ℝ :=
  ((nt * nB : ℕ) : ℝ)⁻¹ *
    ∑ k : Fin nt, ∑ b : Fin nB,
      ‖f_θ (xBar k b) (zBatch k b) (tBatch k) -
        (f_j (xBar k b) (zBatch k b) (tBatch k) +
          h • blockSecondProj n (VHat k (f_j (xBar k b) (zBatch k b) (tBatch k))))‖ ^ 2

/-- Mini-batch empirical conditional drifting loss `\widehat{\mathcal{L}}(\theta; \theta_j)`
(`\label{eq:EmpiricalProjectedLoss}`, line 678 of `maintext.tex`). -/
def empiricalProjectedLoss {Z : Type*} {n nt nB : ℕ}
    (tBatch : Fin nt → ℕ) (xBar : Fin nt → Fin nB → State n) (zBatch : Fin nt → Fin nB → Z)
    (h : ℝ) (VHat₂ : Fin nt → Joint n → State n)
    (g_θ g_j : State n → Z → ℕ → State n) : ℝ :=
  ((nt * nB : ℕ) : ℝ)⁻¹ *
    ∑ k : Fin nt, ∑ b : Fin nB,
      ‖g_θ (xBar k b) (zBatch k b) (tBatch k) -
        (g_j (xBar k b) (zBatch k b) (tBatch k) +
          h • VHat₂ k (blockTriangularMap g_j (xBar k b) (zBatch k b) (tBatch k)))‖ ^ 2

/-- Definitional characterization of `empiricalProjectedLoss`. -/
theorem empiricalProjectedLoss_def {Z : Type*} {n nt nB : ℕ}
    (tBatch : Fin nt → ℕ) (xBar : Fin nt → Fin nB → State n) (zBatch : Fin nt → Fin nB → Z)
    (h : ℝ) (VHat₂ : Fin nt → Joint n → State n)
    (g_θ g_j : State n → Z → ℕ → State n) :
    empiricalProjectedLoss tBatch xBar zBatch h VHat₂ g_θ g_j =
      ((nt * nB : ℕ) : ℝ)⁻¹ *
        ∑ k : Fin nt, ∑ b : Fin nB,
          ‖g_θ (xBar k b) (zBatch k b) (tBatch k) -
            (g_j (xBar k b) (zBatch k b) (tBatch k) +
              h • VHat₂ k (blockTriangularMap g_j (xBar k b) (zBatch k b) (tBatch k)))‖ ^ 2 :=
  (rfl)

/-- Under the block-triangular parametrization, `empiricalProjectedJointLoss` reduces identically
to `empiricalProjectedLoss`. -/
theorem empiricalProjectedJointLoss_eq_empiricalProjectedLoss {Z : Type*} {n nt nB : ℕ}
    (tBatch : Fin nt → ℕ) (xBar : Fin nt → Fin nB → State n) (zBatch : Fin nt → Fin nB → Z)
    (h : ℝ) (VHat : Fin nt → Joint n → Joint n)
    (g_θ g_j : State n → Z → ℕ → State n) :
    empiricalProjectedJointLoss tBatch xBar zBatch h VHat
        (blockTriangularMap g_θ) (blockTriangularMap g_j) =
      empiricalProjectedLoss tBatch xBar zBatch h
        (fun k y ↦ secondBlockProj n (VHat k y)) g_θ g_j := by
  unfold empiricalProjectedJointLoss empiricalProjectedLoss
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  exact norm_blockTriangularMap_sub_transportedTarget_sq g_θ g_j h (VHat k)
    (xBar k b) (zBatch k b) (tBatch k)

/-- Nonnegativity of `empiricalProjectedLoss`. -/
theorem empiricalProjectedLoss_nonneg {Z : Type*} {n nt nB : ℕ}
    (tBatch : Fin nt → ℕ) (xBar : Fin nt → Fin nB → State n) (zBatch : Fin nt → Fin nB → Z)
    (h : ℝ) (VHat₂ : Fin nt → Joint n → State n)
    (g_θ g_j : State n → Z → ℕ → State n) :
    0 ≤ empiricalProjectedLoss tBatch xBar zBatch h VHat₂ g_θ g_j := by
  rw [empiricalProjectedLoss_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For nonempty batches (`nt ≠ 0`, `nB ≠ 0`), `empiricalProjectedLoss` vanishes if and only if
every batch sample `(k, b)` matches its drifted target. -/
theorem empiricalProjectedLoss_eq_zero_iff {Z : Type*} {n nt nB : ℕ} [NeZero nt] [NeZero nB]
    (tBatch : Fin nt → ℕ) (xBar : Fin nt → Fin nB → State n) (zBatch : Fin nt → Fin nB → Z)
    (h : ℝ) (VHat₂ : Fin nt → Joint n → State n)
    (g_θ g_j : State n → Z → ℕ → State n) :
    empiricalProjectedLoss tBatch xBar zBatch h VHat₂ g_θ g_j = 0 ↔
      ∀ (k : Fin nt) (b : Fin nB),
        g_θ (xBar k b) (zBatch k b) (tBatch k) =
          g_j (xBar k b) (zBatch k b) (tBatch k) +
            h • VHat₂ k (blockTriangularMap g_j (xBar k b) (zBatch k b) (tBatch k)) := by
  rw [empiricalProjectedLoss_def]
  have hpos : (0 : ℝ) < (((nt * nB : ℕ) : ℝ))⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (Nat.mul_pos (NeZero.pos nt) (NeZero.pos nB)))
  rw [mul_eq_zero, or_iff_right hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), Finset.mem_univ,
    true_implies, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-! ### Autoregressive rollout sampling and marginal recovery -/

/-- Autoregressive rollout marginal law: starting from
`X̂(0) ~ μ₀`, each step pushes `X̂(t) × π` forward along `(x, z) ↦ g(x, z, t)`. -/
def autoregressiveRolloutLaw {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ₀ : Measure (State n)) (π : Measure Z)
    (g : State n → Z → ℕ → State n) : ℕ → Measure (State n)
  | 0 => μ₀
  | t + 1 => ((autoregressiveRolloutLaw μ₀ π g t).prod π).map fun q ↦ g q.1 q.2 t

@[simp]
theorem autoregressiveRolloutLaw_zero {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ₀ : Measure (State n)) (π : Measure Z) (g : State n → Z → ℕ → State n) :
    autoregressiveRolloutLaw μ₀ π g 0 = μ₀ := (rfl)

@[simp]
theorem autoregressiveRolloutLaw_succ {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ₀ : Measure (State n)) (π : Measure Z) (g : State n → Z → ℕ → State n) (t : ℕ) :
    autoregressiveRolloutLaw μ₀ π g (t + 1) =
      ((autoregressiveRolloutLaw μ₀ π g t).prod π).map fun q ↦ g q.1 q.2 t := (rfl)

/-- One step of `autoregressiveRolloutLaw` equals kernel composition with `condGenKernel`. -/
theorem autoregressiveRolloutLaw_succ_eq_comp {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ₀ : Measure (State n)) (π : Measure Z) [IsProbabilityMeasure π]
    (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : Measurable (fun q : State n × Z ↦ g q.1 q.2 t))
    [SFinite (autoregressiveRolloutLaw μ₀ π g t)] :
    autoregressiveRolloutLaw μ₀ π g (t + 1) =
      condGenKernel π g t hg ∘ₘ autoregressiveRolloutLaw μ₀ π g t := by
  have hsnd := snd_modelJointLaw_blockTriangular (autoregressiveRolloutLaw μ₀ π g t) π g t
    hg.aemeasurable
  have hcomp : (secondBlockProj n : Joint n → State n) = Prod.snd ∘ WithLp.ofLp :=
    funext fun z ↦ secondBlockProj_apply n z
  have hof : (modelJointLaw (autoregressiveRolloutLaw μ₀ π g t) π (blockTriangularMap g) t).map
      (secondBlockProj n) =
      ((modelJointLaw (autoregressiveRolloutLaw μ₀ π g t) π (blockTriangularMap g) t).map
        WithLp.ofLp).snd := by
    rw [Measure.snd, Measure.map_map measurable_snd
      (@WithLp.measurable_ofLp 2 (State n × State n) _), hcomp]
  rw [autoregressiveRolloutLaw_succ, ← hsnd, hof,
    ofLp_modelJointLaw_blockTriangular_eq_compProd _ π g t hg, Measure.snd_compProd]

/-- **Autoregressive marginal recovery**: if `g` is a one-step conditional generator for `p t` under
`marginalLaw μ₀ p t` at every step `t < T`, then the autoregressive rollout distribution
`autoregressiveRolloutLaw μ₀ π g t` matches the true time marginal `marginalLaw μ₀ p t` for
every `t ≤ T`. -/
theorem autoregressiveRolloutLaw_eq_marginalLaw {Z : Type*} [MeasurableSpace Z] {n T : ℕ}
    (μ₀ : Measure (State n)) [IsProbabilityMeasure μ₀]
    (p : ℕ → Kernel (State n) (State n)) [∀ t, IsMarkovKernel (p t)]
    (π : Measure Z) [IsProbabilityMeasure π]
    (g : State n → Z → ℕ → State n)
    (hg : ∀ t < T, Measurable (fun q : State n × Z ↦ g q.1 q.2 t))
    (hgen : ∀ t < T, IsConditionalGenerator π (p t) (marginalLaw μ₀ p t) g t) :
    ∀ t ≤ T, autoregressiveRolloutLaw μ₀ π g t = marginalLaw μ₀ p t := by
  intro t ht
  induction t with
  | zero => rw [autoregressiveRolloutLaw_zero, marginalLaw_zero]
  | succ t ih =>
      have htT : t < T := Nat.lt_of_succ_le ht
      have hprev : autoregressiveRolloutLaw μ₀ π g t = marginalLaw μ₀ p t := ih (Nat.le_of_lt htT)
      have hsf : SFinite (autoregressiveRolloutLaw μ₀ π g t) := by
        rw [hprev]; infer_instance
      rw [autoregressiveRolloutLaw_succ_eq_comp μ₀ π g t (hg t htT), hprev, marginalLaw_succ]
      exact Measure.comp_congr
        ((isConditionalGenerator_iff_ae_eq_condGenKernel π (p t) (marginalLaw μ₀ p t) g t
          (hg t htT)).1 (hgen t htT))

/-! ### Section 4 trajectory quantities of interest and discrete energy/enstrophy -/

/-- Stratonovich midpoint discrete trajectory functional (`\label{eq:StratMidpoint}`, line 863):
`q̂_φ(X) = ∑_{k=0}^{K-1} ⟨φ((t_k + t_{k+1})/2, (X(t_k) + X(t_{k+1}))/2), X(t_{k+1}) - X(t_k)⟩`. -/
def stratonovichMidpointQoI {n K : ℕ} (φ : ℝ → State n → State n)
    (times : Fin (K + 1) → ℝ) (traj : Fin (K + 1) → State n) : ℝ :=
  ∑ k : Fin K,
    ⟪φ ((times k.castSucc + times k.succ) / 2)
        ((2 : ℝ)⁻¹ • (traj k.castSucc + traj k.succ)),
      traj k.succ - traj k.castSucc⟫

/-- Ensemble mean `Q̂_φ(𝒟) = (1 / N) ∑_{i=1}^N q̂_φ(X^{(i)})` (`\label{eq:StratMidpoint}`,
line 864). -/
def ensembleStratonovichQoI {n N K : ℕ} (φ : ℝ → State n → State n)
    (times : Fin (K + 1) → ℝ) (trajs : Fin N → Fin (K + 1) → State n) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, stratonovichMidpointQoI φ times (trajs i)

/-- Relative-error standard error `(Var[q̂_φ(X) - q̂_φ(X̂)])^{1/2} / (√N |Q̂_φ(𝒟)|)`
(`\label{eq:StratRelErrSE}`, line 868). -/
def relativeErrorStdErr (varDiff : ℝ) (N : ℕ) (meanRef : ℝ) : ℝ :=
  Real.sqrt varDiff / (Real.sqrt N * |meanRef|)

/-- Duffing oscillator barrier-crossing test vector field (`\label{eq:DuffingQoI}`, line 855):
`φ(x) = ((1 / √(2π)) exp(-x₁² / 2) tanh(x₂), 0)`. -/
def duffingBarrierQoIField (x : State 2) : State 2 :=
  WithLp.toLp 2 ![
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x 0) ^ 2 / 2) * Real.tanh (x 1),
    0
  ]

/-- Rayleigh–Bénard rotational-current test vector field `\phi(x) = Q^\top R Q x` in the
`(x₆, x₇)` plane (`\label{eq:RBQoI}`, line 911, 0-indexed coordinates `5` and `6`). -/
def rayleighBenardRotationalField (x : State 9) : State 9 :=
  WithLp.toLp 2 fun i : Fin 9 ↦
    if i = ⟨5, by omega⟩ then -(x ⟨6, by omega⟩)
    else if i = ⟨6, by omega⟩ then x ⟨5, by omega⟩
    else 0

/-- Orthogonality of `rayleighBenardRotationalField x` to `x`: `⟪φ(x), x⟫ = 0`. -/
theorem inner_rayleighBenardRotationalField_self (x : State 9) :
    ⟪rayleighBenardRotationalField x, x⟫ = 0 := by
  rw [PiLp.inner_apply]
  simp only [rayleighBenardRotationalField, WithLp.ofLp_toLp, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_succ]
  norm_num [Fin.ext_iff]
  ring

/-- Rotational alignment of `rayleighBenardRotationalField x` with an increment `dx`:
`⟪φ(x), dx⟫ = x₆ dx₇ - x₇ dx₆`. -/
theorem inner_rayleighBenardRotationalField_apply (x dx : State 9) :
    ⟪rayleighBenardRotationalField x, dx⟫ =
      x ⟨5, by omega⟩ * dx ⟨6, by omega⟩ - x ⟨6, by omega⟩ * dx ⟨5, by omega⟩ := by
  rw [PiLp.inner_apply]
  simp only [rayleighBenardRotationalField, WithLp.ofLp_toLp, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_succ]
  norm_num [Fin.ext_iff]
  ring

/-- Discrete energy `(1 / 2) w ∑_{j=1}^M ‖u_j‖²`. -/
def discreteEnergy {E : Type*} [NormedAddCommGroup E] {M : ℕ}
    (quadWeight : ℝ) (u : Fin M → E) : ℝ :=
  (2 : ℝ)⁻¹ * quadWeight * ∑ j : Fin M, ‖u j‖ ^ 2

/-- Discrete enstrophy `(1 / 2) w ∑_{j=1}^M ‖ω_j‖²`. -/
def discreteEnstrophy {E : Type*} [NormedAddCommGroup E] {M : ℕ}
    (quadWeight : ℝ) (vorticity : Fin M → E) : ℝ :=
  (2 : ℝ)⁻¹ * quadWeight * ∑ j : Fin M, ‖vorticity j‖ ^ 2

/-- Nonnegativity of `discreteEnergy` for nonnegative quadrature weight `quadWeight`. -/
theorem discreteEnergy_nonneg {E : Type*} [NormedAddCommGroup E] {M : ℕ}
    {quadWeight : ℝ} (hw : 0 ≤ quadWeight) (u : Fin M → E) :
    0 ≤ discreteEnergy quadWeight u := by
  unfold discreteEnergy
  exact mul_nonneg (mul_nonneg (by positivity) hw) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `discreteEnstrophy` for nonnegative quadrature weight `quadWeight`. -/
theorem discreteEnstrophy_nonneg {E : Type*} [NormedAddCommGroup E] {M : ℕ}
    {quadWeight : ℝ} (hw : 0 ≤ quadWeight) (vorticity : Fin M → E) :
    0 ≤ discreteEnstrophy quadWeight vorticity :=
  discreteEnergy_nonneg hw vorticity

end Papers.arxiv_2609_26435

end
