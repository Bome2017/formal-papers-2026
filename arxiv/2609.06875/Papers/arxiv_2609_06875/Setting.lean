module

/-
Source paper attribution (adapted work):
This Lean 4 module is an AI-generated formalization adapted from
Sarang Sutavani and Umesh Vaidya,
"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems",
arXiv:2609.06875 (v1, 2026), https://arxiv.org/abs/2609.06875v1.
Copyright © 2026 Sarang Sutavani, Umesh Vaidya; licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2609_06875/README.md.
-/

public import PaperLib.Dynamics.KoopmanOperator.Basic
public import PaperLib.Topology.Grassmannian.ChordalMetric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2609_06875.Defs
public import Papers.arxiv_2609_06875.Grassmann.Basic
public import TauCeti.Analysis.InnerProductSpace.SingularSubspace.Basic
public import TauCeti.Analysis.InnerProductSpace.SingularValues
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Second-Moment Operators, Lifted Behaviors, and Koopman-Behavioral Distances

This module formalizes Assumption 1, Definition 1, Eq. `\label{eq:dominant_behavior_subspace}`,
and Definition 2 of Sutavani and Vaidya,
*"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems"*
(`arXiv:2609.06875v1`):

* Stochastic Koopman operator bridges (`stochasticKoopman_eq_measureTheory_stochasticKoopman`,
  `integral_step_eq_integral_stochasticKoopman`), connecting `\label{eq:stoch_koopman_def}` to
  `MeasureTheory.stochasticKoopman` and expectations along $x_{t+1} = f(x_t, \xi_t)$.
* Population and empirical segment second-moment operators (`segmentOuterProduct`,
  `populationSecondMoment`, `populationSecondMoment_eq_integral_segmentOuterProduct`,
  `IsNondegenerateSecondMomentOn`, `empiricalSecondMoment`), including the bridge from the
  paper's finite second-moment assumption $\mathbb{E}\|\psi(x_t)\|^2 < \infty$ to componentwise
  second-moment integrability (`integrable_mul_of_integrable_norm_sq`).
* Empirical lifted finite-horizon behavior $\mathcal{B}_L(\mathcal{D}; \psi)$ (`empiricalBehavior`,
  Definition 1), dominant $r$-dimensional left singular subspace (`dominantLeftSingularSubspace`,
  `dominantLeftSingularSubspace_eq_topLeftSingularSubmodule`, `HasDominantSingularGap`,
  `finrank_dominantLeftSingularSubspace`), its identification with the leading eigenspace of any
  symmetric positive-semidefinite operator and of `empiricalSecondMoment`
  (`dominantLeftSingularSubspace_eq_leadingEigenspace_of_psd`,
  `dominantBehavior_eq_dominantLeftSingularSubspace_empiricalSecondMoment`), practical dominant
  behavior $\mathcal{B}_{L,r}(\mathcal{D}; \psi)$ (`dominantBehavior`), and deterministic
  energy-threshold rank selection (`energyThresholdRank`, `energyThresholdBehavior`).
* Full, rank-$r$ truncated, and energy-threshold Koopman-behavioral distances
  (`koopmanBehavioralDistance`, `truncatedKoopmanBehavioralDistance`,
  `energyThresholdKoopmanBehavioralDistance`, Definition 2) and their basic metric properties.

All declarations reside in `namespace Papers.arxiv_2609_06875`.
-/

public section

namespace Papers.arxiv_2609_06875

open scoped BoundedContinuousFunction InnerProductSpace RealInnerProductSpace

/-! ### 1. Second-Moment Operators and Multi-Rollout Sampling Structure (Assumption 1) -/

section SecondMoment

variable {L N : ℕ}

/-- The rank-one segment outer product operator $\mathbf{Z}\mathbf{Z}^\top$ on
`LiftedSegmentSpace L N`, sending $v \mapsto \langle \mathbf{Z}, v \rangle \mathbf{Z}$. -/
noncomputable def segmentOuterProduct (Z : LiftedSegmentSpace L N) :
    LiftedSegmentSpace L N →ₗ[ℝ] LiftedSegmentSpace L N :=
  (InnerProductSpace.rankOne ℝ Z Z).toLinearMap

/-- Unfolding lemma for `segmentOuterProduct`. -/
theorem segmentOuterProduct_def (Z : LiftedSegmentSpace L N) :
    segmentOuterProduct Z = (InnerProductSpace.rankOne ℝ Z Z).toLinearMap :=
  (rfl)

@[simp, grind =]
theorem segmentOuterProduct_apply (Z v : LiftedSegmentSpace L N) :
    segmentOuterProduct Z v = ⟪Z, v⟫_ℝ • Z :=
  (rfl)

/-- The rank-one outer product operator $\mathbf{Z}\mathbf{Z}^\top$ is self-adjoint (symmetric). -/
theorem isSymmetric_segmentOuterProduct (Z : LiftedSegmentSpace L N) :
    (segmentOuterProduct Z).IsSymmetric := by
  intro u v
  simp only [segmentOuterProduct_apply, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm Z u, mul_comm]

/-- The quadratic form of $\mathbf{Z}\mathbf{Z}^\top$ evaluates to
$\langle \mathbf{Z}, v \rangle^2$. -/
@[grind =]
theorem inner_segmentOuterProduct_self (Z v : LiftedSegmentSpace L N) :
    ⟪segmentOuterProduct Z v, v⟫_ℝ = ⟪Z, v⟫_ℝ ^ 2 := by
  simp [segmentOuterProduct_apply, real_inner_smul_left, sq]

/-- The population segment second-moment operator
$\mathcal{M}_L := \mathbb{E}[\mathbf{Z}_t \mathbf{Z}_t^\top]$ associated with a random lifted
segment $Z : \Omega \to \mathbb{R}^{NL}$ under a measure $\mu$, acting via the second-moment
matrix entries $(\mathcal{M}_L)_{p,q} = \int Z(\omega)_p Z(\omega)_q \, d\mu(\omega)$
(Assumption 1). -/
noncomputable def populationSecondMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (Z : Ω → LiftedSegmentSpace L N) :
    LiftedSegmentSpace L N →ₗ[ℝ] LiftedSegmentSpace L N where
  toFun v :=
    WithLp.toLp 2 fun p : Fin L × Fin N ↦
      ∑ q : Fin L × Fin N, (∫ ω, Z ω p * Z ω q ∂μ) * v q
  map_add' u v := by
    ext p
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_left_comm]

/-- Unfolding lemma for `populationSecondMoment`. -/
theorem populationSecondMoment_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (Z : Ω → LiftedSegmentSpace L N)
    (v : LiftedSegmentSpace L N) :
    populationSecondMoment μ Z v =
      WithLp.toLp 2 fun p : Fin L × Fin N ↦
        ∑ q : Fin L × Fin N, (∫ ω, Z ω p * Z ω q ∂μ) * v q :=
  (rfl)

@[simp, grind =]
theorem populationSecondMoment_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (Z : Ω → LiftedSegmentSpace L N)
    (v : LiftedSegmentSpace L N) (p : Fin L × Fin N) :
    populationSecondMoment μ Z v p =
      ∑ q : Fin L × Fin N, (∫ ω, Z ω p * Z ω q ∂μ) * v q :=
  (rfl)

/-- Finite second moment $\mathbb{E}\|Z\|^2 < \infty$ implies componentwise integrability of every
entry $Z(\omega)_p Z(\omega)_q$ of $\mathbf{Z}\mathbf{Z}^\top$ (Section II, lines 134 & 164). -/
theorem integrable_mul_of_integrable_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {Z : Ω → LiftedSegmentSpace L N}
    (hmeas : MeasureTheory.AEStronglyMeasurable Z μ)
    (hsq : MeasureTheory.Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ)
    (p q : Fin L × Fin N) :
    MeasureTheory.Integrable (fun ω ↦ Z ω p * Z ω q) μ := by
  have hmp : MeasureTheory.AEStronglyMeasurable (fun ω ↦ Z ω p) μ :=
    (EuclideanSpace.proj p).continuous.comp_aestronglyMeasurable hmeas
  have hmq : MeasureTheory.AEStronglyMeasurable (fun ω ↦ Z ω q) μ :=
    (EuclideanSpace.proj q).continuous.comp_aestronglyMeasurable hmeas
  refine hsq.mono' (hmp.mul hmq) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, sq]
  have hp : |Z ω p| ≤ ‖Z ω‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z ω) p
  have hq : |Z ω q| ≤ ‖Z ω‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z ω) q
  exact mul_le_mul hp hq (abs_nonneg _) (norm_nonneg _)

/-- Squared Euclidean norm of a stacked length-$L$ lifted segment equals the sum of the squared
norms of its $L$ lifted states. -/
theorem norm_sq_stackedSegment {n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ‖stackedSegment ψ L x t‖ ^ 2 = ∑ k : Fin L, ‖ψ (x (t + k.1))‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [stackedSegment_apply]

/-- If each lifted state satisfies $\mathbb{E}\|\psi(x_{t+k})\|^2 < \infty$ for $k < L$, then the
stacked segment has finite second moment $\mathbb{E}\|\mathbf{Z}_t\|^2 < \infty$. -/
theorem integrable_norm_sq_stackedSegment {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (X : Ω → ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hX : ∀ k : Fin L, MeasureTheory.Integrable (fun ω ↦ ‖ψ (X ω (t + k.1))‖ ^ 2) μ) :
    MeasureTheory.Integrable (fun ω ↦ ‖stackedSegment ψ L (X ω) t‖ ^ 2) μ := by
  have heq : (fun ω ↦ ‖stackedSegment ψ L (X ω) t‖ ^ 2) =
      fun ω ↦ ∑ k : Fin L, ‖ψ (X ω (t + k.1))‖ ^ 2 :=
    funext fun ω ↦ norm_sq_stackedSegment ψ (X ω) t
  rw [heq]
  exact MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hX k

/-- The population segment second-moment operator $\mathcal{M}_L$ is symmetric. -/
theorem isSymmetric_populationSecondMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (Z : Ω → LiftedSegmentSpace L N) :
    (populationSecondMoment μ Z).IsSymmetric := by
  intro u v
  simp only [PiLp.inner_apply, populationSecondMoment_apply, RCLike.inner_apply,
    conj_trivial, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hcomm : (∫ ω, Z ω p * Z ω q ∂μ) = ∫ ω, Z ω q * Z ω p ∂μ := by
    congr 1 with ω
    ring
  rw [hcomm]
  ring

/-- When all second-moment entries $Z(\omega)_p Z(\omega)_q$ are $\mu$-integrable, the $p$-th
component of $\mathcal{M}_L v$ is $\mathbb{E}[\langle Z, v \rangle Z_p]$. -/
theorem populationSecondMoment_apply_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (Z : Ω → LiftedSegmentSpace L N)
    (hZ : ∀ p q : Fin L × Fin N, MeasureTheory.Integrable (fun ω ↦ Z ω p * Z ω q) μ)
    (v : LiftedSegmentSpace L N) (p : Fin L × Fin N) :
    populationSecondMoment μ Z v p = ∫ ω, ⟪Z ω, v⟫_ℝ * Z ω p ∂μ := by
  rw [populationSecondMoment_apply]
  have hterm : ∀ q : Fin L × Fin N,
      (∫ ω, Z ω p * Z ω q ∂μ) * v q = ∫ ω, (v q * Z ω q) * Z ω p ∂μ := by
    intro q
    rw [← MeasureTheory.integral_mul_const]
    congr 1 with ω
    ring
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q, ← MeasureTheory.integral_finsetSum]
  · congr 1 with ω
    simp [PiLp.inner_apply, Finset.sum_mul]
  · intro q _
    have hq := (hZ p q).mul_const (v q)
    refine hq.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    ring

/-- Under second-moment integrability, the quadratic form of $\mathcal{M}_L$ is
$\langle \mathcal{M}_L v, v \rangle = \mathbb{E}[\langle Z, v \rangle^2]$. -/
theorem inner_populationSecondMoment_self {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (Z : Ω → LiftedSegmentSpace L N)
    (hZ : ∀ p q : Fin L × Fin N, MeasureTheory.Integrable (fun ω ↦ Z ω p * Z ω q) μ)
    (v : LiftedSegmentSpace L N) :
    ⟪populationSecondMoment μ Z v, v⟫_ℝ = ∫ ω, ⟪Z ω, v⟫_ℝ ^ 2 ∂μ := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial,
    populationSecondMoment_apply_eq_integral μ Z hZ v]
  have hint : ∀ p : Fin L × Fin N,
      MeasureTheory.Integrable (fun ω ↦ ⟪Z ω, v⟫_ℝ * Z ω p) μ := by
    intro p
    have hsum : MeasureTheory.Integrable
        (fun ω ↦ ∑ q : Fin L × Fin N, v q * (Z ω p * Z ω q)) μ :=
      MeasureTheory.integrable_finsetSum _ fun q _ ↦ (hZ p q).const_mul (v q)
    refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hmul : ∀ p : Fin L × Fin N,
      v p * ∫ ω, ⟪Z ω, v⟫_ℝ * Z ω p ∂μ = ∫ ω, ⟪Z ω, v⟫_ℝ * (v p * Z ω p) ∂μ := by
    intro p
    rw [← MeasureTheory.integral_const_mul]
    congr 1 with ω
    ring
  rw [Finset.sum_congr rfl fun p _ ↦ hmul p, ← MeasureTheory.integral_finsetSum]
  · congr 1 with ω
    simp [PiLp.inner_apply, ← Finset.mul_sum, sq]
  · intro p _
    have hp := (hint p).const_mul (v p)
    refine hp.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    ring

/-- The population segment second-moment operator $\mathcal{M}_L$ is positive semidefinite under
second-moment integrability. -/
theorem inner_populationSecondMoment_self_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (Z : Ω → LiftedSegmentSpace L N)
    (hZ : ∀ p q : Fin L × Fin N, MeasureTheory.Integrable (fun ω ↦ Z ω p * Z ω q) μ)
    (v : LiftedSegmentSpace L N) :
    0 ≤ ⟪populationSecondMoment μ Z v, v⟫_ℝ := by
  rw [inner_populationSecondMoment_self μ Z hZ v]
  exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- Nondegeneracy of the population segment second-moment operator $\mathcal{M}_L$ on a subspace
$S \subseteq \mathbb{R}^{NL}$ (Assumption 1): $\langle \mathcal{M}_L v, v \rangle > 0$ for every
nonzero $v \in S$. -/
def IsNondegenerateSecondMomentOn {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (Z : Ω → LiftedSegmentSpace L N)
    (S : Submodule ℝ (LiftedSegmentSpace L N)) : Prop :=
  ∀ v ∈ S, v ≠ 0 → 0 < ⟪populationSecondMoment μ Z v, v⟫_ℝ

@[simp, grind =]
theorem isNondegenerateSecondMomentOn_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (Z : Ω → LiftedSegmentSpace L N)
    (S : Submodule ℝ (LiftedSegmentSpace L N)) :
    IsNondegenerateSecondMomentOn μ Z S ↔
      ∀ v ∈ S, v ≠ 0 → 0 < ⟪populationSecondMoment μ Z v, v⟫_ℝ :=
  Iff.rfl

/-- If $\mathcal{M}_L$ is nondegenerate on $S$, then $\mathcal{M}_L v \ne 0$ for every nonzero
$v \in S$. -/
theorem IsNondegenerateSecondMomentOn.apply_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {Z : Ω → LiftedSegmentSpace L N}
    {S : Submodule ℝ (LiftedSegmentSpace L N)}
    (hnd : IsNondegenerateSecondMomentOn μ Z S) {v : LiftedSegmentSpace L N}
    (hvS : v ∈ S) (hv0 : v ≠ 0) :
    populationSecondMoment μ Z v ≠ 0 := by
  intro hzero
  have hpos := hnd v hvS hv0
  rw [hzero, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- The target Gram operator $H_L(\mathcal{D}; \psi) H_L(\mathcal{D}; \psi)^\top$ decomposes as the
sum of the rank-one outer products of the sampled lifted segments. -/
theorem liftedHankelMap_comp_adjoint {n : ℕ} {ι : Type*} [Fintype ι]
    (D : RolloutDataset n ι) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (v : LiftedSegmentSpace L N) :
    ((liftedHankelMap D ψ L) ∘ₗ (liftedHankelMap D ψ L).adjoint) v =
      ∑ s : ι, segmentOuterProduct (stackedSegment ψ L (D.segment s) 0) v := by
  simp [LinearMap.comp_apply, liftedHankelMap_apply]

/-- The empirical segment second-moment operator
$\widehat{\mathcal{M}}_L(\mathcal{D}; \psi) :=
\tau^{-1} H_L(\mathcal{D}; \psi) H_L(\mathcal{D}; \psi)^\top$ normalized by the number of segments
$\tau = |\iota|$ (Section II, line 181). -/
noncomputable def empiricalSecondMoment {n : ℕ} {ι : Type*} [Fintype ι]
    (D : RolloutDataset n ι) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) : LiftedSegmentSpace L N →ₗ[ℝ] LiftedSegmentSpace L N :=
  (Fintype.card ι : ℝ)⁻¹ • ((liftedHankelMap D ψ L) ∘ₗ (liftedHankelMap D ψ L).adjoint)

/-- Unfolding lemma for `empiricalSecondMoment`. -/
theorem empiricalSecondMoment_def {n : ℕ} {ι : Type*} [Fintype ι]
    (D : RolloutDataset n ι) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) :
    empiricalSecondMoment D ψ L =
      (Fintype.card ι : ℝ)⁻¹ •
        ((liftedHankelMap D ψ L) ∘ₗ (liftedHankelMap D ψ L).adjoint) :=
  (rfl)

@[simp, grind =]
theorem empiricalSecondMoment_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (D : RolloutDataset n ι) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (v : LiftedSegmentSpace L N) :
    empiricalSecondMoment D ψ L v =
      (Fintype.card ι : ℝ)⁻¹ •
        ∑ s : ι, segmentOuterProduct (stackedSegment ψ L (D.segment s) 0) v := by
  rw [empiricalSecondMoment_def, LinearMap.smul_apply, liftedHankelMap_comp_adjoint]

/-- The empirical segment second-moment operator is symmetric. -/
theorem isSymmetric_empiricalSecondMoment {n : ℕ} {ι : Type*} [Fintype ι]
    (D : RolloutDataset n ι) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) :
    (empiricalSecondMoment D ψ L).IsSymmetric :=
  (liftedHankelMap D ψ L).isSymmetric_self_comp_adjoint.smul (by simp)

/-- The empirical segment second-moment operator is positive semidefinite. -/
theorem inner_empiricalSecondMoment_self_nonneg {n : ℕ} {ι : Type*} [Fintype ι]
    (D : RolloutDataset n ι) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (v : LiftedSegmentSpace L N) :
    0 ≤ ⟪empiricalSecondMoment D ψ L v, v⟫_ℝ := by
  simp only [empiricalSecondMoment_apply, real_inner_smul_left, sum_inner,
    inner_segmentOuterProduct_self]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- On bounded continuous scalar observables, `stochasticKoopman sys` coincides with the canonical
stochastic Koopman operator `MeasureTheory.stochasticKoopman` induced by the transition family
`fun ξ x ↦ sys.step x ξ` and disturbance law `sys.noiseLaw`
(Eq. `\label{eq:stoch_koopman_def}`). -/
theorem stochasticKoopman_eq_measureTheory_stochasticKoopman {n : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))] (sys : NonlinearStochasticSystem n Ξ)
    [MeasureTheory.IsProbabilityMeasure sys.noiseLaw]
    (hf_cont : ∀ ξ, Continuous (fun x ↦ sys.step x ξ))
    (hf_meas : ∀ x, Measurable (fun ξ ↦ sys.step x ξ))
    (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stochasticKoopman sys φ x =
      MeasureTheory.stochasticKoopman sys.noiseLaw (fun ξ x ↦ sys.step x ξ)
        hf_cont hf_meas φ x := by
  rw [stochasticKoopman_apply, MeasureTheory.stochasticKoopman_apply]

/-- Under componentwise second-moment integrability, the population segment second-moment
operator $\mathcal{M}_L := \mathbb{E}[\mathbf{Z}_t \mathbf{Z}_t^\top]$ agrees with the
coordinate-free Bochner integral $\int \mathbf{Z}(\omega)\mathbf{Z}(\omega)^\top v \, d\mu(\omega)$
(Assumption 1). -/
theorem populationSecondMoment_eq_integral_segmentOuterProduct {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (Z : Ω → LiftedSegmentSpace L N)
    (hZ : ∀ p q : Fin L × Fin N, MeasureTheory.Integrable (fun ω ↦ Z ω p * Z ω q) μ)
    (v : LiftedSegmentSpace L N) :
    populationSecondMoment μ Z v = ∫ ω, segmentOuterProduct (Z ω) v ∂μ := by
  have hexpr : (fun ω ↦ segmentOuterProduct (Z ω) v) =
      fun ω ↦ ∑ p : Fin L × Fin N, (⟪Z ω, v⟫_ℝ * Z ω p) • EuclideanSpace.single p (1 : ℝ) := by
    ext ω q
    simp [segmentOuterProduct_apply, Pi.single_apply]
  have hint_comp : ∀ p : Fin L × Fin N,
      MeasureTheory.Integrable (fun ω ↦ ⟪Z ω, v⟫_ℝ * Z ω p) μ := by
    intro p
    have hsum : MeasureTheory.Integrable
        (fun ω ↦ ∑ q : Fin L × Fin N, v q * (Z ω p * Z ω q)) μ :=
      MeasureTheory.integrable_finsetSum _ fun q _ ↦ (hZ p q).const_mul (v q)
    refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hexpr, MeasureTheory.integral_finsetSum _ fun p _ ↦ (hint_comp p).smul_const _]
  ext p
  simp [populationSecondMoment_apply_eq_integral μ Z hZ v p, integral_smul_const, Pi.single_apply]

/-- For an exogenous disturbance $\xi$ independent of the current state $X$ with law $\nu$, the
expectation $\mathbb{E}[\varphi(f(X, \xi))]$ along one step of $x_{t+1} = f(x_t, \xi_t)$ equals
$\mathbb{E}[(\mathcal{K}\varphi)(X)]$. -/
theorem integral_step_eq_integral_stochasticKoopman {n : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    {μ : MeasureTheory.Measure Ω}
    (sys : NonlinearStochasticSystem n Ξ) [MeasureTheory.IsProbabilityMeasure sys.noiseLaw]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {ξ : Ω → Ξ}
    (hX : AEMeasurable X μ) (hξ : AEMeasurable ξ μ)
    (hind : ProbabilityTheory.IndepFun X ξ μ)
    (hξ_law : MeasureTheory.Measure.map ξ μ = sys.noiseLaw)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hint : MeasureTheory.Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × Ξ ↦ φ (sys.step p.1 p.2))
      ((MeasureTheory.Measure.map X μ).prod sys.noiseLaw)) :
    ∫ ω, φ (sys.step (X ω) (ξ ω)) ∂μ = ∫ ω, stochasticKoopman sys φ (X ω) ∂μ := by
  have : MeasureTheory.IsFiniteMeasure μ := ⟨by
    rw [← Set.preimage_univ,
      ← MeasureTheory.Measure.map_apply_of_aemeasurable hξ MeasurableSet.univ,
      hξ_law, MeasureTheory.measure_univ]
    exact ENNReal.one_lt_top⟩
  have hprod : MeasureTheory.Measure.map (fun ω ↦ (X ω, ξ ω)) μ =
      (MeasureTheory.Measure.map X μ).prod sys.noiseLaw := by
    rw [← hξ_law]
    exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hX hξ).mp hind
  have hint_pair : MeasureTheory.Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × Ξ ↦ φ (sys.step p.1 p.2))
      (MeasureTheory.Measure.map (fun ω ↦ (X ω, ξ ω)) μ) := by
    rwa [hprod]
  have h1 : ∫ ω, φ (sys.step (X ω) (ξ ω)) ∂μ =
      ∫ p : EuclideanSpace ℝ (Fin n) × Ξ, φ (sys.step p.1 p.2)
        ∂((MeasureTheory.Measure.map X μ).prod sys.noiseLaw) := by
    rw [← hprod, ← MeasureTheory.integral_map (hX.prodMk hξ) hint_pair.aestronglyMeasurable]
  have h2 : ∫ p : EuclideanSpace ℝ (Fin n) × Ξ, φ (sys.step p.1 p.2)
        ∂((MeasureTheory.Measure.map X μ).prod sys.noiseLaw) =
      ∫ x, stochasticKoopman sys φ x ∂(MeasureTheory.Measure.map X μ) := by
    rw [MeasureTheory.integral_prod _ hint, stochasticKoopman_def]
  have h3 : ∫ x, stochasticKoopman sys φ x ∂(MeasureTheory.Measure.map X μ) =
      ∫ ω, stochasticKoopman sys φ (X ω) ∂μ := by
    rw [stochasticKoopman_def]
    exact MeasureTheory.integral_map hX hint.integral_prod_left.aestronglyMeasurable
  rw [h1, h2, h3]

end SecondMoment

/-! ### 2. Empirical and Dominant Lifted Finite-Horizon Behaviors (Definition 1 & Eq. 7) -/

section EmpiricalBehavior

variable {n N : ℕ} {ι : Type*} [Fintype ι]

/-- **Definition 1 (Empirical lifted finite-horizon behavior)**:
$\mathcal{B}_L(\mathcal{D}; \psi) := \mathrm{Im}(H_L(\mathcal{D}; \psi)) \subset \mathbb{R}^{NL}$,
the column space of the multi-rollout lifted Hankel operator over horizon $L$. -/
noncomputable def empiricalBehavior (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    Submodule ℝ (LiftedSegmentSpace L N) :=
  LinearMap.range (liftedHankelMap D ψ L)

/-- Unfolding lemma for `empiricalBehavior`. -/
theorem empiricalBehavior_def (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    empiricalBehavior D ψ L = LinearMap.range (liftedHankelMap D ψ L) :=
  (rfl)

/-- The empirical lifted finite-horizon behavior is the span of the sampled length-$L$ lifted
trajectory segments. -/
theorem empiricalBehavior_eq_span_segments (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    empiricalBehavior D ψ L =
      Submodule.span ℝ (Set.range fun s : ι ↦ stackedSegment ψ L (D.segment s) 0) :=
  range_liftedHankelMap D ψ L

@[simp, grind =]
theorem mem_empiricalBehavior_iff (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ)
    (v : LiftedSegmentSpace L N) :
    v ∈ empiricalBehavior D ψ L ↔ ∃ w : EuclideanSpace ℝ ι, liftedHankelMap D ψ L w = v :=
  Iff.rfl

/-- Every sampled lifted segment in $\mathcal{D}$ belongs to the empirical behavior
$\mathcal{B}_L(\mathcal{D}; \psi)$. -/
theorem stackedSegment_mem_empiricalBehavior (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ) (s : ι) :
    stackedSegment ψ L (D.segment s) 0 ∈ empiricalBehavior D ψ L := by
  rw [empiricalBehavior_eq_span_segments]
  exact Submodule.subset_span ⟨s, rfl⟩

end EmpiricalBehavior

section DominantBehavior

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The dominant $r$-dimensional left singular subspace of a linear operator $H : E \to F$:
`⊥` when $r = 0$, `⊤` when $\dim F \le r$, and the left singular subspace
`H.leftSingularSubspace (Set.Ici (H.singularValues (r - 1) ^ 2))` spanned by the leading $r$
left singular directions when $0 < r < \dim F$. -/
noncomputable def dominantLeftSingularSubspace (H : E →ₗ[ℝ] F) (r : ℕ) : Submodule ℝ F :=
  if r = 0 then ⊥
  else if Module.finrank ℝ F ≤ r then ⊤
  else H.leftSingularSubspace (Set.Ici (H.singularValues (r - 1) ^ 2))

/-- Unfolding lemma for `dominantLeftSingularSubspace`. -/
theorem dominantLeftSingularSubspace_def (H : E →ₗ[ℝ] F) (r : ℕ) :
    dominantLeftSingularSubspace H r =
      if r = 0 then ⊥
      else if Module.finrank ℝ F ≤ r then ⊤
      else H.leftSingularSubspace (Set.Ici (H.singularValues (r - 1) ^ 2)) :=
  (rfl)

@[simp, grind =]
theorem dominantLeftSingularSubspace_zero (H : E →ₗ[ℝ] F) :
    dominantLeftSingularSubspace H 0 = ⊥ := by
  simp [dominantLeftSingularSubspace]

/-- When $r \ge \dim F$ and $r \ne 0$, the dominant left singular subspace is the entire codomain
`⊤`. -/
theorem dominantLeftSingularSubspace_of_finrank_le (H : E →ₗ[ℝ] F) {r : ℕ}
    (hr0 : r ≠ 0) (hr : Module.finrank ℝ F ≤ r) :
    dominantLeftSingularSubspace H r = ⊤ := by
  simp [dominantLeftSingularSubspace, hr0, hr]

/-- For $0 < r < \dim F$, `dominantLeftSingularSubspace H r` is the left singular subspace of $H$
associated with squared singular values in $[\sigma_{r-1}(H)^2, \infty)$. -/
theorem dominantLeftSingularSubspace_pos_of_lt (H : E →ₗ[ℝ] F) {r : ℕ}
    (hr0 : 0 < r) (hr : r < Module.finrank ℝ F) :
    dominantLeftSingularSubspace H r =
      H.leftSingularSubspace (Set.Ici (H.singularValues (r - 1) ^ 2)) := by
  simp [dominantLeftSingularSubspace, hr0.ne', not_le.mpr hr]

/-- On finite-dimensional Euclidean spaces, `dominantLeftSingularSubspace H r` agrees with the
canonical Grassmannian top-$r$ left singular submodule
`TauCeti.finiteGrassmannian.topLeftSingularSubmodule H r` whenever $r \le N$. -/
theorem dominantLeftSingularSubspace_eq_topLeftSingularSubmodule {T N r : ℕ}
    (H : EuclideanSpace ℝ (Fin T) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (hr : r ≤ N) :
    dominantLeftSingularSubspace H r =
      TauCeti.finiteGrassmannian.topLeftSingularSubmodule H r := by
  rw [dominantLeftSingularSubspace_def, TauCeti.finiteGrassmannian.topLeftSingularSubmodule_def,
    finrank_euclideanSpace_fin]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rcases eq_or_lt_of_le hr with rfl | hlt
    · simp [hr0]
    · simp [hr0, not_le.mpr hlt, ne_of_lt hlt]

/-- Strict singular-value separation at truncation rank $r$: $r \le \dim F$ and, whenever
$0 < r < \dim F$, the $r$-th singular value $\sigma_{r-1}(H)$ is strictly larger than the
$(r+1)$-st singular value $\sigma_r(H)$ (in 0-indexed Mathlib numbering). -/
def HasDominantSingularGap (H : E →ₗ[ℝ] F) (r : ℕ) : Prop :=
  r ≤ Module.finrank ℝ F ∧
    (0 < r → r < Module.finrank ℝ F → H.singularValues r < H.singularValues (r - 1))

/-- Unfolding lemma for `HasDominantSingularGap`. -/
theorem hasDominantSingularGap_def (H : E →ₗ[ℝ] F) (r : ℕ) :
    HasDominantSingularGap H r ↔
      r ≤ Module.finrank ℝ F ∧
        (0 < r → r < Module.finrank ℝ F → H.singularValues r < H.singularValues (r - 1)) :=
  Iff.rfl

@[simp, grind =]
theorem hasDominantSingularGap_iff (H : E →ₗ[ℝ] F) (r : ℕ) :
    HasDominantSingularGap H r ↔
      r ≤ Module.finrank ℝ F ∧
        (0 < r → r < Module.finrank ℝ F → H.singularValues r < H.singularValues (r - 1)) :=
  Iff.rfl

/-- Under a strict singular-value gap at rank $r$, the dominant left singular subspace of $H$ has
dimension exactly $r$. -/
theorem finrank_dominantLeftSingularSubspace {H : E →ₗ[ℝ] F} {r : ℕ}
    (hgap : HasDominantSingularGap H r) :
    Module.finrank ℝ (dominantLeftSingularSubspace H r) = r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rcases le_or_gt (Module.finrank ℝ F) r with hle | hlt
    · have heq : r = Module.finrank ℝ F := le_antisymm hgap.1 hle
      rw [dominantLeftSingularSubspace_of_finrank_le H hr0 hle, finrank_top, heq]
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      have hstrict : H.singularValues r < H.singularValues (r - 1) := hgap.2 hrpos hlt
      rw [dominantLeftSingularSubspace_pos_of_lt H hrpos hlt,
        LinearMap.leftSingularSubspace_eq_pointSpectralSubspace,
        H.isSymmetric_self_comp_adjoint.finrank_pointSpectralSubspace rfl]
      have hset :
          {i : Fin (Module.finrank ℝ F) |
            H.isSymmetric_self_comp_adjoint.eigenvalues rfl i ∈
              Set.Ici (H.singularValues (r - 1) ^ 2)} =
          Finset.filter (fun i : Fin (Module.finrank ℝ F) ↦ i.1 < r) Finset.univ := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_Ici, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and]
        rw [← H.sq_singularValues_eq_eigenvalues_self_comp_adjoint rfl i.2]
        constructor
        · intro hsq
          by_contra hge
          have hri : r ≤ i.1 := not_lt.mp hge
          have hle_sv : H.singularValues i.1 ≤ H.singularValues r :=
            H.singularValues_antitone hri
          have hlt_sv : H.singularValues i.1 < H.singularValues (r - 1) :=
            hle_sv.trans_lt hstrict
          have hlt_sq : H.singularValues i.1 ^ 2 < H.singularValues (r - 1) ^ 2 :=
            sq_lt_sq.mpr (by
              rw [abs_of_nonneg (H.singularValues_nonneg _),
                abs_of_nonneg (H.singularValues_nonneg _)]
              exact hlt_sv)
          exact not_le_of_gt hlt_sq hsq
        · intro hir
          have hle_idx : (i : ℕ) ≤ r - 1 := Nat.le_sub_one_of_lt hir
          exact H.sq_singularValues_antitone hle_idx
      rw [hset, Set.ncard_coe_finset]
      have hbij :
          Finset.card (Finset.filter (fun i : Fin (Module.finrank ℝ F) ↦ i.1 < r) Finset.univ) =
            Finset.card (Finset.range r) := by
        refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi
          exact Finset.mem_range.mpr hi.2
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨⟨k, hk.trans hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      rw [hbij, Finset.card_range]

/-- For a symmetric positive-semidefinite operator `M : F →ₗ[ℝ] F` and `0 < r < dim F`, the
dominant `r`-dimensional left singular subspace coincides with the leading eigenspace of `M`
associated with eigenvalues `≥ λ_{r-1}(M)` (Section II, line 181 & Corollary 1). -/
theorem dominantLeftSingularSubspace_eq_leadingEigenspace_of_psd
    {M : F →ₗ[ℝ] F} (hM : M.IsSymmetric) (hpsd : ∀ v : F, 0 ≤ ⟪M v, v⟫_ℝ)
    {r : ℕ} (hr0 : 0 < r) (hr : r < Module.finrank ℝ F) :
    dominantLeftSingularSubspace M r =
      Module.End.pointSpectralSubspace M
        (Set.Ici (hM.eigenvalues rfl ⟨r - 1, Nat.sub_lt_of_lt hr⟩)) := by
  have hnonneg : ∀ i : Fin (Module.finrank ℝ F), 0 ≤ hM.eigenvalues rfl i := by
    intro i
    have hv := hM.apply_eigenvectorBasis rfl i
    have hnorm : ‖(hM.eigenvectorBasis rfl i : F)‖ = 1 :=
      (hM.eigenvectorBasis rfl).orthonormal.1 i
    have hge := hpsd (hM.eigenvectorBasis rfl i)
    rw [hv, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one] at hge
    exact hge
  have hanti : Antitone (fun i : Fin (Module.finrank ℝ F) ↦ hM.eigenvalues rfl i ^ 2) := by
    intro i j hij
    exact pow_le_pow_left₀ (hnonneg j) (hM.eigenvalues_antitone rfl hij) 2
  have heig_sq : ∀ i : Fin (Module.finrank ℝ F),
      (M ∘ₗ M.adjoint) (hM.eigenvectorBasis rfl i) =
        (hM.eigenvalues rfl i ^ 2 : ℝ) • hM.eigenvectorBasis rfl i := by
    intro i
    rw [LinearMap.comp_apply, hM.adjoint_eq, hM.apply_eigenvectorBasis rfl i, map_smul,
      hM.apply_eigenvectorBasis rfl i, smul_smul, sq]
    simp
  have hsvd_sq : ∀ i : Fin (Module.finrank ℝ F),
      M.singularValues i.1 ^ 2 = hM.eigenvalues rfl i ^ 2 := by
    intro i
    rw [M.sq_singularValues_eq_eigenvalues_self_comp_adjoint rfl i.2]
    exact congrFun (M.isSymmetric_self_comp_adjoint.eigenvalues_eq_of_eigenbasis rfl
      (hM.eigenvectorBasis rfl) hanti heig_sq) i
  have hMsq : M ∘ₗ M.adjoint = M ∘ₗ M := by rw [hM.adjoint_eq]
  rw [dominantLeftSingularSubspace_pos_of_lt M hr0 hr,
    LinearMap.leftSingularSubspace_eq_pointSpectralSubspace,
    M.isSymmetric_self_comp_adjoint.pointSpectralSubspace_eq_eigenvectorSpan rfl,
    hM.pointSpectralSubspace_eq_eigenvectorSpan rfl]
  have hidx_lt : r - 1 < Module.finrank ℝ F := Nat.sub_lt_of_lt hr
  have hsv_r : M.singularValues (r - 1) ^ 2 = hM.eigenvalues rfl ⟨r - 1, hidx_lt⟩ ^ 2 :=
    hsvd_sq ⟨r - 1, hidx_lt⟩
  rw [hsv_r]
  have hspan_eq :
      M.isSymmetric_self_comp_adjoint.eigenvectorSpan rfl
        {i | M.isSymmetric_self_comp_adjoint.eigenvalues rfl i ∈
          Set.Ici (hM.eigenvalues rfl ⟨r - 1, hidx_lt⟩ ^ 2)} =
      hM.eigenvectorSpan rfl
        {i | hM.eigenvalues rfl i ∈ Set.Ici (hM.eigenvalues rfl ⟨r - 1, hidx_lt⟩)} := by
    rw [← M.isSymmetric_self_comp_adjoint.pointSpectralSubspace_eq_eigenvectorSpan rfl,
      ← hM.pointSpectralSubspace_eq_eigenvectorSpan rfl]
    refine le_antisymm ?_ ?_
    · rw [Module.End.pointSpectralSubspace_le_iff]
      intro μ hμ
      rw [Set.mem_Ici] at hμ
      intro v hv
      rw [Module.End.mem_eigenspace_iff] at hv
      have hdecomp := (hM.eigenvectorBasis rfl).sum_repr v
      rw [← hdecomp]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : hM.eigenvalues rfl ⟨r - 1, hidx_lt⟩ ≤ hM.eigenvalues rfl i
      · exact Submodule.smul_mem _ _
          (Module.End.eigenspace_le_pointSpectralSubspace hi
            (Module.End.mem_eigenspace_iff.mpr (hM.apply_eigenvectorBasis rfl i)))
      · have hlt : hM.eigenvalues rfl i < hM.eigenvalues rfl ⟨r - 1, hidx_lt⟩ := not_le.mp hi
        have hlt_sq : hM.eigenvalues rfl i ^ 2 < hM.eigenvalues rfl ⟨r - 1, hidx_lt⟩ ^ 2 :=
          sq_lt_sq.mpr (by
            rw [abs_of_nonneg (hnonneg i), abs_of_nonneg (hnonneg _)]
            exact hlt)
        have hcoeff0 : (hM.eigenvectorBasis rfl).repr v i = 0 := by
          have h1 : ⟪(M ∘ₗ M.adjoint) v, hM.eigenvectorBasis rfl i⟫_ℝ =
              μ * ⟪v, hM.eigenvectorBasis rfl i⟫_ℝ := by
            rw [hv, real_inner_smul_left]
            simp
          have h2 : ⟪(M ∘ₗ M.adjoint) v, hM.eigenvectorBasis rfl i⟫_ℝ =
              hM.eigenvalues rfl i ^ 2 * ⟪v, hM.eigenvectorBasis rfl i⟫_ℝ := by
            rw [M.isSymmetric_self_comp_adjoint v _, heig_sq i, real_inner_smul_right]
          have hne : hM.eigenvalues rfl i ^ 2 ≠ μ := ne_of_lt (hlt_sq.trans_le hμ)
          have hinner0 : ⟪v, hM.eigenvectorBasis rfl i⟫_ℝ = 0 := by
            by_contra hnz
            exact hne (mul_right_cancel₀ hnz (h2.symm.trans h1))
          rw [OrthonormalBasis.repr_apply_apply, real_inner_comm]
          exact hinner0
        rw [hcoeff0, zero_smul]
        exact Submodule.zero_mem _
    · rw [Module.End.pointSpectralSubspace_le_iff]
      intro μ hμ
      rw [Set.mem_Ici] at hμ
      intro v hv
      rw [Module.End.mem_eigenspace_iff] at hv
      have hμ_sq : μ ^ 2 ∈ Set.Ici (hM.eigenvalues rfl ⟨r - 1, hidx_lt⟩ ^ 2) := by
        exact pow_le_pow_left₀ (hnonneg _) hμ 2
      refine Module.End.eigenspace_le_pointSpectralSubspace hμ_sq ?_
      rw [Module.End.mem_eigenspace_iff, hMsq, LinearMap.comp_apply, hv, map_smul, hv, smul_smul,
        sq]
      simp
  exact hspan_eq

/-- Positive scalar rescaling of a linear operator preserves its dominant left singular subspace. -/
theorem dominantLeftSingularSubspace_pos_smul (H : E →ₗ[ℝ] F) {c : ℝ} (hc : 0 < c) (r : ℕ) :
    dominantLeftSingularSubspace (c • H) r = dominantLeftSingularSubspace H r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rcases le_or_gt (Module.finrank ℝ F) r with hle | hlt
    · rw [dominantLeftSingularSubspace_of_finrank_le _ hr0 hle,
        dominantLeftSingularSubspace_of_finrank_le _ hr0 hle]
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      rw [dominantLeftSingularSubspace_pos_of_lt _ hrpos hlt,
        dominantLeftSingularSubspace_pos_of_lt _ hrpos hlt,
        LinearMap.leftSingularSubspace_eq_pointSpectralSubspace,
        LinearMap.leftSingularSubspace_eq_pointSpectralSubspace]
      have hadj : LinearMap.adjoint (c • H) = c • LinearMap.adjoint H := by
        rw [LinearEquiv.map_smulₛₗ]
        simp
      have hGram : (c • H) ∘ₗ (c • H).adjoint = (c ^ 2 : ℝ) • (H ∘ₗ H.adjoint) := by
        ext v
        simp [hadj, smul_smul, sq]
      have hsv : (c • H).singularValues (r - 1) = c * H.singularValues (r - 1) := by
        have h := LinearMap.singularValues_smul c H
        have h' := congrFun (congrArg DFunLike.coe h) (r - 1)
        simp [Real.norm_of_nonneg hc.le] at h' ⊢
      rw [hGram, hsv, mul_pow]
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
      refine le_antisymm ?_ ?_ <;> rw [Module.End.pointSpectralSubspace_le_iff] <;>
        intro μ hμ v hv <;> rw [Module.End.mem_eigenspace_iff] at hv
      · rw [Set.mem_Ici] at hμ
        have hdiv : H.singularValues (r - 1) ^ 2 ≤ μ / c ^ 2 :=
          (le_div_iff₀' hc2).mpr hμ
        refine Module.End.eigenspace_le_pointSpectralSubspace hdiv ?_
        rw [Module.End.mem_eigenspace_iff]
        have hmul : (c ^ 2 : ℝ) • (H ∘ₗ H.adjoint) v = (c ^ 2 : ℝ) • ((μ / c ^ 2) • v) := by
          rw [smul_smul, mul_div_cancel₀ _ hc2.ne']
          simpa using hv
        simpa using smul_right_injective F hc2.ne' hmul
      · rw [Set.mem_Ici] at hμ
        have hmul : c ^ 2 * H.singularValues (r - 1) ^ 2 ≤ c ^ 2 * μ :=
          mul_le_mul_of_nonneg_left hμ hc2.le
        refine Module.End.eigenspace_le_pointSpectralSubspace hmul ?_
        rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, hv, smul_smul]
        simp

/-- The practical dominant $r$-dimensional lifted behavior
$\mathcal{B}_{L,r}(\mathcal{D}; \psi) := \mathrm{Im}(\widehat{U}_r) \subset \mathbb{R}^{NL}$,
defined as the dominant $r$-dimensional left singular subspace of the multi-rollout lifted Hankel
operator $H_L(\mathcal{D}; \psi)$ (Eq. `\label{eq:dominant_behavior_subspace}`). -/
noncomputable def dominantBehavior {n N : ℕ} {ι : Type*} [Fintype ι]
    (D : RolloutDataset n ι) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L r : ℕ) : Submodule ℝ (LiftedSegmentSpace L N) :=
  dominantLeftSingularSubspace (liftedHankelMap D ψ L) r

/-- Unfolding lemma for `dominantBehavior`. -/
theorem dominantBehavior_def {n N : ℕ} {ι : Type*} [Fintype ι]
    (D : RolloutDataset n ι) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L r : ℕ) :
    dominantBehavior D ψ L r = dominantLeftSingularSubspace (liftedHankelMap D ψ L) r :=
  (rfl)

@[simp, grind =]
theorem dominantBehavior_zero {n N : ℕ} {ι : Type*} [Fintype ι]
    (D : RolloutDataset n ι) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) :
    dominantBehavior D ψ L 0 = ⊥ :=
  dominantLeftSingularSubspace_zero _

/-- For $0 < r < L N$, `dominantBehavior D ψ L r` is the left singular subspace of
`liftedHankelMap D ψ L` selected by $[\sigma_{r-1}^2, \infty)$. -/
theorem dominantBehavior_pos_of_lt {n N : ℕ} {ι : Type*} [Fintype ι]
    (D : RolloutDataset n ι) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) {r : ℕ} (hr0 : 0 < r) (hr : r < L * N) :
    dominantBehavior D ψ L r =
      (liftedHankelMap D ψ L).leftSingularSubspace
        (Set.Ici ((liftedHankelMap D ψ L).singularValues (r - 1) ^ 2)) := by
  refine dominantLeftSingularSubspace_pos_of_lt (liftedHankelMap D ψ L) hr0 ?_
  rwa [finrank_liftedSegmentSpace]

/-- Under a strict singular-value gap at rank $r$, the practical dominant behavior
$\mathcal{B}_{L,r}(\mathcal{D}; \psi)$ has dimension $r$. -/
theorem finrank_dominantBehavior {n N : ℕ} {ι : Type*} [Fintype ι]
    (D : RolloutDataset n ι) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) {r : ℕ} (hgap : HasDominantSingularGap (liftedHankelMap D ψ L) r) :
    Module.finrank ℝ (dominantBehavior D ψ L r) = r :=
  finrank_dominantLeftSingularSubspace hgap

/-- For any nonempty dataset $\mathcal{D}$, the practical dominant behavior
$\mathcal{B}_{L,r}(\mathcal{D}; \psi)$ coincides with the leading eigenspace (equivalently,
dominant left singular subspace) of the empirical segment second-moment operator
$\widehat{\mathcal{M}}_L(\mathcal{D}; \psi) = \tau^{-1} H_L H_L^\top$
(Section II, line 181). -/
theorem dominantBehavior_eq_dominantLeftSingularSubspace_empiricalSecondMoment
    {n N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : RolloutDataset n ι) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L r : ℕ) :
    dominantBehavior D ψ L r =
      dominantLeftSingularSubspace (empiricalSecondMoment D ψ L) r := by
  rw [empiricalSecondMoment_def]
  have hc : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [dominantLeftSingularSubspace_pos_smul _ hc]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rcases le_or_gt (Module.finrank ℝ (LiftedSegmentSpace L N)) r with hle | hlt
    · rw [dominantBehavior_def, dominantLeftSingularSubspace_of_finrank_le _ hr0 hle,
        dominantLeftSingularSubspace_of_finrank_le _ hr0 hle]
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      let H := liftedHankelMap D ψ L
      have hG_symm : (H ∘ₗ H.adjoint).IsSymmetric := H.isSymmetric_self_comp_adjoint
      have hG_psd : ∀ v, 0 ≤ ⟪(H ∘ₗ H.adjoint) v, v⟫_ℝ := fun v ↦ by
        rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
        exact sq_nonneg _
      rw [dominantLeftSingularSubspace_eq_leadingEigenspace_of_psd hG_symm hG_psd hrpos hlt,
        dominantBehavior_def, dominantLeftSingularSubspace_pos_of_lt H hrpos hlt,
        LinearMap.leftSingularSubspace_eq_pointSpectralSubspace]
      have hidx : r - 1 < Module.finrank ℝ (LiftedSegmentSpace L N) := Nat.sub_lt_of_lt hlt
      rw [← H.sq_singularValues_eq_eigenvalues_self_comp_adjoint rfl hidx]

/-! ### 3. Deterministic Energy-Threshold Rank Selection -/

/-- Cumulative squared singular value energy $\sum_{i=0}^{r-1} \sigma_i(H)^2$ up to rank $r$. -/
noncomputable def cumulativeSingularEnergy (H : E →ₗ[ℝ] F) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range r, H.singularValues i ^ 2

/-- Unfolding lemma for `cumulativeSingularEnergy`. -/
theorem cumulativeSingularEnergy_def (H : E →ₗ[ℝ] F) (r : ℕ) :
    cumulativeSingularEnergy H r = ∑ i ∈ Finset.range r, H.singularValues i ^ 2 :=
  (rfl)

@[simp, grind =]
theorem cumulativeSingularEnergy_zero (H : E →ₗ[ℝ] F) :
    cumulativeSingularEnergy H 0 = 0 := by
  simp [cumulativeSingularEnergy]

/-- Total squared singular value energy $\sum_{i=0}^{\dim F - 1} \sigma_i(H)^2$ of $H$. -/
noncomputable def totalSingularEnergy (H : E →ₗ[ℝ] F) : ℝ :=
  ∑ i ∈ Finset.range (Module.finrank ℝ F), H.singularValues i ^ 2

/-- Unfolding lemma for `totalSingularEnergy`. -/
theorem totalSingularEnergy_def (H : E →ₗ[ℝ] F) :
    totalSingularEnergy H = ∑ i ∈ Finset.range (Module.finrank ℝ F), H.singularValues i ^ 2 :=
  (rfl)

@[simp, grind =]
theorem cumulativeSingularEnergy_finrank (H : E →ₗ[ℝ] F) :
    cumulativeSingularEnergy H (Module.finrank ℝ F) = totalSingularEnergy H :=
  (rfl)

/-- Deterministic energy-threshold rank selection $r_\rho(H)$: the smallest rank
$r \in \{0, \dots, \dim F\}$ whose cumulative singular energy reaches a fraction $\rho$ of the
total singular energy (defaulting to $\dim F$ if $\rho > 1$; Definition 2, line 244). -/
noncomputable def energyThresholdRank (H : E →ₗ[ℝ] F) (ρ : ℝ) : ℕ :=
  ((Finset.range (Module.finrank ℝ F + 1)).filter fun r ↦
    ρ * totalSingularEnergy H ≤ cumulativeSingularEnergy H r).min.getD (Module.finrank ℝ F)

/-- Unfolding lemma for `energyThresholdRank`. -/
theorem energyThresholdRank_def (H : E →ₗ[ℝ] F) (ρ : ℝ) :
    energyThresholdRank H ρ =
      ((Finset.range (Module.finrank ℝ F + 1)).filter fun r ↦
        ρ * totalSingularEnergy H ≤ cumulativeSingularEnergy H r).min.getD
          (Module.finrank ℝ F) :=
  (rfl)

/-- The energy-threshold rank never exceeds the target space dimension $\dim F$. -/
theorem energyThresholdRank_le_finrank (H : E →ₗ[ℝ] F) (ρ : ℝ) :
    energyThresholdRank H ρ ≤ Module.finrank ℝ F := by
  rw [energyThresholdRank_def]
  set S := (Finset.range (Module.finrank ℝ F + 1)).filter fun r ↦
    ρ * totalSingularEnergy H ≤ cumulativeSingularEnergy H r
  rcases hmin : S.min with _ | a
  · simp [Option.getD]
  · have ha : a ∈ S := Finset.mem_of_min hmin
    rw [Finset.mem_filter, Finset.mem_range] at ha
    simpa [Option.getD] using Nat.le_of_lt_succ ha.1

/-- Two operators into spaces of the same dimension with identical singular value sequences have
the same deterministic energy-threshold rank $r_\rho$. -/
theorem energyThresholdRank_eq_of_finrank_eq_of_singularValues_eq
    {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {H₁ : E₁ →ₗ[ℝ] F₁} {H₂ : E₂ →ₗ[ℝ] F₂}
    (hF : Module.finrank ℝ F₁ = Module.finrank ℝ F₂)
    (hσ : H₁.singularValues = H₂.singularValues) (ρ : ℝ) :
    energyThresholdRank H₁ ρ = energyThresholdRank H₂ ρ := by
  have hcum : ∀ r, cumulativeSingularEnergy H₁ r = cumulativeSingularEnergy H₂ r := by
    intro r
    simp [cumulativeSingularEnergy, hσ]
  have htot : totalSingularEnergy H₁ = totalSingularEnergy H₂ := by
    simp [totalSingularEnergy, hF, hσ]
  simp [energyThresholdRank, hF, hcum, htot]

/-- Two operators with the same codomain and identical singular value sequences have the same
deterministic energy-threshold rank $r_\rho$. -/
theorem energyThresholdRank_eq_of_singularValues_eq
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₁ : E₁ →ₗ[ℝ] F} {H₂ : E₂ →ₗ[ℝ] F}
    (hσ : H₁.singularValues = H₂.singularValues) (ρ : ℝ) :
    energyThresholdRank H₁ ρ = energyThresholdRank H₂ ρ :=
  energyThresholdRank_eq_of_finrank_eq_of_singularValues_eq rfl hσ ρ

/-- The practical dominant lifted behavior $\mathcal{B}_{L, r_\rho(\mathcal{D})}(\mathcal{D}; \psi)$
selected by the deterministic energy threshold $\rho$. -/
noncomputable def energyThresholdBehavior {n N : ℕ} {ι : Type*} [Fintype ι]
    (D : RolloutDataset n ι) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (ρ : ℝ) : Submodule ℝ (LiftedSegmentSpace L N) :=
  dominantBehavior D ψ L (energyThresholdRank (liftedHankelMap D ψ L) ρ)

/-- Unfolding lemma for `energyThresholdBehavior`. -/
theorem energyThresholdBehavior_def {n N : ℕ} {ι : Type*} [Fintype ι]
    (D : RolloutDataset n ι) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (ρ : ℝ) :
    energyThresholdBehavior D ψ L ρ =
      dominantBehavior D ψ L (energyThresholdRank (liftedHankelMap D ψ L) ρ) :=
  (rfl)

end DominantBehavior

/-! ### 4. Koopman-Behavioral Distances (Definition 2) and Metric Properties -/

section KoopmanBehavioralDistance

variable {n₁ n₂ N : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- The full-space Koopman-behavioral distance at horizon $L$ (Definition 2,
Eq. `\label{eq:koopman_behavioral_distance}`):
$d_\star^{\mathrm{NL}}(\mathcal{D}_1, \mathcal{D}_2; L) :=
d_\star(\mathcal{B}_L(\mathcal{D}_1; \psi_1), \mathcal{B}_L(\mathcal{D}_2; \psi_2))$. -/
noncomputable def koopmanBehavioralDistance (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) : ℝ :=
  grassmannDistance kind (empiricalBehavior D₁ ψ₁ L) (empiricalBehavior D₂ ψ₂ L)

/-- Unfolding lemma for `koopmanBehavioralDistance`. -/
theorem koopmanBehavioralDistance_def (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) :
    koopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L =
      grassmannDistance kind (empiricalBehavior D₁ ψ₁ L) (empiricalBehavior D₂ ψ₂ L) :=
  (rfl)

/-- The practical rank-$r$ truncated Koopman-behavioral distance at horizon $L$ (Definition 2,
Eq. `\label{eq:truncated_koopman_behavioral_distance}`):
$d_{\star,r}^{\mathrm{NL}}(\mathcal{D}_1, \mathcal{D}_2; L) :=
d_\star(\mathcal{B}_{L,r}(\mathcal{D}_1; \psi_1), \mathcal{B}_{L,r}(\mathcal{D}_2; \psi_2))$. -/
noncomputable def truncatedKoopmanBehavioralDistance (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (L r : ℕ) : ℝ :=
  grassmannDistance kind (dominantBehavior D₁ ψ₁ L r) (dominantBehavior D₂ ψ₂ L r)

/-- Unfolding lemma for `truncatedKoopmanBehavioralDistance`. -/
theorem truncatedKoopmanBehavioralDistance_def (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (L r : ℕ) :
    truncatedKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L r =
      grassmannDistance kind (dominantBehavior D₁ ψ₁ L r) (dominantBehavior D₂ ψ₂ L r) :=
  (rfl)

/-- The deterministic energy-threshold Koopman-behavioral distance at horizon $L$ (Definition 2):
$d_{\star,\rho}^{\mathrm{NL}}(\mathcal{D}_1, \mathcal{D}_2; L) :=
d_\star(\mathcal{B}_{L,r_1}(\mathcal{D}_1; \psi_1), \mathcal{B}_{L,r_2}(\mathcal{D}_2; \psi_2))$
where $r_i = r_\rho(\mathcal{D}_i)$. -/
noncomputable def energyThresholdKoopmanBehavioralDistance (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (ρ : ℝ) : ℝ :=
  grassmannDistance kind (energyThresholdBehavior D₁ ψ₁ L ρ) (energyThresholdBehavior D₂ ψ₂ L ρ)

/-- Unfolding lemma for `energyThresholdKoopmanBehavioralDistance`. -/
theorem energyThresholdKoopmanBehavioralDistance_def (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (ρ : ℝ) :
    energyThresholdKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L ρ =
      grassmannDistance kind (energyThresholdBehavior D₁ ψ₁ L ρ)
        (energyThresholdBehavior D₂ ψ₂ L ρ) :=
  (rfl)

/-- The full-space Koopman-behavioral distance is nonnegative. -/
theorem koopmanBehavioralDistance_nonneg (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) :
    0 ≤ koopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L := by
  rw [koopmanBehavioralDistance_def]; exact grassmannDistance_nonneg kind _ _

/-- The full-space Koopman-behavioral distance from a dataset and lifting to itself is zero. -/
@[simp, grind =]
theorem koopmanBehavioralDistance_self (kind : GrassmannDistanceKind)
    (D : RolloutDataset n₁ ι₁) (ψ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) :
    koopmanBehavioralDistance kind D ψ D ψ L = 0 := by
  rw [koopmanBehavioralDistance_def, grassmannDistance_self]

/-- The full-space Koopman-behavioral distance is symmetric. -/
theorem koopmanBehavioralDistance_comm (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) :
    koopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L =
      koopmanBehavioralDistance kind D₂ ψ₂ D₁ ψ₁ L := by
  rw [koopmanBehavioralDistance_def, koopmanBehavioralDistance_def, grassmannDistance_comm]

/-- The full-space Koopman-behavioral distance vanishes if and only if the empirical lifted
finite-horizon behavior subspaces coincide. -/
@[simp, grind =]
theorem koopmanBehavioralDistance_eq_zero_iff (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) :
    koopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L = 0 ↔
      empiricalBehavior D₁ ψ₁ L = empiricalBehavior D₂ ψ₂ L := by
  rw [koopmanBehavioralDistance_def, grassmannDistance_eq_zero_iff]

/-- The rank-`r` truncated Koopman-behavioral distance is nonnegative. -/
theorem truncatedKoopmanBehavioralDistance_nonneg (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (L r : ℕ) :
    0 ≤ truncatedKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L r := by
  rw [truncatedKoopmanBehavioralDistance_def]; exact grassmannDistance_nonneg kind _ _

/-- The rank-`r` truncated Koopman-behavioral distance from a dataset and lifting to itself is
zero. -/
@[simp, grind =]
theorem truncatedKoopmanBehavioralDistance_self (kind : GrassmannDistanceKind)
    (D : RolloutDataset n₁ ι₁) (ψ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (L r : ℕ) :
    truncatedKoopmanBehavioralDistance kind D ψ D ψ L r = 0 := by
  rw [truncatedKoopmanBehavioralDistance_def, grassmannDistance_self]

/-- The rank-`r` truncated Koopman-behavioral distance is symmetric. -/
theorem truncatedKoopmanBehavioralDistance_comm (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (L r : ℕ) :
    truncatedKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L r =
      truncatedKoopmanBehavioralDistance kind D₂ ψ₂ D₁ ψ₁ L r := by
  rw [truncatedKoopmanBehavioralDistance_def, truncatedKoopmanBehavioralDistance_def,
    grassmannDistance_comm]

/-- The rank-`r` truncated Koopman-behavioral distance vanishes if and only if the dominant
`r`-dimensional behavior subspaces coincide. -/
@[simp, grind =]
theorem truncatedKoopmanBehavioralDistance_eq_zero_iff (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (L r : ℕ) :
    truncatedKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L r = 0 ↔
      dominantBehavior D₁ ψ₁ L r = dominantBehavior D₂ ψ₂ L r := by
  rw [truncatedKoopmanBehavioralDistance_def, grassmannDistance_eq_zero_iff]

/-- The deterministic energy-threshold Koopman-behavioral distance is nonnegative. -/
theorem energyThresholdKoopmanBehavioralDistance_nonneg (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (ρ : ℝ) :
    0 ≤ energyThresholdKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L ρ := by
  rw [energyThresholdKoopmanBehavioralDistance_def]; exact grassmannDistance_nonneg kind _ _

/-- The deterministic energy-threshold Koopman-behavioral distance from a dataset and lifting to
itself is zero. -/
@[simp, grind =]
theorem energyThresholdKoopmanBehavioralDistance_self (kind : GrassmannDistanceKind)
    (D : RolloutDataset n₁ ι₁) (ψ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (ρ : ℝ) :
    energyThresholdKoopmanBehavioralDistance kind D ψ D ψ L ρ = 0 := by
  rw [energyThresholdKoopmanBehavioralDistance_def, grassmannDistance_self]

/-- The deterministic energy-threshold Koopman-behavioral distance is symmetric. -/
theorem energyThresholdKoopmanBehavioralDistance_comm (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (ρ : ℝ) :
    energyThresholdKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L ρ =
      energyThresholdKoopmanBehavioralDistance kind D₂ ψ₂ D₁ ψ₁ L ρ := by
  rw [energyThresholdKoopmanBehavioralDistance_def, energyThresholdKoopmanBehavioralDistance_def,
    grassmannDistance_comm]

/-- The deterministic energy-threshold Koopman-behavioral distance vanishes if and only if the
energy-threshold dominant behavior subspaces coincide. -/
@[simp, grind =]
theorem energyThresholdKoopmanBehavioralDistance_eq_zero_iff (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (ρ : ℝ) :
    energyThresholdKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L ρ = 0 ↔
      energyThresholdBehavior D₁ ψ₁ L ρ = energyThresholdBehavior D₂ ψ₂ L ρ := by
  rw [energyThresholdKoopmanBehavioralDistance_def, grassmannDistance_eq_zero_iff]

end KoopmanBehavioralDistance

end Papers.arxiv_2609_06875
