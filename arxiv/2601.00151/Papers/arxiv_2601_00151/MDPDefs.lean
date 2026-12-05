module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2601_00151.Defs

/-!
# Stationary Regime MDP and Linear Function Approximation Definitions

Formalizes the auxiliary stationary regime Markov decision process (MDP), regular conditional
stage costs and transition kernels, Bellman operators, linear basis functions, $L^2(\pi)$
orthogonal projection, and TD(0) / linear Q-learning parameter recursions from
`arXiv:2601.00151v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_00151.statStageCost`, `Papers.arxiv_2601_00151.statTransKernel`,
  `Papers.arxiv_2601_00151.policyBellmanFun`, `Papers.arxiv_2601_00151.optQBellmanFun`,
  `Papers.arxiv_2601_00151.mdpPolicyValue`: stationary regime MDP regular conditional cost,
  transition kernel, Bellman operators, and infinite-horizon discounted policy value.
- `Papers.arxiv_2601_00151.featureVec`, `Papers.arxiv_2601_00151.featureSubspace`,
  `Papers.arxiv_2601_00151.featureProj`, `Papers.arxiv_2601_00151.featureGramMatrix`:
  linear basis evaluation, Gram matrix, $L^2$ linear independence, and orthogonal projection.
- `Papers.arxiv_2601_00151.tdZeroIter`, `Papers.arxiv_2601_00151.qLearningLinearIter`:
  TD(0) policy evaluation and linear Q-learning parameter updates.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Sections 1.2,
  2.2–2.4, and 3 (`\label{main_iter_0}`, `\label{q_iter_0}`, `\label{stat_model}`,
  `\label{appr_bell}`, `\label{appr_bell2}`, `\label{lin_ind}`, `\label{proj}`,
  `\label{main_iter}`, `\label{opt_iter}`).

## Formalization notes

None in this module; see `Papers/arxiv_2601_00151/README.md#formalization-notes` for downstream
statement notes.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

section StationaryMDPDefs

variable {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]

/-- Marginal of a joint stationary measure $\pi \in \mathcal{P}(S \times S \times \mathbb{R}
\times U)$ on the current state $S_0$ (second coordinate). -/
noncomputable def statStateMarginal (π : Measure (S × S × ℝ × U)) : Measure S :=
  π.map fun z ↦ z.2.1

theorem statStateMarginal_def (π : Measure (S × S × ℝ × U)) :
    statStateMarginal π = π.map fun z ↦ z.2.1 := by rfl

/-- Marginal of $\pi \in \mathcal{P}(S \times S \times \mathbb{R} \times U)$ on the next state
$S_1$ (first coordinate). -/
noncomputable def statNextStateMarginal (π : Measure (S × S × ℝ × U)) : Measure S :=
  π.map fun z ↦ z.1

theorem statNextStateMarginal_def (π : Measure (S × S × ℝ × U)) :
    statNextStateMarginal π = π.map fun z ↦ z.1 := by rfl

/-- Marginal of $\pi \in \mathcal{P}(S \times S \times \mathbb{R} \times U)$ on the current
state-action pair $(S_0, U_0)$. -/
noncomputable def statStateActionMarginal (π : Measure (S × S × ℝ × U)) : Measure (S × U) :=
  π.map fun z ↦ (z.2.1, z.2.2.2)

theorem statStateActionMarginal_def (π : Measure (S × S × ℝ × U)) :
    statStateActionMarginal π = π.map fun z ↦ (z.2.1, z.2.2.2) := by rfl

/-- Stationary regime MDP stage cost $c(s, u) := E^\pi[C \mid S = s, U = u]$ defined via the
regular conditional distribution `condDistrib` of $C$ given $(S, U)$. -/
noncomputable def statStageCost (π : Measure (S × S × ℝ × U)) [IsFiniteMeasure π]
    (s : S) (u : U) : ℝ :=
  ∫ r : ℝ, r ∂(condDistrib (fun z : S × S × ℝ × U ↦ z.2.2.1)
    (fun z : S × S × ℝ × U ↦ (z.2.1, z.2.2.2)) π (s, u))

theorem statStageCost_def (π : Measure (S × S × ℝ × U)) [IsFiniteMeasure π] (s : S) (u : U) :
    statStageCost π s u =
      ∫ r : ℝ, r ∂(condDistrib (fun z : S × S × ℝ × U ↦ z.2.2.1)
        (fun z : S × S × ℝ × U ↦ (z.2.1, z.2.2.2)) π (s, u)) := by rfl

/-- Stationary regime MDP transition kernel $\eta(ds_1 \mid s, u) := \pi(S_1 \in ds_1 \mid S = s,
U = u)$ defined via `condDistrib`. -/
noncomputable def statTransKernel [StandardBorelSpace S] [Nonempty S]
    (π : Measure (S × S × ℝ × U)) [IsFiniteMeasure π] : Kernel (S × U) S :=
  condDistrib (fun z : S × S × ℝ × U ↦ z.1) (fun z : S × S × ℝ × U ↦ (z.2.1, z.2.2.2)) π

theorem statTransKernel_def [StandardBorelSpace S] [Nonempty S]
    (π : Measure (S × S × ℝ × U)) [IsFiniteMeasure π] :
    statTransKernel π =
      condDistrib (fun z : S × S × ℝ × U ↦ z.1)
        (fun z : S × S × ℝ × U ↦ (z.2.1, z.2.2.2)) π := by rfl

/-- Pointwise policy Bellman operator
$T^\gamma f(s) := \int_U \bigl(c(s, u) + \beta \int_S f(s_1)\,\eta(ds_1 \mid s, u)\bigr)\,
\gamma(du \mid s)$ for a Markov kernel $\eta$, stage cost $c$, and policy $\gamma$. -/
noncomputable def policyBellmanFun (c : S → U → ℝ) (η : Kernel (S × U) S) (γ : Kernel S U)
    (β : ℝ) (f : S → ℝ) (s : S) : ℝ :=
  ∫ u, (c s u + β * ∫ s₁, f s₁ ∂(η (s, u))) ∂(γ s)

theorem policyBellmanFun_def (c : S → U → ℝ) (η : Kernel (S × U) S) (γ : Kernel S U)
    (β : ℝ) (f : S → ℝ) :
    policyBellmanFun c η γ β f =
      fun s ↦ ∫ u, (c s u + β * ∫ s₁, f s₁ ∂(η (s, u))) ∂(γ s) := by rfl

@[simp]
theorem policyBellmanFun_apply (c : S → U → ℝ) (η : Kernel (S × U) S) (γ : Kernel S U)
    (β : ℝ) (f : S → ℝ) (s : S) :
    policyBellmanFun c η γ β f s =
      ∫ u, (c s u + β * ∫ s₁, f s₁ ∂(η (s, u))) ∂(γ s) := by rfl

/-- Pointwise optimal Q-Bellman operator
$T g(s, u) := c(s, u) + \beta \int_S (\inf_{v \in U} g(s_1, v))\,\eta(ds_1 \mid s, u)$. -/
noncomputable def optQBellmanFun (c : S → U → ℝ) (η : Kernel (S × U) S)
    (β : ℝ) (g : S × U → ℝ) (su : S × U) : ℝ :=
  c su.1 su.2 + β * ∫ s₁, sInf (Set.range fun v : U ↦ g (s₁, v)) ∂(η su)

theorem optQBellmanFun_def (c : S → U → ℝ) (η : Kernel (S × U) S)
    (β : ℝ) (g : S × U → ℝ) :
    optQBellmanFun c η β g =
      fun su ↦ c su.1 su.2 + β * ∫ s₁, sInf (Set.range fun v : U ↦ g (s₁, v)) ∂(η su) := by rfl

@[simp]
theorem optQBellmanFun_apply (c : S → U → ℝ) (η : Kernel (S × U) S)
    (β : ℝ) (g : S × U → ℝ) (su : S × U) :
    optQBellmanFun c η β g su =
      c su.1 su.2 + β * ∫ s₁, sInf (Set.range fun v : U ↦ g (s₁, v)) ∂(η su) := by rfl

/-- Coupled state transition kernel $P_\gamma(ds_1 \mid s) := \int_U \eta(ds_1 \mid s, u)\,
\gamma(du \mid s)$ of the Markov process $\bar{S}_t$ induced by `(η, γ)`. -/
noncomputable def coupledStateKernel (η : Kernel (S × U) S) (γ : Kernel S U) : Kernel S S :=
  η ∘ₖ (Kernel.id ×ₖ γ)

theorem coupledStateKernel_def (η : Kernel (S × U) S) (γ : Kernel S U) :
    coupledStateKernel η γ = η ∘ₖ (Kernel.id ×ₖ γ) := by rfl

/-- Infinite-horizon expected discounted cost
$J_\beta^\pi(s_0, \gamma) := \sum_{t=0}^\infty \beta^t E^\gamma[c(\bar{S}_t, \bar{U}_t) \mid
\bar{S}_0 = s_0]$ of the Markov model `(c, η)` under policy `γ`. -/
noncomputable def mdpPolicyValue (c : S → U → ℝ) (η : Kernel (S × U) S)
    (γ : Kernel S U) (β : ℝ) (s₀ : S) : ℝ :=
  ∑' t : ℕ, β ^ t *
    ∫ s, (∫ u, c s u ∂(γ s)) ∂(((coupledStateKernel η γ) ^ t) s₀)

theorem mdpPolicyValue_def (c : S → U → ℝ) (η : Kernel (S × U) S)
    (γ : Kernel S U) (β : ℝ) :
    mdpPolicyValue c η γ β = fun s₀ ↦
      ∑' t : ℕ, β ^ t *
        ∫ s, (∫ u, c s u ∂(γ s)) ∂(((coupledStateKernel η γ) ^ t) s₀) := by rfl

@[simp]
theorem mdpPolicyValue_apply (c : S → U → ℝ) (η : Kernel (S × U) S)
    (γ : Kernel S U) (β : ℝ) (s₀ : S) :
    mdpPolicyValue c η γ β s₀ =
      ∑' t : ℕ, β ^ t *
        ∫ s, (∫ u, c s u ∂(γ s)) ∂(((coupledStateKernel η γ) ^ t) s₀) := by rfl

end StationaryMDPDefs

section FeatureProjectionDefs

/-- Feature vector evaluation $\Phi(x) \in \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)` for a
family of $d$ real basis functions `φ : Fin d → X → ℝ`. -/
def featureVec {X : Type*} {d : ℕ} (φ : Fin d → X → ℝ) (x : X) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ φ i x

theorem featureVec_def {X : Type*} {d : ℕ} (φ : Fin d → X → ℝ) :
    featureVec φ = fun x ↦ WithLp.toLp 2 fun i ↦ φ i x := by rfl

@[simp]
theorem featureVec_ofLp {X : Type*} {d : ℕ} (φ : Fin d → X → ℝ) (x : X) (i : Fin d) :
    (featureVec φ x).ofLp i = φ i x := by rfl

/-- Linear combination $\theta^\intercal \Phi(x) = \sum_{i=1}^d \theta_i \phi^i(x)$. -/
noncomputable def linearApprox {X : Type*} {d : ℕ} (φ : Fin d → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) : ℝ :=
  ⟪θ, featureVec φ x⟫

theorem linearApprox_def {X : Type*} {d : ℕ} (φ : Fin d → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    linearApprox φ θ = fun x ↦ ⟪θ, featureVec φ x⟫ := by rfl

@[simp]
theorem linearApprox_apply {X : Type*} {d : ℕ} (φ : Fin d → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) :
    linearApprox φ θ x = ⟪θ, featureVec φ x⟫ := by rfl

/-- Standing bounded-feature hypothesis $\|\phi^i\|_\infty \le 1$ for all $i = 1, \dots, d$,
paired with measurability of each basis function. -/
def IsUnitBoundedBasis {X : Type*} [MeasurableSpace X] {d : ℕ} (φ : Fin d → X → ℝ) : Prop :=
  (∀ i : Fin d, Measurable (φ i)) ∧ ∀ (i : Fin d) (x : X), |φ i x| ≤ 1

theorem isUnitBoundedBasis_def {X : Type*} [MeasurableSpace X] {d : ℕ} (φ : Fin d → X → ℝ) :
    IsUnitBoundedBasis φ =
      ((∀ i : Fin d, Measurable (φ i)) ∧ ∀ (i : Fin d) (x : X), |φ i x| ≤ 1) := by rfl

@[simp]
theorem isUnitBoundedBasis_iff {X : Type*} [MeasurableSpace X] {d : ℕ} {φ : Fin d → X → ℝ} :
    IsUnitBoundedBasis φ ↔
      (∀ i : Fin d, Measurable (φ i)) ∧ ∀ (i : Fin d) (x : X), |φ i x| ≤ 1 := by rfl

/-- Feature Gram / autocorrelation matrix $\Sigma_\mu := \int \Phi(x)\Phi(x)^\intercal\,\mu(dx)$. -/
noncomputable def featureGramMatrix {X : Type*} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) (φ : Fin d → X → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ x, φ i x * φ j x ∂μ

theorem featureGramMatrix_def {X : Type*} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) (φ : Fin d → X → ℝ) :
    featureGramMatrix μ φ = Matrix.of fun i j ↦ ∫ x, φ i x * φ j x ∂μ := by rfl

@[simp]
theorem featureGramMatrix_apply {X : Type*} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) (φ : Fin d → X → ℝ) (i j : Fin d) :
    featureGramMatrix μ φ i j = ∫ x, φ i x * φ j x ∂μ := by rfl

/-- Linear independence of the basis functions $\{\phi^i\}$ in $L^2(\mu)$, expressed via
invertibility (`IsUnit`) of the Gram matrix $E^\mu[\Phi(X)\Phi(X)^\intercal]$. -/
def IsBasisL2Independent {X : Type*} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) (φ : Fin d → X → ℝ) : Prop :=
  IsUnit (featureGramMatrix μ φ)

theorem isBasisL2Independent_def {X : Type*} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) (φ : Fin d → X → ℝ) :
    IsBasisL2Independent μ φ = IsUnit (featureGramMatrix μ φ) := by rfl

@[simp]
theorem isBasisL2Independent_iff {X : Type*} [MeasurableSpace X] {d : ℕ}
    {μ : Measure X} {φ : Fin d → X → ℝ} :
    IsBasisL2Independent μ φ ↔ IsUnit (featureGramMatrix μ φ) := by rfl

theorem memLp_two_linearApprox {X : Type*} [MeasurableSpace X] {d : ℕ}
    {μ : Measure X} [IsFiniteMeasure μ] {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    MemLp (linearApprox φ θ) 2 μ := by
  have hmeas : AEStronglyMeasurable (linearApprox φ θ) μ := by
    have hsum : linearApprox φ θ = fun x ↦ ∑ i : Fin d, θ.ofLp i * φ i x := by
      ext x
      simp [linearApprox, featureVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hsum]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (hφ.1 i).aestronglyMeasurable.const_mul (θ.ofLp i)
  refine MemLp.of_bound hmeas (∑ i : Fin d, |θ.ofLp i|) (Filter.Eventually.of_forall fun x ↦ ?_)
  have hsum : linearApprox φ θ x = ∑ i : Fin d, θ.ofLp i * φ i x := by
    simp [linearApprox, featureVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hsum, Real.norm_eq_abs]
  calc
    |∑ i : Fin d, θ.ofLp i * φ i x| ≤ ∑ i : Fin d, |θ.ofLp i * φ i x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |θ.ofLp i| * |φ i x| := by
      refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin d, |θ.ofLp i| * 1 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hφ.2 i x) (abs_nonneg _)
    _ = ∑ i : Fin d, |θ.ofLp i| := by simp

/-- Linear embedding $\theta \mapsto [\theta^\intercal \Phi]_{L^2(\mu)}$ from
`EuclideanSpace ℝ (Fin d)` into `Lp ℝ 2 μ`. -/
noncomputable def featureToLp {X : Type*} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] Lp ℝ 2 μ where
  toFun θ := (memLp_two_linearApprox hφ θ).toLp (linearApprox φ θ)
  map_add' θ₁ θ₂ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [linearApprox, inner_add_left]
  map_smul' c θ := by
    simp only [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [linearApprox, inner_smul_left]

@[simp]
theorem featureToLp_apply {X : Type*} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    featureToLp μ hφ θ = (memLp_two_linearApprox hφ θ).toLp (linearApprox φ θ) := by rfl

/-- Closed finite-dimensional subspace $\mathrm{span}\{\phi^1, \dots, \phi^d\} \subseteq
L^2(\mu)$. -/
noncomputable def featureSubspace {X : Type*} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ) :
    Submodule ℝ (Lp ℝ 2 μ) :=
  LinearMap.range (featureToLp μ hφ)

theorem featureSubspace_def {X : Type*} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ) :
    featureSubspace μ hφ = LinearMap.range (featureToLp μ hφ) := by rfl

/-- Finite-dimensionality of `featureSubspace`. -/
instance instFiniteDimensional_featureSubspace {X : Type*} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ) :
    FiniteDimensional ℝ (featureSubspace μ hφ) :=
  LinearMap.finiteDimensional_range (featureToLp μ hφ)

/-- Existence of orthogonal projection onto `featureSubspace`. -/
instance instHasOrthogonalProjection_featureSubspace {X : Type*} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ) :
    (featureSubspace μ hφ).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (featureSubspace μ hφ)

/-- Orthogonal projection $\Pi : L^2(\mu) \toL[\mathbb{R}] L^2(\mu)$ onto the span of the basis
functions $\{\phi^1, \dots, \phi^d\}$. -/
noncomputable def featureProj {X : Type*} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (featureSubspace μ hφ).starProjection

theorem featureProj_def {X : Type*} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ) :
    featureProj μ hφ = (featureSubspace μ hφ).starProjection := by rfl

end FeatureProjectionDefs

section AlgorithmIterationDefs

variable {Ω S U : Type*} {d : ℕ}

/-- Policy evaluation (TD(0)) parameter recursion under linear function approximation:
$\theta_{t+1} = \theta_t - \alpha_t \Phi(S_t)[\theta_t^\intercal \Phi(S_t) - C_t - \beta
\theta_t^\intercal \Phi(S_{t+1})]$. -/
noncomputable def tdZeroIter (φ : Fin d → S → ℝ) (β : ℝ) (αSeq : ℕ → ℝ)
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d)) (sProc : ℕ → Ω → S) (cProc : ℕ → Ω → ℝ) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => θ₀
  | t + 1 => fun ω ↦
      let θ := tdZeroIter φ β αSeq θ₀ sProc cProc t ω
      θ - (αSeq t * (linearApprox φ θ (sProc t ω) - cProc t ω -
        β * linearApprox φ θ (sProc (t + 1) ω))) • featureVec φ (sProc t ω)

@[simp]
theorem tdZeroIter_zero (φ : Fin d → S → ℝ) (β : ℝ) (αSeq : ℕ → ℝ)
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d)) (sProc : ℕ → Ω → S) (cProc : ℕ → Ω → ℝ) :
    tdZeroIter φ β αSeq θ₀ sProc cProc 0 = θ₀ := by rfl

@[simp]
theorem tdZeroIter_succ (φ : Fin d → S → ℝ) (β : ℝ) (αSeq : ℕ → ℝ)
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d)) (sProc : ℕ → Ω → S) (cProc : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) :
    tdZeroIter φ β αSeq θ₀ sProc cProc (t + 1) ω =
      tdZeroIter φ β αSeq θ₀ sProc cProc t ω -
        (αSeq t * (linearApprox φ (tdZeroIter φ β αSeq θ₀ sProc cProc t ω) (sProc t ω) -
          cProc t ω - β * linearApprox φ (tdZeroIter φ β αSeq θ₀ sProc cProc t ω)
            (sProc (t + 1) ω))) • featureVec φ (sProc t ω) := by rfl

/-- Q-learning parameter recursion under linear function approximation:
$\theta_{t+1} = \theta_t - \alpha_t \Phi(S_t, U_t)[\theta_t^\intercal \Phi(S_t, U_t) - C_t -
\beta \inf_v \theta_t^\intercal \Phi(S_{t+1}, v)]$. -/
noncomputable def qLearningLinearIter (φ : Fin d → S × U → ℝ) (β : ℝ)
    (αSeq : ℕ → ℝ) (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (sProc : ℕ → Ω → S) (uProc : ℕ → Ω → U) (cProc : ℕ → Ω → ℝ) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => θ₀
  | t + 1 => fun ω ↦
      let θ := qLearningLinearIter φ β αSeq θ₀ sProc uProc cProc t ω
      let minNext := sInf (Set.range fun v : U ↦ linearApprox φ θ (sProc (t + 1) ω, v))
      θ - (αSeq t * (linearApprox φ θ (sProc t ω, uProc t ω) - cProc t ω - β * minNext)) •
        featureVec φ (sProc t ω, uProc t ω)

@[simp]
theorem qLearningLinearIter_zero (φ : Fin d → S × U → ℝ) (β : ℝ)
    (αSeq : ℕ → ℝ) (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (sProc : ℕ → Ω → S) (uProc : ℕ → Ω → U) (cProc : ℕ → Ω → ℝ) :
    qLearningLinearIter φ β αSeq θ₀ sProc uProc cProc 0 = θ₀ := by rfl

@[simp]
theorem qLearningLinearIter_succ (φ : Fin d → S × U → ℝ) (β : ℝ)
    (αSeq : ℕ → ℝ) (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (sProc : ℕ → Ω → S) (uProc : ℕ → Ω → U) (cProc : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    qLearningLinearIter φ β αSeq θ₀ sProc uProc cProc (t + 1) ω =
      let θ := qLearningLinearIter φ β αSeq θ₀ sProc uProc cProc t ω
      let minNext := sInf (Set.range fun v : U ↦ linearApprox φ θ (sProc (t + 1) ω, v))
      θ - (αSeq t * (linearApprox φ θ (sProc t ω, uProc t ω) - cProc t ω - β * minNext)) •
        featureVec φ (sProc t ω, uProc t ω) := by rfl

end AlgorithmIterationDefs

end Papers.arxiv_2601_00151
