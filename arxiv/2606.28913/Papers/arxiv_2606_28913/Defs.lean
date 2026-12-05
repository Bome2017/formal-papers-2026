module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Guo, Ji-Feng Zhang, "Distributed
   recursive binary identification under tampering and non-persistent excitation",
   arXiv:2606.28913, https://arxiv.org/abs/2606.28913. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.WeightedProjection.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Martingale.Basic

/-!
# Foundations for Distributed Binary Identification under Tampering

This module defines the mathematical structures, standing model assumptions, matrix-weighted
metric projection, adaptation-then-combination (ATC) distributed recursive projection algorithm,
stacked block-matrix notations, regret functionals, and cooperative excitation quantities for
distributed recursive binary identification under Byzantine measurement tampering, formalized
under standard Lean axioms.
-/

namespace Papers.arxiv_2606_28913

open MeasureTheory ProbabilityTheory PaperLib
open scoped Matrix

public section

/-! ### Communication Graph and Byzantine Tampering Parameters -/

/-- Diameter `D(G) = max_{i, j} dist_G(i, j)` of a finite simple graph on `Fin n`. -/
@[expose] noncomputable def graphDiameter {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup fun p : Fin n × Fin n ↦ G.dist p.1 p.2

/-- Definitional unfolding of `graphDiameter`. -/
theorem graphDiameter_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphDiameter G = Finset.univ.sup fun p : Fin n × Fin n ↦ G.dist p.1 p.2 :=
  rfl

/-- Undirected connected communication network `G = (V, E, A)` with `V = Fin n` and a symmetric
doubly stochastic weight matrix `A` whose positive entries correspond to edges and self-loops. -/
structure CommunicationGraph (n : ℕ) where
  /-- Undirected communication graph on `Fin n`. -/
  G : SimpleGraph (Fin n)
  /-- Symmetric doubly stochastic mixing matrix. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Symmetry of the weight matrix `A`. -/
  hA_symm : A.IsSymm
  /-- Double stochasticity of `A`. -/
  hA_ds : A ∈ doublyStochastic ℝ (Fin n)
  /-- Support characterization of `A` in terms of adjacency and self-loops. -/
  hA_adj : ∀ i j : Fin n, 0 < A i j ↔ G.Adj i j ∨ i = j
  /-- Connectivity of the communication graph `G`. -/
  hG_conn : G.Connected

/-- Node-dependent binary measurement tampering probabilities `(p_i, q_i) ∈ [0, 1)^2` satisfying
the local identifiability condition `p_i + q_i ≠ 1`. -/
structure TamperingParams (n : ℕ) where
  /-- False-negative bit-flip probability `P(s_{k,i} = 0 | s^0_{k,i} = 1)`. -/
  p : Fin n → ℝ
  /-- False-positive bit-flip probability `P(s_{k,i} = 1 | s^0_{k,i} = 0)`. -/
  q : Fin n → ℝ
  /-- Range constraint `p_i ∈ [0, 1)`. -/
  hp : ∀ i : Fin n, p i ∈ Set.Ico (0 : ℝ) 1
  /-- Range constraint `q_i ∈ [0, 1)`. -/
  hq : ∀ i : Fin n, q i ∈ Set.Ico (0 : ℝ) 1
  /-- Local identifiability condition `p_i + q_i ≠ 1`. -/
  hident : ∀ i : Fin n, p i + q i ≠ 1

/-! ### Parameter Set, Binary Plant, and Standing Assumptions -/

/-- Nonempty compact convex parameter constraint set `Ω ⊂ ℝ^p` bounded in Euclidean norm by
`L ≥ 0`. -/
structure ParameterSet (p : ℕ) where
  /-- Compact convex parameter constraint set in `EuclideanSpace ℝ (Fin p)`. -/
  Ω : Set (EuclideanSpace ℝ (Fin p))
  /-- Nonemptiness of `Ω`. -/
  hΩ_ne : Ω.Nonempty
  /-- Compactness of `Ω`. -/
  hΩ_compact : IsCompact Ω
  /-- Convexity of `Ω`. -/
  hΩ_conv : Convex ℝ Ω
  /-- Uniform Euclidean norm upper bound `L` on `Ω`. -/
  L : ℝ
  /-- Nonnegativity of the norm bound `L`. -/
  hL_nonneg : 0 ≤ L
  /-- Every parameter vector in `Ω` has Euclidean norm at most `L`. -/
  hL_bound : ∀ η ∈ Ω, ‖η‖ ≤ L

/-- Distributed linear-threshold binary sensing plant on sample space `Ω` with `n` agents and
parameter dimension `p`. Here `φ k i`, `w k i`, `s0 k i`, and `s k i` represent `φ_{k,i}`,
`w_{k+1,i}`, `s^0_{k+1,i}`, and `s_{k+1,i}` at step `k ≥ 0`. -/
structure LinearBinaryPlant (Ω : Type*) (n p : ℕ) where
  /-- True unknown parameter vector `θ ∈ ℝ^p`. -/
  θ : EuclideanSpace ℝ (Fin p)
  /-- Known sensing threshold `C ∈ ℝ`. -/
  C : ℝ
  /-- Observable regressor process `φ_{k,i} ∈ ℝ^p`. -/
  φ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin p)
  /-- Additive noise process `w_{k+1,i} ∈ ℝ`. -/
  w : ℕ → Fin n → Ω → ℝ
  /-- Untampered binary comparator output `s^0_{k+1,i} = I{⟪φ_{k,i}, θ⟫ + w_{k+1,i} ≤ C}`. -/
  s0 : ℕ → Fin n → Ω → ℝ
  /-- Tampered binary observation `s_{k+1,i} ∈ {0, 1}` received by node `i`. -/
  s : ℕ → Fin n → Ω → ℝ
  /-- Binary comparator law for `s^0_{k+1,i}`. -/
  hs0_def : ∀ (k : ℕ) (i : Fin n) (ω : Ω),
    s0 k i ω = if inner ℝ (φ k i ω) θ + w k i ω ≤ C then 1 else 0
  /-- Binary-valuedness of tampered measurements `s_{k+1,i} ∈ {0, 1}`. -/
  hs_bit : ∀ (k : ℕ) (i : Fin n) (ω : Ω), s k i ω = 0 ∨ s k i ω = 1

/-- Standing stochastic model assumptions on the parameter set, adapted bounded regressors,
conditionally independent noise laws with uniformly lower-bounded conditional densities on the
working interval, and tampered binary observation laws. -/
structure StochasticModelAssumptions
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀)
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p) where
  /-- True parameter `θ` belongs to the compact convex constraint set `Ω`. -/
  hθ_mem : plant.θ ∈ paramSet.Ω
  /-- Almost-sure uniform bound `M > 0` on the Euclidean norm of all regressors. -/
  M : ℝ
  /-- Strict positivity of the regressor bound `M`. -/
  hM_pos : 0 < M
  /-- Causality: `φ_{k,i}` is `ℱ_k`-strongly measurable for every `k` and `i`. -/
  hφ_meas : ∀ (k : ℕ) (i : Fin n), StronglyMeasurable[ℱ k] (plant.φ k i)
  /-- Almost-sure uniform boundedness `sup_{k,i} ‖φ_{k,i}‖ ≤ M`. -/
  hφ_bound : ∀ᵐ ω ∂μ, ∀ (k : ℕ) (i : Fin n), ‖plant.φ k i ω‖ ≤ M
  /-- Conditional cumulative distribution functions `F_{k,i}` of `w_{k+1,i}` given `ℱ_k`. -/
  F : ℕ → Fin n → Ω → ℝ → ℝ
  /-- Conditional probability densities `f_{k,i} = F'_{k,i}`. -/
  f : ℕ → Fin n → Ω → ℝ → ℝ
  /-- Uniform strict positive lower bound `f_min > 0` on the conditional densities. -/
  fMin : ℝ
  /-- Strict positivity of `fMin`. -/
  hfMin_pos : 0 < fMin
  /-- Working radius `L_θ ≥ L` determining the interval `[C - L_θ M, C + L_θ M]`. -/
  Lθ : ℝ
  /-- Compatibility `L ≤ L_θ` with the parameter set bound `L`. -/
  hL_le : paramSet.L ≤ Lθ
  /-- Differentiability `F'_{k,i}(x) = f_{k,i}(x)` everywhere. -/
  hF_deriv : ∀ (k : ℕ) (i : Fin n) (ω : Ω) (x : ℝ), HasDerivAt (F k i ω) (f k i ω x) x
  /-- Cumulative distribution values lie in `[0, 1]`. -/
  hF_range : ∀ (k : ℕ) (i : Fin n) (ω : Ω) (x : ℝ), F k i ω x ∈ Set.Icc (0 : ℝ) 1
  /-- Uniform density lower bound `f_{k,i}(x) ≥ f_min` on `[C - L_θ M, C + L_θ M]`. -/
  hf_lower : ∀ (k : ℕ) (i : Fin n) (ω : Ω) (x : ℝ),
    x ∈ Set.Icc (plant.C - Lθ * M) (plant.C + Lθ * M) → fMin ≤ f k i ω x
  /-- Conditional independence of `w_{k+1,1}, …, w_{k+1,n}` given `ℱ_k`. -/
  hw_condIndep : ∀ k : ℕ, ProbabilityTheory.iCondIndepFun (ℱ k) (ℱ.le k) (plant.w k) μ
  /-- Adaptedness of `w_{k+1,i}` to `ℱ_{k+1}`. -/
  hw_meas : ∀ (k : ℕ) (i : Fin n), StronglyMeasurable[ℱ (k + 1)] (plant.w k i)
  /-- Adaptedness of untampered binary output `s^0_{k+1,i}` to `ℱ_{k+1}`. -/
  hs0_meas : ∀ (k : ℕ) (i : Fin n), StronglyMeasurable[ℱ (k + 1)] (plant.s0 k i)
  /-- Adaptedness of tampered binary observation `s_{k+1,i}` to `ℱ_{k+1}`. -/
  hs_meas : ∀ (k : ℕ) (i : Fin n), StronglyMeasurable[ℱ (k + 1)] (plant.s k i)
  /-- `ℱ_k`-measurability of `ω ↦ F_{k,i}(x)(ω)` for every `x : ℝ`. -/
  hF_meas : ∀ (k : ℕ) (i : Fin n) (x : ℝ), StronglyMeasurable[ℱ k] (fun ω ↦ F k i ω x)
  /-- Conditional expectation of untampered bit `s^0_{k+1,i}` given `ℱ_k`. -/
  hs0_condExp : ∀ (k : ℕ) (i : Fin n),
    μ[plant.s0 k i | ℱ k] =ᵐ[μ] fun ω ↦ F k i ω (plant.C - inner ℝ (plant.φ k i ω) plant.θ)
  /-- Conditional expectation of tampered bit `s_{k+1,i}` given `ℱ_k`. -/
  hs_condExp : ∀ (k : ℕ) (i : Fin n),
    μ[plant.s k i | ℱ k] =ᵐ[μ] fun ω ↦
      (1 - (tp.p i + tp.q i)) * F k i ω (plant.C - inner ℝ (plant.φ k i ω) plant.θ) + tp.q i

/-! ### Weighted Metric Projection -/

/-- Matrix-weighted metric projection `Π_Q(η) = arg min_{ω ∈ Ω} ‖η - ω‖_Q` onto `Ω` with
respect to a positive definite weighting matrix `Q`. -/
@[expose] noncomputable def projQ {p : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin p)))
    (Q : Matrix (Fin p) (Fin p) ℝ) (η : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  Optimization.weightedProj Ω Q η

/-- Definitional unfolding of `projQ`. -/
theorem projQ_def {p : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin p)))
    (Q : Matrix (Fin p) (Fin p) ℝ) (η : EuclideanSpace ℝ (Fin p)) :
    projQ Ω Q η = Optimization.weightedProj Ω Q η :=
  rfl

/-- Feasibility of `projQ`: for a nonempty compact convex `paramSet` and positive definite `Q`,
`projQ paramSet.Ω Q η ∈ paramSet.Ω`. -/
theorem projQ_mem {p : ℕ} (paramSet : ParameterSet p)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef) (η : EuclideanSpace ℝ (Fin p)) :
    projQ paramSet.Ω Q η ∈ paramSet.Ω :=
  Optimization.weightedProj_mem paramSet.hΩ_ne paramSet.hΩ_compact.isClosed paramSet.hΩ_conv hQ η

/-- Nonexpansiveness of `projQ` in the `Q`-weighted norm squared: for any `ω ∈ paramSet.Ω`,
`‖projQ paramSet.Ω Q η - ω‖_Q^2 ≤ ‖η - ω‖_Q^2`. -/
theorem projQ_dist_sq_le {p : ℕ} (paramSet : ParameterSet p)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef) (η : EuclideanSpace ℝ (Fin p))
    {ω : EuclideanSpace ℝ (Fin p)} (hω : ω ∈ paramSet.Ω) :
    Optimization.weightedNormSq Q (projQ paramSet.Ω Q η - ω) ≤
      Optimization.weightedNormSq Q (η - ω) :=
  Optimization.weightedNormSq_weightedProj_sub_le
    paramSet.hΩ_ne paramSet.hΩ_compact.isClosed paramSet.hΩ_conv hQ η hω

/-! ### ATC Distributed Recursive Projection Algorithm -/

/-- Common curvature magnitude `β̄ = min_{j ∈ Fin n} (|1 - (p_j + q_j)| * f_min)`. -/
@[expose] noncomputable def betaBar {n : ℕ} [NeZero n] (tp : TamperingParams n) (fMin : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j : Fin n ↦ |1 - (tp.p j + tp.q j)| * fMin

/-- Definitional unfolding of `betaBar`. -/
theorem betaBar_def {n : ℕ} [NeZero n] (tp : TamperingParams n) (fMin : ℝ) :
    betaBar tp fMin =
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin n ↦ |1 - (tp.p j + tp.q j)| * fMin :=
  rfl

/-- Signed node gain parameter `β_i = sign(1 - (p_i + q_i)) * β̄`. -/
@[expose] noncomputable def betaNode {n : ℕ} [NeZero n]
    (tp : TamperingParams n) (fMin : ℝ) (i : Fin n) : ℝ :=
  (SignType.sign (1 - (tp.p i + tp.q i)) : ℝ) * betaBar tp fMin

/-- Definitional unfolding of `betaNode`. -/
theorem betaNode_def {n : ℕ} [NeZero n]
    (tp : TamperingParams n) (fMin : ℝ) (i : Fin n) :
    betaNode tp fMin i = (SignType.sign (1 - (tp.p i + tp.q i)) : ℝ) * betaBar tp fMin :=
  rfl

/-- Joint state `(P_k, θ_k)` of the distributed recursive estimator across all `n` nodes. -/
structure ATCState (n p : ℕ) where
  /-- Node-wise covariance-like matrices `P_{k,i} ∈ ℝ^{p × p}`. -/
  P : Fin n → Matrix (Fin p) (Fin p) ℝ
  /-- Node-wise parameter estimates `θ_{k,i} ∈ ℝ^p`. -/
  theta : Fin n → EuclideanSpace ℝ (Fin p)

/-- Scalar adaptation gain `a_{k,i} = (1 + β_i^2 φ_{k,i}ᵀ P_{k,i} φ_{k,i})⁻¹`. -/
@[expose] noncomputable def aGain {p : ℕ} (β : ℝ)
    (P : Matrix (Fin p) (Fin p) ℝ) (φ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 + β ^ 2 * dotProduct φ.ofLp (P *ᵥ φ.ofLp))⁻¹

/-- Definitional unfolding of `aGain`. -/
theorem aGain_def {p : ℕ} (β : ℝ)
    (P : Matrix (Fin p) (Fin p) ℝ) (φ : EuclideanSpace ℝ (Fin p)) :
    aGain β P φ = (1 + β ^ 2 * dotProduct φ.ofLp (P *ᵥ φ.ofLp))⁻¹ :=
  rfl

/-- Innovation residual `s̃_{k+1,i} = (1 - (p_i + q_i)) F_{k,i}(C - ⟪θ_{k,i}, φ_{k,i}⟫) + q_i -
s_{k+1,i}`. -/
@[expose] noncomputable def sTildeVal {p : ℕ} (p_i q_i C : ℝ) (F_ki : ℝ → ℝ)
    (θ_ki φ_ki : EuclideanSpace ℝ (Fin p)) (s_next : ℝ) : ℝ :=
  (1 - (p_i + q_i)) * F_ki (C - inner ℝ θ_ki φ_ki) + q_i - s_next

/-- Definitional unfolding of `sTildeVal`. -/
theorem sTildeVal_def {p : ℕ} (p_i q_i C : ℝ) (F_ki : ℝ → ℝ)
    (θ_ki φ_ki : EuclideanSpace ℝ (Fin p)) (s_next : ℝ) :
    sTildeVal p_i q_i C F_ki θ_ki φ_ki s_next =
      (1 - (p_i + q_i)) * F_ki (C - inner ℝ θ_ki φ_ki) + q_i - s_next :=
  rfl

/-- Adapted covariance update `P̄_{k+1,i} = P_{k,i} - β_i^2 a_{k,i} (P_{k,i} φ_{k,i})
(P_{k,i} φ_{k,i})ᵀ`. -/
@[expose] noncomputable def barPMat {p : ℕ} (β : ℝ)
    (P : Matrix (Fin p) (Fin p) ℝ) (φ : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  P - (β ^ 2 * aGain β P φ) • Matrix.vecMulVec (P *ᵥ φ.ofLp) (P *ᵥ φ.ofLp)

/-- Definitional unfolding of `barPMat`. -/
theorem barPMat_def {p : ℕ} (β : ℝ)
    (P : Matrix (Fin p) (Fin p) ℝ) (φ : EuclideanSpace ℝ (Fin p)) :
    barPMat β P φ =
      P - (β ^ 2 * aGain β P φ) • Matrix.vecMulVec (P *ᵥ φ.ofLp) (P *ᵥ φ.ofLp) :=
  rfl

/-- Local projected adaptation estimate `ψ_{k+1,i} = Π_{P̄_{k+1,i}⁻¹}(θ_{k,i} + a_{k,i} β_i
P_{k,i} φ_{k,i} s̃_{k+1,i})`. -/
@[expose] noncomputable def psiVec {p : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin p))) (β : ℝ)
    (P : Matrix (Fin p) (Fin p) ℝ) (θ_ki φ_ki : EuclideanSpace ℝ (Fin p))
    (sTilde : ℝ) : EuclideanSpace ℝ (Fin p) :=
  projQ Ω (barPMat β P φ_ki)⁻¹
    (θ_ki + (aGain β P φ_ki * β * sTilde) • WithLp.toLp 2 (P *ᵥ φ_ki.ofLp))

/-- Definitional unfolding of `psiVec`. -/
theorem psiVec_def {p : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin p))) (β : ℝ)
    (P : Matrix (Fin p) (Fin p) ℝ) (θ_ki φ_ki : EuclideanSpace ℝ (Fin p))
    (sTilde : ℝ) :
    psiVec Ω β P θ_ki φ_ki sTilde =
      projQ Ω (barPMat β P φ_ki)⁻¹
        (θ_ki + (aGain β P φ_ki * β * sTilde) • WithLp.toLp 2 (P *ᵥ φ_ki.ofLp)) :=
  rfl

/-- Information-form covariance combination `P_{k+1,i} = (∑_j a_{ij} P̄_{k+1,j}⁻¹)⁻¹`. -/
@[expose] noncomputable def nextPMat {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (barPs : Fin n → Matrix (Fin p) (Fin p) ℝ) (i : Fin n) :
    Matrix (Fin p) (Fin p) ℝ :=
  (∑ j : Fin n, A i j • (barPs j)⁻¹)⁻¹

/-- Definitional unfolding of `nextPMat`. -/
theorem nextPMat_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (barPs : Fin n → Matrix (Fin p) (Fin p) ℝ) (i : Fin n) :
    nextPMat A barPs i = (∑ j : Fin n, A i j • (barPs j)⁻¹)⁻¹ :=
  rfl

/-- Information-weighted parameter estimate combination `θ_{k+1,i} = P_{k+1,i} ∑_j a_{ij}
P̄_{k+1,j}⁻¹ ψ_{k+1,j}`. -/
@[expose] noncomputable def nextThetaVec {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P_next_i : Matrix (Fin p) (Fin p) ℝ)
    (barPs : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (psis : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (P_next_i *ᵥ (∑ j : Fin n, A i j • ((barPs j)⁻¹ *ᵥ (psis j).ofLp)))

/-- Definitional unfolding of `nextThetaVec`. -/
theorem nextThetaVec_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P_next_i : Matrix (Fin p) (Fin p) ℝ)
    (barPs : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (psis : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    nextThetaVec A P_next_i barPs psis i =
      WithLp.toLp 2 (P_next_i *ᵥ (∑ j : Fin n, A i j • ((barPs j)⁻¹ *ᵥ (psis j).ofLp))) :=
  rfl

/-- Single time step of the ATC distributed recursive projection algorithm. -/
@[expose] noncomputable def atcStep {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (C fMin : ℝ)
    (φ_k : Fin n → EuclideanSpace ℝ (Fin p))
    (F_k : Fin n → ℝ → ℝ)
    (s_next : Fin n → ℝ)
    (st : ATCState n p) : ATCState n p :=
  let barPs : Fin n → Matrix (Fin p) (Fin p) ℝ := fun i ↦
    barPMat (betaNode tp fMin i) (st.P i) (φ_k i)
  let psis : Fin n → EuclideanSpace ℝ (Fin p) := fun i ↦
    psiVec paramSet.Ω (betaNode tp fMin i) (st.P i) (st.theta i) (φ_k i)
      (sTildeVal (tp.p i) (tp.q i) C (F_k i) (st.theta i) (φ_k i) (s_next i))
  let nextPs : Fin n → Matrix (Fin p) (Fin p) ℝ := fun i ↦
    nextPMat comm.A barPs i
  { P := nextPs
    theta := fun i ↦ nextThetaVec comm.A (nextPs i) barPs psis i }

/-- Definitional unfolding of `atcStep`. -/
theorem atcStep_def {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (C fMin : ℝ)
    (φ_k : Fin n → EuclideanSpace ℝ (Fin p))
    (F_k : Fin n → ℝ → ℝ)
    (s_next : Fin n → ℝ)
    (st : ATCState n p) :
    atcStep comm tp paramSet C fMin φ_k F_k s_next st =
      let barPs : Fin n → Matrix (Fin p) (Fin p) ℝ := fun i ↦
        barPMat (betaNode tp fMin i) (st.P i) (φ_k i)
      let psis : Fin n → EuclideanSpace ℝ (Fin p) := fun i ↦
        psiVec paramSet.Ω (betaNode tp fMin i) (st.P i) (st.theta i) (φ_k i)
          (sTildeVal (tp.p i) (tp.q i) C (F_k i) (st.theta i) (φ_k i) (s_next i))
      let nextPs : Fin n → Matrix (Fin p) (Fin p) ℝ := fun i ↦
        nextPMat comm.A barPs i
      { P := nextPs
        theta := fun i ↦ nextThetaVec comm.A (nextPs i) barPs psis i } :=
  rfl

/-- `P` component of `atcStep`. -/
@[simp]
theorem atcStep_P {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (C fMin : ℝ)
    (φ_k : Fin n → EuclideanSpace ℝ (Fin p))
    (F_k : Fin n → ℝ → ℝ)
    (s_next : Fin n → ℝ)
    (st : ATCState n p) (i : Fin n) :
    (atcStep comm tp paramSet C fMin φ_k F_k s_next st).P i =
      nextPMat comm.A (fun j ↦ barPMat (betaNode tp fMin j) (st.P j) (φ_k j)) i :=
  rfl

/-- `theta` component of `atcStep`. -/
@[simp]
theorem atcStep_theta {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (C fMin : ℝ)
    (φ_k : Fin n → EuclideanSpace ℝ (Fin p))
    (F_k : Fin n → ℝ → ℝ)
    (s_next : Fin n → ℝ)
    (st : ATCState n p) (i : Fin n) :
    (atcStep comm tp paramSet C fMin φ_k F_k s_next st).theta i =
      nextThetaVec comm.A
        ((atcStep comm tp paramSet C fMin φ_k F_k s_next st).P i)
        (fun j ↦ barPMat (betaNode tp fMin j) (st.P j) (φ_k j))
        (fun j ↦ psiVec paramSet.Ω (betaNode tp fMin j) (st.P j) (st.theta j) (φ_k j)
          (sTildeVal (tp.p j) (tp.q j) C (F_k j) (st.theta j) (φ_k j) (s_next j)))
        i :=
  rfl

/-- Sample-path recursion `k ↦ (P_k, θ_k)` of the ATC distributed recursive projection algorithm
initialized at `st0`. -/
@[expose] noncomputable def atcRun {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) : ATCState n p :=
  Nat.rec st0
    (fun m st ↦
      atcStep comm tp paramSet plant.C fMin
        (fun i ↦ plant.φ m i ω) (fun i ↦ F m i ω) (fun i ↦ plant.s m i ω) st)
    k

/-- Definitional unfolding of `atcRun`. -/
theorem atcRun_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    atcRun comm tp paramSet plant F fMin st0 ω k =
      Nat.rec st0
        (fun m st ↦
          atcStep comm tp paramSet plant.C fMin
            (fun i ↦ plant.φ m i ω) (fun i ↦ F m i ω) (fun i ↦ plant.s m i ω) st)
        k :=
  rfl

/-- Initial state of `atcRun` at `k = 0`. -/
@[simp]
theorem atcRun_zero {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) :
    atcRun comm tp paramSet plant F fMin st0 ω 0 = st0 :=
  rfl

/-- Successor step of `atcRun` at `k + 1`. -/
@[simp]
theorem atcRun_succ {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    atcRun comm tp paramSet plant F fMin st0 ω (k + 1) =
      atcStep comm tp paramSet plant.C fMin
        (fun i ↦ plant.φ k i ω) (fun i ↦ F k i ω) (fun i ↦ plant.s k i ω)
        (atcRun comm tp paramSet plant F fMin st0 ω k) :=
  rfl

/-! ### Trajectory Accessors, Innovations, and Estimation Errors -/

/-- Node covariance matrix `P_{k,i}` along `atcRun`. -/
@[expose] noncomputable def matP {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    Matrix (Fin p) (Fin p) ℝ :=
  (atcRun comm tp paramSet plant F fMin st0 ω k).P i

/-- Definitional unfolding of `matP`. -/
theorem matP_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    matP comm tp paramSet plant F fMin st0 ω k i =
      (atcRun comm tp paramSet plant F fMin st0 ω k).P i :=
  rfl

/-- Initial covariance matrix `matP ... 0 i = st0.P i`. -/
@[simp]
theorem matP_zero {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (i : Fin n) :
    matP comm tp paramSet plant F fMin st0 ω 0 i = st0.P i :=
  rfl

/-- Node parameter estimate `θ_{k,i}` along `atcRun`. -/
@[expose] noncomputable def thetaEst {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin p) :=
  (atcRun comm tp paramSet plant F fMin st0 ω k).theta i

/-- Definitional unfolding of `thetaEst`. -/
theorem thetaEst_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    thetaEst comm tp paramSet plant F fMin st0 ω k i =
      (atcRun comm tp paramSet plant F fMin st0 ω k).theta i :=
  rfl

/-- Initial parameter estimate `thetaEst ... 0 i = st0.theta i`. -/
@[simp]
theorem thetaEst_zero {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (i : Fin n) :
    thetaEst comm tp paramSet plant F fMin st0 ω 0 i = st0.theta i :=
  rfl

/-- Scalar gain `a_{k,i}` along `atcRun`. -/
@[expose] noncomputable def aGainAt {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) : ℝ :=
  aGain (betaNode tp fMin i) (matP comm tp paramSet plant F fMin st0 ω k i) (plant.φ k i ω)

/-- Definitional unfolding of `aGainAt`. -/
theorem aGainAt_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    aGainAt comm tp paramSet plant F fMin st0 ω k i =
      aGain (betaNode tp fMin i) (matP comm tp paramSet plant F fMin st0 ω k i) (plant.φ k i ω) :=
  rfl

/-- Innovation residual `s̃_{k+1,i}` along `atcRun`. -/
@[expose] noncomputable def sTildeAt {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) : ℝ :=
  sTildeVal (tp.p i) (tp.q i) plant.C (F k i ω)
    (thetaEst comm tp paramSet plant F fMin st0 ω k i) (plant.φ k i ω) (plant.s k i ω)

/-- Definitional unfolding of `sTildeAt`. -/
theorem sTildeAt_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    sTildeAt comm tp paramSet plant F fMin st0 ω k i =
      sTildeVal (tp.p i) (tp.q i) plant.C (F k i ω)
        (thetaEst comm tp paramSet plant F fMin st0 ω k i) (plant.φ k i ω) (plant.s k i ω) :=
  rfl

/-- Intermediate adapted covariance matrix `P̄_{k+1,i}` along `atcRun`. -/
@[expose] noncomputable def barP {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    Matrix (Fin p) (Fin p) ℝ :=
  barPMat (betaNode tp fMin i) (matP comm tp paramSet plant F fMin st0 ω k i) (plant.φ k i ω)

/-- Definitional unfolding of `barP`. -/
theorem barP_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    barP comm tp paramSet plant F fMin st0 ω k i =
      barPMat (betaNode tp fMin i) (matP comm tp paramSet plant F fMin st0 ω k i)
        (plant.φ k i ω) :=
  rfl

/-- Intermediate projected adaptation estimate `ψ_{k+1,i}` along `atcRun`. -/
@[expose] noncomputable def psiEst {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin p) :=
  psiVec paramSet.Ω (betaNode tp fMin i) (matP comm tp paramSet plant F fMin st0 ω k i)
    (thetaEst comm tp paramSet plant F fMin st0 ω k i) (plant.φ k i ω)
    (sTildeAt comm tp paramSet plant F fMin st0 ω k i)

/-- Definitional unfolding of `psiEst`. -/
theorem psiEst_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    psiEst comm tp paramSet plant F fMin st0 ω k i =
      psiVec paramSet.Ω (betaNode tp fMin i) (matP comm tp paramSet plant F fMin st0 ω k i)
        (thetaEst comm tp paramSet plant F fMin st0 ω k i) (plant.φ k i ω)
        (sTildeAt comm tp paramSet plant F fMin st0 ω k i) :=
  rfl

/-- Successor identity `matP ... (k + 1) i = nextPMat comm.A (barP ... k) i`. -/
@[simp]
theorem matP_succ {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    matP comm tp paramSet plant F fMin st0 ω (k + 1) i =
      nextPMat comm.A (barP comm tp paramSet plant F fMin st0 ω k) i :=
  rfl

/-- Successor identity `thetaEst ... (k + 1) i = nextThetaVec ...`. -/
@[simp]
theorem thetaEst_succ {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    thetaEst comm tp paramSet plant F fMin st0 ω (k + 1) i =
      nextThetaVec comm.A
        (matP comm tp paramSet plant F fMin st0 ω (k + 1) i)
        (barP comm tp paramSet plant F fMin st0 ω k)
        (psiEst comm tp paramSet plant F fMin st0 ω k) i :=
  rfl

/-- Martingale-difference measurement noise `ε_{k+1,i} = (1 - (p_i + q_i))
F_{k,i}(C - ⟪φ_{k,i}, θ⟫) + q_i - s_{k+1,i}`. -/
@[expose] noncomputable def epsNoise {Ω : Type*} {n p : ℕ}
    (tp : TamperingParams n) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (ω : Ω) (k : ℕ) (i : Fin n) : ℝ :=
  (1 - (tp.p i + tp.q i)) * F k i ω (plant.C - inner ℝ (plant.φ k i ω) plant.θ) +
    tp.q i - plant.s k i ω

/-- Definitional unfolding of `epsNoise`. -/
theorem epsNoise_def {Ω : Type*} {n p : ℕ}
    (tp : TamperingParams n) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (ω : Ω) (k : ℕ) (i : Fin n) :
    epsNoise tp plant F ω k i =
      (1 - (tp.p i + tp.q i)) * F k i ω (plant.C - inner ℝ (plant.φ k i ω) plant.θ) +
        tp.q i - plant.s k i ω :=
  rfl

/-- Nonlinear cdf mismatch term `γ_{k,i} = (1 - (p_i + q_i))
(F_{k,i}(C - ⟪φ_{k,i}, θ_{k,i}⟫) - F_{k,i}(C - ⟪φ_{k,i}, θ⟫))`. -/
@[expose] noncomputable def gammaBias {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) : ℝ :=
  (1 - (tp.p i + tp.q i)) *
    (F k i ω (plant.C - inner ℝ (plant.φ k i ω)
        (thetaEst comm tp paramSet plant F fMin st0 ω k i)) -
      F k i ω (plant.C - inner ℝ (plant.φ k i ω) plant.θ))

/-- Definitional unfolding of `gammaBias`. -/
theorem gammaBias_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    gammaBias comm tp paramSet plant F fMin st0 ω k i =
      (1 - (tp.p i + tp.q i)) *
        (F k i ω (plant.C - inner ℝ (plant.φ k i ω)
            (thetaEst comm tp paramSet plant F fMin st0 ω k i)) -
          F k i ω (plant.C - inner ℝ (plant.φ k i ω) plant.θ)) :=
  rfl

/-- Innovation decomposition `s̃_{k+1,i} = γ_{k,i} + ε_{k+1,i}`. -/
theorem sTildeAt_eq_gammaBias_add_epsNoise {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    sTildeAt comm tp paramSet plant F fMin st0 ω k i =
      gammaBias comm tp paramSet plant F fMin st0 ω k i + epsNoise tp plant F ω k i := by
  rw [sTildeAt_def, sTildeVal_def, gammaBias_def, epsNoise_def, real_inner_comm]
  ring

/-- Node estimation error `θ̃_{k,i} = θ_{k,i} - θ`. -/
@[expose] noncomputable def thetaErr {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin p) :=
  thetaEst comm tp paramSet plant F fMin st0 ω k i - plant.θ

/-- Definitional unfolding of `thetaErr`. -/
theorem thetaErr_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    thetaErr comm tp paramSet plant F fMin st0 ω k i =
      thetaEst comm tp paramSet plant F fMin st0 ω k i - plant.θ :=
  rfl

/-- Intermediate adaptation error `ψ̃_{k+1,i} = ψ_{k+1,i} - θ`. -/
@[expose] noncomputable def psiErr {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin p) :=
  psiEst comm tp paramSet plant F fMin st0 ω k i - plant.θ

/-- Definitional unfolding of `psiErr`. -/
theorem psiErr_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    psiErr comm tp paramSet plant F fMin st0 ω k i =
      psiEst comm tp paramSet plant F fMin st0 ω k i - plant.θ :=
  rfl

/-! ### Stacked Vectors and Block Matrices -/

/-- Column-stacked vector `col{x_1, …, x_n} ∈ ℝ^{n × p}` of node vectors `x_i ∈ ℝ^p`. -/
@[expose] noncomputable def stackedVec {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin n × Fin p) :=
  WithLp.toLp 2 fun ij : Fin n × Fin p ↦ (x ij.1).ofLp ij.2

/-- Definitional unfolding of `stackedVec`. -/
theorem stackedVec_def {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    stackedVec x = WithLp.toLp 2 fun ij : Fin n × Fin p ↦ (x ij.1).ofLp ij.2 :=
  rfl

/-- Coordinate access for `stackedVec`. -/
@[simp]
theorem stackedVec_apply {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (i : Fin n) (r : Fin p) :
    (stackedVec x).ofLp (i, r) = (x i).ofLp r :=
  rfl

/-- Squared Euclidean norm of `stackedVec x` decomposes as the sum of squared block norms. -/
theorem norm_sq_stackedVec {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    ‖stackedVec x‖ ^ 2 = ∑ i : Fin n, ‖x i‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, stackedVec_def,
    Fintype.sum_prod_type]

/-- Stacked true parameter vector `Θ = col{θ, …, θ} ∈ ℝ^{n × p}`. -/
@[expose] noncomputable def stackedTheta {n p : ℕ} (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin n × Fin p) :=
  stackedVec fun _ : Fin n ↦ θ

/-- Definitional unfolding of `stackedTheta`. -/
theorem stackedTheta_def {n p : ℕ} (θ : EuclideanSpace ℝ (Fin p)) :
    stackedTheta (n := n) θ = stackedVec fun _ : Fin n ↦ θ :=
  rfl

/-- Coordinate access for `stackedTheta`. -/
@[simp]
theorem stackedTheta_apply {n p : ℕ} (θ : EuclideanSpace ℝ (Fin p)) (i : Fin n) (r : Fin p) :
    (stackedTheta (n := n) θ).ofLp (i, r) = θ.ofLp r :=
  rfl

/-- Stacked parameter estimate `Θ_k = col{θ_{k,1}, …, θ_{k,n}}`. -/
@[expose] noncomputable def stackedThetaEst {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin p) :=
  stackedVec fun i : Fin n ↦ thetaEst comm tp paramSet plant F fMin st0 ω k i

/-- Definitional unfolding of `stackedThetaEst`. -/
theorem stackedThetaEst_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    stackedThetaEst comm tp paramSet plant F fMin st0 ω k =
      stackedVec fun i : Fin n ↦ thetaEst comm tp paramSet plant F fMin st0 ω k i :=
  rfl

/-- Coordinate access for `stackedThetaEst`. -/
@[simp]
theorem stackedThetaEst_apply {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) (r : Fin p) :
    (stackedThetaEst comm tp paramSet plant F fMin st0 ω k).ofLp (i, r) =
      (thetaEst comm tp paramSet plant F fMin st0 ω k i).ofLp r :=
  rfl

/-- Stacked adaptation estimate `Ψ_{k+1} = col{ψ_{k+1,1}, …, ψ_{k+1,n}}`. -/
@[expose] noncomputable def stackedPsiEst {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin p) :=
  stackedVec fun i : Fin n ↦ psiEst comm tp paramSet plant F fMin st0 ω k i

/-- Definitional unfolding of `stackedPsiEst`. -/
theorem stackedPsiEst_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    stackedPsiEst comm tp paramSet plant F fMin st0 ω k =
      stackedVec fun i : Fin n ↦ psiEst comm tp paramSet plant F fMin st0 ω k i :=
  rfl

/-- Coordinate access for `stackedPsiEst`. -/
@[simp]
theorem stackedPsiEst_apply {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) (r : Fin p) :
    (stackedPsiEst comm tp paramSet plant F fMin st0 ω k).ofLp (i, r) =
      (psiEst comm tp paramSet plant F fMin st0 ω k i).ofLp r :=
  rfl

/-- Stacked parameter error `Θ̃_k = Θ_k - Θ`. -/
@[expose] noncomputable def stackedThetaErr {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin p) :=
  stackedThetaEst comm tp paramSet plant F fMin st0 ω k - stackedTheta plant.θ

/-- Definitional unfolding of `stackedThetaErr`. -/
theorem stackedThetaErr_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    stackedThetaErr comm tp paramSet plant F fMin st0 ω k =
      stackedThetaEst comm tp paramSet plant F fMin st0 ω k - stackedTheta plant.θ :=
  rfl

/-- Coordinate access for `stackedThetaErr`. -/
@[simp]
theorem stackedThetaErr_apply {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) (r : Fin p) :
    (stackedThetaErr comm tp paramSet plant F fMin st0 ω k).ofLp (i, r) =
      (thetaErr comm tp paramSet plant F fMin st0 ω k i).ofLp r :=
  rfl

/-- Stacked adaptation error `Ψ̃_{k+1} = Ψ_{k+1} - Θ`. -/
@[expose] noncomputable def stackedPsiErr {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin p) :=
  stackedPsiEst comm tp paramSet plant F fMin st0 ω k - stackedTheta plant.θ

/-- Definitional unfolding of `stackedPsiErr`. -/
theorem stackedPsiErr_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    stackedPsiErr comm tp paramSet plant F fMin st0 ω k =
      stackedPsiEst comm tp paramSet plant F fMin st0 ω k - stackedTheta plant.θ :=
  rfl

/-- Coordinate access for `stackedPsiErr`. -/
@[simp]
theorem stackedPsiErr_apply {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) (r : Fin p) :
    (stackedPsiErr comm tp paramSet plant F fMin st0 ω k).ofLp (i, r) =
      (psiErr comm tp paramSet plant F fMin st0 ω k i).ofLp r :=
  rfl

/-- Stacked noise vector `Ξ_{k+1} = col{ε_{k+1,1}, …, ε_{k+1,n}} ∈ ℝ^n`. -/
@[expose] noncomputable def stackedXi {Ω : Type*} {n p : ℕ}
    (tp : TamperingParams n) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (ω : Ω) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ epsNoise tp plant F ω k i

/-- Definitional unfolding of `stackedXi`. -/
theorem stackedXi_def {Ω : Type*} {n p : ℕ}
    (tp : TamperingParams n) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (ω : Ω) (k : ℕ) :
    stackedXi tp plant F ω k = WithLp.toLp 2 fun i : Fin n ↦ epsNoise tp plant F ω k i :=
  rfl

/-- Coordinate access for `stackedXi`. -/
@[simp]
theorem stackedXi_apply {Ω : Type*} {n p : ℕ}
    (tp : TamperingParams n) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (ω : Ω) (k : ℕ) (i : Fin n) :
    (stackedXi tp plant F ω k).ofLp i = epsNoise tp plant F ω k i :=
  rfl

/-- Stacked nonlinear mismatch vector `Γ_k = col{γ_{k,1}, …, γ_{k,n}} ∈ ℝ^n`. -/
@[expose] noncomputable def stackedGamma {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ gammaBias comm tp paramSet plant F fMin st0 ω k i

/-- Definitional unfolding of `stackedGamma`. -/
theorem stackedGamma_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    stackedGamma comm tp paramSet plant F fMin st0 ω k =
      WithLp.toLp 2 fun i : Fin n ↦ gammaBias comm tp paramSet plant F fMin st0 ω k i :=
  rfl

/-- Coordinate access for `stackedGamma`. -/
@[simp]
theorem stackedGamma_apply {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    (stackedGamma comm tp paramSet plant F fMin st0 ω k).ofLp i =
      gammaBias comm tp paramSet plant F fMin st0 ω k i :=
  rfl

/-- Block-diagonal matrix `diag{M_1, …, M_n}` indexed by `(node, coordinate) : Fin n × Fin p`. -/
@[expose] def blockDiagSquare {n p : ℕ} (M : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ :=
  Matrix.reindex (Equiv.prodComm (Fin p) (Fin n)) (Equiv.prodComm (Fin p) (Fin n))
    (Matrix.blockDiagonal M)

/-- Definitional unfolding of `blockDiagSquare`. -/
theorem blockDiagSquare_def {n p : ℕ} (M : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    blockDiagSquare M =
      Matrix.reindex (Equiv.prodComm (Fin p) (Fin n)) (Equiv.prodComm (Fin p) (Fin n))
        (Matrix.blockDiagonal M) :=
  rfl

/-- Entrywise evaluation of `blockDiagSquare`. -/
@[simp]
theorem blockDiagSquare_apply {n p : ℕ} (M : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin n) (r c : Fin p) :
    blockDiagSquare M (i, r) (j, c) = if i = j then M i r c else 0 := by
  simp [blockDiagSquare_def, Matrix.blockDiagonal_apply]

/-- Block-diagonal covariance matrix `𝒫_k = diag{P_{k,1}, …, P_{k,n}}`. -/
@[expose] noncomputable def blockP {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ :=
  blockDiagSquare fun i : Fin n ↦ matP comm tp paramSet plant F fMin st0 ω k i

/-- Definitional unfolding of `blockP`. -/
theorem blockP_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    blockP comm tp paramSet plant F fMin st0 ω k =
      blockDiagSquare fun i : Fin n ↦ matP comm tp paramSet plant F fMin st0 ω k i :=
  rfl

/-- Entrywise evaluation of `blockP`. -/
@[simp]
theorem blockP_apply {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i j : Fin n) (r c : Fin p) :
    blockP comm tp paramSet plant F fMin st0 ω k (i, r) (j, c) =
      if i = j then matP comm tp paramSet plant F fMin st0 ω k i r c else 0 := by
  simp [blockP_def]

/-- Block-diagonal intermediate covariance matrix `P̄_{k+1} = diag{P̄_{k+1,1}, …, P̄_{k+1,n}}`. -/
@[expose] noncomputable def blockBarP {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ :=
  blockDiagSquare fun i : Fin n ↦ barP comm tp paramSet plant F fMin st0 ω k i

/-- Definitional unfolding of `blockBarP`. -/
theorem blockBarP_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    blockBarP comm tp paramSet plant F fMin st0 ω k =
      blockDiagSquare fun i : Fin n ↦ barP comm tp paramSet plant F fMin st0 ω k i :=
  rfl

/-- Entrywise evaluation of `blockBarP`. -/
@[simp]
theorem blockBarP_apply {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i j : Fin n) (r c : Fin p) :
    blockBarP comm tp paramSet plant F fMin st0 ω k (i, r) (j, c) =
      if i = j then barP comm tp paramSet plant F fMin st0 ω k i r c else 0 := by
  simp [blockBarP_def]

/-- Diagonal gain matrix `a_k = diag{a_{k,1}, …, a_{k,n}}`. -/
@[expose] noncomputable def blockA {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ aGainAt comm tp paramSet plant F fMin st0 ω k i

/-- Definitional unfolding of `blockA`. -/
theorem blockA_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    blockA comm tp paramSet plant F fMin st0 ω k =
      Matrix.diagonal fun i : Fin n ↦ aGainAt comm tp paramSet plant F fMin st0 ω k i :=
  rfl

/-- Entrywise evaluation of `blockA`. -/
@[simp]
theorem blockA_apply {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i j : Fin n) :
    blockA comm tp paramSet plant F fMin st0 ω k i j =
      if i = j then aGainAt comm tp paramSet plant F fMin st0 ω k i else 0 := by
  simp [blockA_def, Matrix.diagonal_apply]

/-- Diagonal signed gain matrix `B = diag{β_1, …, β_n}`. -/
@[expose] noncomputable def blockB {n : ℕ} [NeZero n] (tp : TamperingParams n) (fMin : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ betaNode tp fMin i

/-- Definitional unfolding of `blockB`. -/
theorem blockB_def {n : ℕ} [NeZero n] (tp : TamperingParams n) (fMin : ℝ) :
    blockB tp fMin = Matrix.diagonal fun i : Fin n ↦ betaNode tp fMin i :=
  rfl

/-- Entrywise evaluation of `blockB`. -/
@[simp]
theorem blockB_apply {n : ℕ} [NeZero n] (tp : TamperingParams n) (fMin : ℝ) (i j : Fin n) :
    blockB tp fMin i j = if i = j then betaNode tp fMin i else 0 := by
  simp [blockB_def, Matrix.diagonal_apply]

/-- Block-diagonal regressor matrix `Φ_k = diag{φ_{k,1}, …, φ_{k,n}} ∈ ℝ^{(n × p) × n}`. -/
@[expose] def blockPhi {Ω : Type*} {n p : ℕ} (plant : LinearBinaryPlant Ω n p)
    (ω : Ω) (k : ℕ) :
    Matrix (Fin n × Fin p) (Fin n) ℝ :=
  Matrix.of fun (ir : Fin n × Fin p) (j : Fin n) ↦
    if ir.1 = j then (plant.φ k ir.1 ω).ofLp ir.2 else 0

/-- Definitional unfolding of `blockPhi`. -/
theorem blockPhi_def {Ω : Type*} {n p : ℕ} (plant : LinearBinaryPlant Ω n p)
    (ω : Ω) (k : ℕ) :
    blockPhi plant ω k =
      Matrix.of fun (ir : Fin n × Fin p) (j : Fin n) ↦
        if ir.1 = j then (plant.φ k ir.1 ω).ofLp ir.2 else 0 :=
  rfl

/-- Entrywise evaluation of `blockPhi`. -/
@[simp]
theorem blockPhi_apply {Ω : Type*} {n p : ℕ} (plant : LinearBinaryPlant Ω n p)
    (ω : Ω) (k : ℕ) (i j : Fin n) (r : Fin p) :
    blockPhi plant ω k (i, r) j = if i = j then (plant.φ k i ω).ofLp r else 0 :=
  rfl

/-- Lifted communication matrix `𝒜 = A ⊗ I_p ∈ ℝ^{(n × p) × (n × p)}`. -/
@[expose] def blockCommA {n : ℕ} (comm : CommunicationGraph n) (p : ℕ) :
    Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ :=
  Matrix.kronecker comm.A (1 : Matrix (Fin p) (Fin p) ℝ)

/-- Definitional unfolding of `blockCommA`. -/
theorem blockCommA_def {n : ℕ} (comm : CommunicationGraph n) (p : ℕ) :
    blockCommA comm p = Matrix.kronecker comm.A (1 : Matrix (Fin p) (Fin p) ℝ) :=
  rfl

/-- Entrywise evaluation of `blockCommA`. -/
@[simp]
theorem blockCommA_apply {n : ℕ} (comm : CommunicationGraph n) (p : ℕ)
    (i j : Fin n) (r c : Fin p) :
    blockCommA comm p (i, r) (j, c) = if r = c then comm.A i j else 0 := by
  simp [blockCommA_def, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-! ### Regret and Cooperative Excitation Quantities -/

/-- Symmetric part `(1 / 2) • (M + Mᵀ)` of a real square matrix `M`. -/
@[expose] noncomputable def symPart {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

/-- Definitional unfolding of `symPart`. -/
theorem symPart_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    symPart M = (1 / 2 : ℝ) • (M + Mᵀ) :=
  rfl

/-- `symPart M` equals `M` whenever `M` is symmetric. -/
@[simp]
theorem symPart_of_isSymm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) :
    symPart M = M := by
  rw [symPart_def, hM.eq, ← two_smul ℝ M, smul_smul]
  norm_num

/-- Hermitian property of `symPart M` for any real square matrix `M`. -/
theorem isHermitian_symPart {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (symPart M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [symPart_def, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul]
  ring

/-- Largest eigenvalue `λ_max` of the symmetric part of a real `d × d` matrix (`d ≥ 1`). -/
@[expose] noncomputable def realMaxEig {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (isHermitian_symPart M).eigenvalues₀ ⟨0, by simp [NeZero.pos d]⟩

/-- Definitional unfolding of `realMaxEig`. -/
theorem realMaxEig_def {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) ℝ) :
    realMaxEig M = (isHermitian_symPart M).eigenvalues₀ ⟨0, by simp [NeZero.pos d]⟩ :=
  rfl

/-- Smallest eigenvalue `λ_min` of the symmetric part of a real `d × d` matrix (`d ≥ 1`). -/
@[expose] noncomputable def realMinEig {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (isHermitian_symPart M).eigenvalues₀
    ⟨d - 1, by simp [Nat.sub_lt (NeZero.pos d) Nat.one_pos]⟩

/-- Definitional unfolding of `realMinEig`. -/
theorem realMinEig_def {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) ℝ) :
    realMinEig M =
      (isHermitian_symPart M).eigenvalues₀
        ⟨d - 1, by simp [Nat.sub_lt (NeZero.pos d) Nat.one_pos]⟩ :=
  rfl

/-- Instantaneous prediction regret `R_{k,i} = ⟪φ_{k,i}, θ̃_{k,i}⟫^2` at node `i` and step `k`. -/
@[expose] noncomputable def regretInst {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) : ℝ :=
  (inner ℝ (plant.φ k i ω) (thetaErr comm tp paramSet plant F fMin st0 ω k i)) ^ 2

/-- Definitional unfolding of `regretInst`. -/
theorem regretInst_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    regretInst comm tp paramSet plant F fMin st0 ω k i =
      (inner ℝ (plant.φ k i ω) (thetaErr comm tp paramSet plant F fMin st0 ω k i)) ^ 2 :=
  rfl

/-- Cumulative network regret `∑_{i=1}^n ∑_{k=0}^t R_{k,i}` up to horizon `t`. -/
@[expose] noncomputable def regretCumul {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (t : ℕ) : ℝ :=
  ∑ i : Fin n, ∑ k ∈ Finset.range (t + 1),
    regretInst comm tp paramSet plant F fMin st0 ω k i

/-- Definitional unfolding of `regretCumul`. -/
theorem regretCumul_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (t : ℕ) :
    regretCumul comm tp paramSet plant F fMin st0 ω t =
      ∑ i : Fin n, ∑ k ∈ Finset.range (t + 1),
        regretInst comm tp paramSet plant F fMin st0 ω k i :=
  rfl

/-- Cumulative excitation scale `r_t = max_{i} λ_max(P_{0,i}) + ∑_{i=1}^n ∑_{k=0}^t ‖φ_{k,i}‖^2`. -/
@[expose] noncomputable def excitLevel {Ω : Type*} {n p : ℕ} [NeZero n] [NeZero p]
    (plant : LinearBinaryPlant Ω n p)
    (P0 : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (ω : Ω) (t : ℕ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ realMaxEig (P0 i)) +
    ∑ i : Fin n, ∑ k ∈ Finset.range (t + 1), ‖plant.φ k i ω‖ ^ 2

/-- Definitional unfolding of `excitLevel`. -/
theorem excitLevel_def {Ω : Type*} {n p : ℕ} [NeZero n] [NeZero p]
    (plant : LinearBinaryPlant Ω n p)
    (P0 : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (ω : Ω) (t : ℕ) :
    excitLevel plant P0 ω t =
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ realMaxEig (P0 i)) +
        ∑ i : Fin n, ∑ k ∈ Finset.range (t + 1), ‖plant.φ k i ω‖ ^ 2 :=
  rfl

/-- Cooperative excitation minimum eigenvalue
`λ_min^{n,t} = λ_min(∑_j P_{0,j}⁻¹ + ∑_j ∑_{k=0}^{t - D(G) + 1} φ_{k,j} φ_{k,j}ᵀ)`. -/
@[expose] noncomputable def lambdaMinCooperative {Ω : Type*} {n p : ℕ} [NeZero p]
    (comm : CommunicationGraph n) (plant : LinearBinaryPlant Ω n p)
    (P0 : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (ω : Ω) (t : ℕ) : ℝ :=
  realMinEig
    ((∑ j : Fin n, (P0 j)⁻¹) +
      ∑ j : Fin n, ∑ k ∈ Finset.range (t + 1 - (graphDiameter comm.G - 1)),
        Matrix.vecMulVec (plant.φ k j ω).ofLp (plant.φ k j ω).ofLp)

/-- Definitional unfolding of `lambdaMinCooperative`. -/
theorem lambdaMinCooperative_def {Ω : Type*} {n p : ℕ} [NeZero p]
    (comm : CommunicationGraph n) (plant : LinearBinaryPlant Ω n p)
    (P0 : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (ω : Ω) (t : ℕ) :
    lambdaMinCooperative comm plant P0 ω t =
      realMinEig
        ((∑ j : Fin n, (P0 j)⁻¹) +
          ∑ j : Fin n, ∑ k ∈ Finset.range (t + 1 - (graphDiameter comm.G - 1)),
            Matrix.vecMulVec (plant.φ k j ω).ofLp (plant.φ k j ω).ofLp) :=
  rfl

end

end Papers.arxiv_2606_28913
