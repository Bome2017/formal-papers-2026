module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lucas S. Sibemberg,
   Alexander Van Werde, "Spectral graph clustering with inhomogeneous latent geometry",
   arXiv:2608.11321 (v1), https://arxiv.org/abs/2608.11321. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Block Latent-Space Model Definitions and Canonical Carriers

Core definitions for Avrachenkov, Sibemberg, and Van Werde,
*Spectral graph clustering with inhomogeneous latent geometry* (`arXiv:2608.11321v1`),
Sections 2–3 and Appendix A.1:

* `LatentSpaceModel`: compact connected latent space `X ⊆ ℝ^d` with full-support Borel
  probability measure `μ` (`Assumption 1`), symmetric measurable `[0, 1]`-valued kernel `K`
  that is `L²`-continuous in its first argument (`Assumption 2`), and positive degree function
  `∫ K(x, y) dμ(y) > 0` (`Assumption 3`).
* `MultiClusterModel` and `TwoClusterModel`: the general `k`-cluster (`k ≥ 2`) and two-cluster
  block latent-space models, together with `HasDistinctRows` (literal `Assumption 4`) and
  `HasNonProportionalRows` (the sharp repair for Appendix A).
* `kernelOp` and `blockKernelOp`: the Hilbert–Schmidt integral operators `𝕂` on `L²(X, μ)` and
  `𝔸̃` on `L²(X × Fin k, μ ⊗ Q)` built via `MeasureTheory.hilbertSchmidtIntegralCLM`.
* `edgeKernel` and `BlockLatentSpaceSample`: the conditional Bernoulli random-graph kernel and
  joint law `(μ ⊗ Q)^⊗n ⊗ₘ edgeKernel`, plus its canonical realization `canonicalSample`.
* `IsSuperLogSparsity`, `Aas`, and `TendstoInProb`: asymptotic probability predicates.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2608_11321

/-! ### 1. Latent Space Model and Multi-Cluster Block Model -/

/-- Latent space `(X, μ)` and symmetric kernel `K` satisfying Assumptions 1, 2, and the kernel
part of Assumption 3 (`main.tex`, Section 2.1). -/
structure LatentSpaceModel (d : ℕ) where
  /-- Dimension `d ≥ 1`. -/
  hd : 1 ≤ d
  /-- Compact connected latent subset `X ⊆ ℝ^d`. -/
  X : Set (EuclideanSpace ℝ (Fin d))
  /-- Compactness of `X` (Assumption 1). -/
  hX_compact : IsCompact X
  /-- Connectedness (including nonemptiness) of `X` (Assumption 1). -/
  hX_connected : IsConnected X
  /-- Borel probability measure `μ` on `X`. -/
  μ : Measure X
  /-- `μ` is a probability measure. -/
  hμ_prob : IsProbabilityMeasure μ
  /-- Full support `supp(μ) = X` (Assumption 1). -/
  hμ_openPos : μ.IsOpenPosMeasure
  /-- Symmetric measurable connection kernel `K : X × X → [0, 1]`. -/
  K : X → X → ℝ
  /-- Joint measurability of `K`. -/
  hK_meas : Measurable (Function.uncurry K)
  /-- `K` takes values in `[0, 1]`. -/
  hK_mem : ∀ x y : X, K x y ∈ Set.Icc (0 : ℝ) 1
  /-- Symmetry of `K`. -/
  hK_symm : ∀ x y : X, K x y = K y x
  /-- `L²`-continuity `x ↦ K(x, ·)` (Assumption 2). -/
  hK_cont : ∀ x : X, Tendsto (fun x' : X ↦ ∫ y : X, (K x y - K x' y) ^ 2 ∂μ) (nhds x) (nhds 0)
  /-- Positive expected degree `∫ K(x, y) dμ(y) > 0` for all `x ∈ X` (Assumption 3). -/
  hK_pos : ∀ x : X, 0 < ∫ y : X, K x y ∂μ

namespace LatentSpaceModel

variable {d : ℕ} (M : LatentSpaceModel d)

lemma compactSpace : CompactSpace M.X := isCompact_iff_compactSpace.mp M.hX_compact

lemma connectedSpace : ConnectedSpace M.X := isConnected_iff_connectedSpace.mp M.hX_connected

lemma nonempty : Nonempty M.X := M.hX_connected.nonempty.to_subtype

lemma K_nonneg (x y : M.X) : 0 ≤ M.K x y := (M.hK_mem x y).1

lemma K_le_one (x y : M.X) : M.K x y ≤ 1 := (M.hK_mem x y).2

lemma norm_K_le_one (x y : M.X) : ‖M.K x y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (M.K_nonneg x y)]
  exact M.K_le_one x y

lemma memLp_kernel : MemLp (Function.uncurry M.K) 2 (M.μ.prod M.μ) := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  refine MemLp.of_bound M.hK_meas.aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun p ↦ M.norm_K_le_one p.1 p.2

/-- The kernel `K` as an element of `L²(X × X, μ ⊗ μ)`. -/
noncomputable def kernelLp : Lp ℝ 2 (M.μ.prod M.μ) :=
  M.memLp_kernel.toLp (Function.uncurry M.K)

lemma kernelLp_def : M.kernelLp = M.memLp_kernel.toLp (Function.uncurry M.K) := by rfl

lemma coeFn_kernelLp : (M.kernelLp : M.X × M.X → ℝ) =ᵐ[M.μ.prod M.μ] Function.uncurry M.K :=
  M.memLp_kernel.coeFn_toLp

/-- The limiting integral operator `𝕂 : L²(X, μ) →L[ℝ] L²(X, μ)` (`main.tex`, Section 3). -/
noncomputable def kernelOp : Lp ℝ 2 M.μ →L[ℝ] Lp ℝ 2 M.μ :=
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  MeasureTheory.hilbertSchmidtIntegralCLM M.kernelLp

lemma kernelOp_def :
    let : IsProbabilityMeasure M.μ := M.hμ_prob
    M.kernelOp = MeasureTheory.hilbertSchmidtIntegralCLM M.kernelLp := by rfl

end LatentSpaceModel

/-- Pairwise distinct rows of `P` (literal Assumption 4, `ass: NontrivialApx`). -/
def HasDistinctRows {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∀ s t : Fin k, s ≠ t → P s ≠ P t

lemma hasDistinctRows_iff {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ} :
    HasDistinctRows P ↔ ∀ s t : Fin k, s ≠ t → P s ≠ P t := by rfl

/-- No row of `P` is a positive scalar multiple of another row of `P` (sharp repair of
`ass: NontrivialApx`). -/
def HasNonProportionalRows {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∀ s t : Fin k, s ≠ t → ∀ c : ℝ, 0 < c → P s ≠ c • P t

lemma hasNonProportionalRows_iff {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ} :
    HasNonProportionalRows P ↔ ∀ s t : Fin k, s ≠ t → ∀ c : ℝ, 0 < c → P s ≠ c • P t := by
  rfl

lemma HasNonProportionalRows.hasDistinctRows {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ}
    (h : HasNonProportionalRows P) : HasDistinctRows P := by
  intro s t hst heq
  exact h s t hst 1 one_pos (by simpa using heq)

/-- General `k`-cluster block latent-space model (`main.tex`, Appendix A.1). -/
structure MultiClusterModel (d k : ℕ) extends LatentSpaceModel d where
  /-- Number of clusters `k ≥ 2`. -/
  hk : 2 ≤ k
  /-- Symmetric `k × k` block probability matrix with entries in `[0, 1]`. -/
  P : Matrix (Fin k) (Fin k) ℝ
  /-- Symmetry of `P`. -/
  hP_symm : P.IsSymm
  /-- Entries of `P` lie in `[0, 1]`. -/
  hP_mem : ∀ i j : Fin k, P i j ∈ Set.Icc (0 : ℝ) 1
  /-- Cluster proportions `q₁, ..., q_k > 0`. -/
  q : Fin k → ℝ
  /-- Strict positivity of each cluster weight. -/
  hq_pos : ∀ i : Fin k, 0 < q i
  /-- Cluster proportions sum to `1`. -/
  hq_sum : ∑ i : Fin k, q i = 1

namespace MultiClusterModel

variable {d k : ℕ} (M : MultiClusterModel d k)

lemma P_nonneg (i j : Fin k) : 0 ≤ M.P i j := (M.hP_mem i j).1

lemma P_le_one (i j : Fin k) : M.P i j ≤ 1 := (M.hP_mem i j).2

lemma q_nonneg (i : Fin k) : 0 ≤ M.q i := (M.hq_pos i).le

lemma q_le_one (i : Fin k) : M.q i ≤ 1 := by
  have hle : M.q i ≤ ∑ j : Fin k, M.q j :=
    Finset.single_le_sum (fun j _ ↦ M.q_nonneg j) (Finset.mem_univ i)
  linarith [M.hq_sum]

/-- Weighted block matrix `P̃ = P diag(q₁, ..., q_k)` (`main.tex`, Appendix A.1). -/
def tildeP : Matrix (Fin k) (Fin k) ℝ := M.P * Matrix.diagonal M.q

@[simp]
lemma tildeP_apply (i j : Fin k) : M.tildeP i j = M.P i j * M.q j := by
  simp [tildeP, Matrix.mul_diagonal]

/-- Probability measure `Q` on `Fin k` with weights `q₁, ..., q_k`. -/
noncomputable def clusterMeasure : Measure (Fin k) :=
  Measure.sum fun i : Fin k ↦ ENNReal.ofReal (M.q i) • Measure.dirac i

lemma clusterMeasure_def :
    M.clusterMeasure = Measure.sum fun i : Fin k ↦ ENNReal.ofReal (M.q i) • Measure.dirac i := by
  rfl

lemma clusterMeasure_singleton (i : Fin k) :
    M.clusterMeasure {i} = ENNReal.ofReal (M.q i) := by
  rw [clusterMeasure, Measure.sum_apply _ (measurableSet_singleton i), tsum_fintype]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Set.indicator_of_notMem, hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

lemma isProbabilityMeasure_clusterMeasure : IsProbabilityMeasure M.clusterMeasure := by
  refine ⟨?_⟩
  rw [clusterMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ M.q_nonneg i), M.hq_sum, ENNReal.ofReal_one]

lemma integral_clusterMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin k → E) :
    ∫ i, f i ∂M.clusterMeasure = ∑ i : Fin k, M.q i • f i := by
  have hprob : IsProbabilityMeasure M.clusterMeasure := M.isProbabilityMeasure_clusterMeasure
  rw [clusterMeasure_def, integral_sum_measure]
  · rw [tsum_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (M.q_nonneg i)]
  · rw [← clusterMeasure_def]
    exact Integrable.of_finite

/-- Joint latent-position and cluster-label probability measure `μ ⊗ Q` on `X × Fin k`. -/
noncomputable def latentClusterMeasure : Measure (M.X × Fin k) :=
  M.μ.prod M.clusterMeasure

lemma latentClusterMeasure_def : M.latentClusterMeasure = M.μ.prod M.clusterMeasure := by rfl

lemma isProbabilityMeasure_latentClusterMeasure :
    IsProbabilityMeasure M.latentClusterMeasure := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  have : IsProbabilityMeasure M.clusterMeasure := M.isProbabilityMeasure_clusterMeasure
  exact Measure.prod.instIsProbabilityMeasure M.μ M.clusterMeasure

/-- Product kernel `𝒜((x₁, σ₁), (x₂, σ₂)) = K(x₁, x₂) P(σ₁, σ₂)` on `X × Fin k`. -/
def blockKernel (z₁ z₂ : M.X × Fin k) : ℝ :=
  M.K z₁.1 z₂.1 * M.P z₁.2 z₂.2

@[simp]
lemma blockKernel_apply (z₁ z₂ : M.X × Fin k) :
    M.blockKernel z₁ z₂ = M.K z₁.1 z₂.1 * M.P z₁.2 z₂.2 := by rfl

lemma blockKernel_nonneg (z₁ z₂ : M.X × Fin k) : 0 ≤ M.blockKernel z₁ z₂ :=
  mul_nonneg (M.hK_mem z₁.1 z₂.1).1 (M.P_nonneg z₁.2 z₂.2)

lemma blockKernel_le_one (z₁ z₂ : M.X × Fin k) : M.blockKernel z₁ z₂ ≤ 1 := by
  calc M.K z₁.1 z₂.1 * M.P z₁.2 z₂.2
      ≤ 1 * 1 := mul_le_mul (M.hK_mem _ _).2 (M.P_le_one _ _) (M.P_nonneg _ _) zero_le_one
    _ = 1 := one_mul 1

lemma blockKernel_symm (z₁ z₂ : M.X × Fin k) : M.blockKernel z₁ z₂ = M.blockKernel z₂ z₁ := by
  simp only [blockKernel, M.hK_symm z₁.1 z₂.1]
  have hsym : M.P z₁.2 z₂.2 = M.P z₂.2 z₁.2 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun M.hP_symm z₂.2) z₁.2
  rw [hsym]

lemma measurable_blockKernel : Measurable (Function.uncurry M.blockKernel) := by
  have h1 : Measurable (fun p : (M.X × Fin k) × (M.X × Fin k) ↦ M.K p.1.1 p.2.1) :=
    M.hK_meas.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable (fun p : (M.X × Fin k) × (M.X × Fin k) ↦ M.P p.1.2 p.2.2) :=
    (measurable_of_finite (Function.uncurry M.P)).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  exact h1.mul h2

lemma memLp_blockKernel :
    MemLp (Function.uncurry M.blockKernel) 2
      (M.latentClusterMeasure.prod M.latentClusterMeasure) := by
  have : IsProbabilityMeasure M.latentClusterMeasure := M.isProbabilityMeasure_latentClusterMeasure
  refine MemLp.of_bound M.measurable_blockKernel.aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun p ↦ ?_
  change ‖M.blockKernel p.1 p.2‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (M.blockKernel_nonneg p.1 p.2)]
  exact M.blockKernel_le_one p.1 p.2

/-- The product kernel `𝒜` as an element of `L²((X × Fin k)², (μ ⊗ Q)²).` -/
noncomputable def blockKernelLp :
    Lp ℝ 2 (M.latentClusterMeasure.prod M.latentClusterMeasure) :=
  M.memLp_blockKernel.toLp (Function.uncurry M.blockKernel)

lemma blockKernelLp_def :
    M.blockKernelLp = M.memLp_blockKernel.toLp (Function.uncurry M.blockKernel) := by rfl

lemma coeFn_blockKernelLp :
    (M.blockKernelLp : (M.X × Fin k) × (M.X × Fin k) → ℝ) =ᵐ[
      M.latentClusterMeasure.prod M.latentClusterMeasure]
      Function.uncurry M.blockKernel :=
  M.memLp_blockKernel.coeFn_toLp

/-- The limiting integral operator `𝔸̃ : L²(X × Fin k, μ ⊗ Q) →L[ℝ] L²(X × Fin k, μ ⊗ Q)`
(`main.tex`, eq. (6) and Appendix A.2). -/
noncomputable def blockKernelOp :
    Lp ℝ 2 M.latentClusterMeasure →L[ℝ] Lp ℝ 2 M.latentClusterMeasure :=
  have : IsProbabilityMeasure M.latentClusterMeasure := M.isProbabilityMeasure_latentClusterMeasure
  MeasureTheory.hilbertSchmidtIntegralCLM M.blockKernelLp

lemma blockKernelOp_def :
    let : IsProbabilityMeasure M.latentClusterMeasure :=
      M.isProbabilityMeasure_latentClusterMeasure
    M.blockKernelOp = MeasureTheory.hilbertSchmidtIntegralCLM M.blockKernelLp := by rfl

end MultiClusterModel

/-- Two-cluster block latent-space model (`main.tex`, Section 2, eq. (1) and Assumption 3). -/
structure TwoClusterModel (d : ℕ) extends LatentSpaceModel d where
  /-- Intra-cluster connection constant `a ∈ [0, 1]`. -/
  a : ℝ
  /-- Inter-cluster connection constant `b ∈ [0, 1]`. -/
  b : ℝ
  /-- `a ∈ [0, 1]`. -/
  ha : a ∈ Set.Icc (0 : ℝ) 1
  /-- `b ∈ [0, 1]`. -/
  hb : b ∈ Set.Icc (0 : ℝ) 1
  /-- `a + b > 0` (Assumption 3). -/
  hab_pos : 0 < a + b
  /-- `a - b ≠ 0` (Assumption 3). -/
  hab_ne : a - b ≠ 0

namespace TwoClusterModel

variable {d : ℕ} (M : TwoClusterModel d)

/-- The symmetric `2 × 2` matrix `P = [[a, b], [b, a]]` (`main.tex`, eq. (1)). -/
def blockMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![M.a, M.b; M.b, M.a]

@[simp]
lemma blockMatrix_zero_zero : M.blockMatrix 0 0 = M.a := by rfl

@[simp]
lemma blockMatrix_zero_one : M.blockMatrix 0 1 = M.b := by rfl

@[simp]
lemma blockMatrix_one_zero : M.blockMatrix 1 0 = M.b := by rfl

@[simp]
lemma blockMatrix_one_one : M.blockMatrix 1 1 = M.a := by rfl

/-- Canonical embedding of a `TwoClusterModel` into `MultiClusterModel d 2` with uniform
cluster weights `(1/2, 1/2)`. -/
noncomputable def toMultiCluster : MultiClusterModel d 2 where
  toLatentSpaceModel := M.toLatentSpaceModel
  hk := le_rfl
  P := M.blockMatrix
  hP_symm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blockMatrix]
  hP_mem := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [blockMatrix, M.ha, M.hb]
  q := fun _ ↦ (1 / 2 : ℝ)
  hq_pos := fun _ ↦ by norm_num
  hq_sum := by norm_num

@[simp]
lemma toMultiCluster_P : M.toMultiCluster.P = M.blockMatrix := by rfl

@[simp]
lemma toMultiCluster_q (i : Fin 2) : M.toMultiCluster.q i = 1 / 2 := by rfl

@[simp]
lemma toMultiCluster_toLatentSpaceModel :
    M.toMultiCluster.toLatentSpaceModel = M.toLatentSpaceModel := by rfl

/-- The two-cluster matrix `[[a, b], [b, a]]` with `a, b ≥ 0`, `a + b > 0`, `a - b ≠ 0` satisfies
the sharp non-proportional-rows condition. -/
lemma hasNonProportionalRows : HasNonProportionalRows M.toMultiCluster.P := by
  intro s t hst c hc heq
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  simp only [Pi.smul_apply, smul_eq_mul, toMultiCluster_P] at h0 h1
  fin_cases s <;> fin_cases t
  · exact hst rfl
  · change M.a = c * M.b at h0
    change M.b = c * M.a at h1
    have hcsq : c * (M.a ^ 2 - M.b ^ 2) = 0 := by linear_combination M.b * h0 - M.a * h1
    have hdiff : (M.a - M.b) * (M.a + M.b) = 0 := by
      rcases mul_eq_zero.mp hcsq with hc0 | h0'
      · linarith
      · linarith
    rcases mul_eq_zero.mp hdiff with h | h
    · exact M.hab_ne h
    · linarith [M.hab_pos]
  · change M.b = c * M.a at h0
    change M.a = c * M.b at h1
    have hcsq : c * (M.a ^ 2 - M.b ^ 2) = 0 := by linear_combination M.b * h1 - M.a * h0
    have hdiff : (M.a - M.b) * (M.a + M.b) = 0 := by
      rcases mul_eq_zero.mp hcsq with hc0 | h0'
      · linarith
      · linarith
    rcases mul_eq_zero.mp hdiff with h | h
    · exact M.hab_ne h
    · linarith [M.hab_pos]
  · exact hst rfl

lemma hasDistinctRows : HasDistinctRows M.toMultiCluster.P :=
  M.hasNonProportionalRows.hasDistinctRows

end TwoClusterModel

/-! ### 2. Conditional Random-Graph Edge Kernel and Block Latent-Space Sample -/

/-- Upper-triangular vertex pairs `{(v, w) : v < w}` for an `n`-vertex simple graph. -/
abbrev UpperPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Symmetric zero-diagonal `{0, 1}` adjacency matrix associated with upper-triangular edge bits. -/
def upperEdgesToAdj (n : ℕ) (e : UpperPair n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun v w ↦
    if h : v < w then if e ⟨(v, w), h⟩ then 1 else 0
    else if h' : w < v then if e ⟨(w, v), h'⟩ then 1 else 0
    else 0

lemma upperEdgesToAdj_isSymm (n : ℕ) (e : UpperPair n → Bool) :
    (upperEdgesToAdj n e).IsSymm := by
  ext v w
  simp only [Matrix.transpose_apply, upperEdgesToAdj, Matrix.of_apply]
  rcases lt_trichotomy v w with h | rfl | h
  · simp [h, not_lt.mpr h.le]
  · simp
  · simp [h, not_lt.mpr h.le]

lemma upperEdgesToAdj_diag (n : ℕ) (e : UpperPair n → Bool) (v : Fin n) :
    upperEdgesToAdj n e v v = 0 := by
  simp [upperEdgesToAdj]

lemma upperEdgesToAdj_of_lt {n : ℕ} (e : UpperPair n → Bool) {v w : Fin n} (h : v < w) :
    upperEdgesToAdj n e v w = if e ⟨(v, w), h⟩ then 1 else 0 := by
  simp [upperEdgesToAdj, h]

lemma measurable_upperEdgesToAdj (n : ℕ) : Measurable (upperEdgesToAdj n) :=
  measurable_of_finite _

/-- Conditional expectation matrix `𝔼[A | X, σ]` (`main.tex`, eq. (16) and (37)). -/
def condExpAdj {d k : ℕ} (M : MultiClusterModel d k) (ρ : ℝ) {n : ℕ}
    (z : Fin n → M.X × Fin k) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun v w ↦ if v = w then 0 else ρ * M.blockKernel (z v) (z w)

@[simp]
lemma condExpAdj_apply {d k : ℕ} (M : MultiClusterModel d k) (ρ : ℝ) {n : ℕ}
    (z : Fin n → M.X × Fin k) (v w : Fin n) :
    condExpAdj M ρ z v w = if v = w then 0 else ρ * M.blockKernel (z v) (z w) := by rfl

lemma condExpAdj_isSymm {d k : ℕ} (M : MultiClusterModel d k) (ρ : ℝ) {n : ℕ}
    (z : Fin n → M.X × Fin k) : (condExpAdj M ρ z).IsSymm := by
  ext v w
  simp only [Matrix.transpose_apply, condExpAdj, Matrix.of_apply, eq_comm]
  split_ifs with h
  · rfl
  · rw [M.blockKernel_symm]

lemma measurable_condExpAdj {d k : ℕ} (M : MultiClusterModel d k) (ρ : ℝ) (n : ℕ) :
    Measurable (condExpAdj M ρ (n := n)) := by
  refine Measurable.of_eval_matrix _ fun v w ↦ ?_
  by_cases hvw : v = w
  · simp [condExpAdj, hvw]
  · simp only [condExpAdj, Matrix.of_apply, hvw, ↓reduceIte]
    have hker : Measurable (fun x : Fin n → M.X × Fin k ↦ M.blockKernel (x v) (x w)) := by
      have hpair : Measurable (fun x : Fin n → M.X × Fin k ↦ (x v, x w)) :=
        (measurable_pi_apply v).prodMk (measurable_pi_apply w)
      exact M.measurable_blockKernel.comp hpair
    exact measurable_const.mul hker

/-- Edge probability `ρ · K(X_v, X_w) · P(σ_v, σ_w)` as an element of `Set.Icc (0 : ℝ) 1`. -/
def edgeProbI {d k : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (z : Fin n → M.X × Fin k)
    (p : UpperPair n) : Set.Icc (0 : ℝ) 1 :=
  ⟨ρ * M.blockKernel (z p.1.1) (z p.1.2),
    mul_nonneg hρ.1 (M.blockKernel_nonneg _ _),
    by
      calc ρ * M.blockKernel (z p.1.1) (z p.1.2)
          ≤ 1 * 1 := mul_le_mul hρ.2 (M.blockKernel_le_one _ _)
            (M.blockKernel_nonneg _ _) zero_le_one
        _ = 1 := one_mul 1⟩

@[simp]
lemma edgeProbI_coe {d k : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (z : Fin n → M.X × Fin k) (p : UpperPair n) :
    (edgeProbI M hρ z p : ℝ) = ρ * M.blockKernel (z p.1.1) (z p.1.2) := by rfl

/-- Independent Bernoulli product measure on upper-triangular edge bits given `(X, σ)`. -/
noncomputable def edgeBitsMeasure {d k : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (z : Fin n → M.X × Fin k) :
    Measure (UpperPair n → Bool) :=
  Measure.pi fun p : UpperPair n ↦ bernoulliMeasure true false (edgeProbI M hρ z p)

lemma edgeBitsMeasure_def {d k : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (z : Fin n → M.X × Fin k) :
    edgeBitsMeasure M hρ n z =
      Measure.pi fun p : UpperPair n ↦ bernoulliMeasure true false (edgeProbI M hρ z p) := by
  rfl

lemma isProbabilityMeasure_edgeBitsMeasure {d k : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (z : Fin n → M.X × Fin k) :
    IsProbabilityMeasure (edgeBitsMeasure M hρ n z) := by
  have : ∀ p : UpperPair n,
      IsProbabilityMeasure (bernoulliMeasure true false (edgeProbI M hρ z p)) := fun p ↦ by
    refine ⟨?_⟩
    rw [bernoulliMeasure_apply_of_mem_of_mem _ MeasurableSet.univ (Set.mem_univ _) (Set.mem_univ _)]
  exact Measure.pi.instIsProbabilityMeasure _

private lemma measurable_edgeBitsMeasure_singleton {d k : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (e : UpperPair n → Bool) :
    Measurable fun z : Fin n → M.X × Fin k ↦ edgeBitsMeasure M hρ n z {e} := by
  have hpi : ∀ z : Fin n → M.X × Fin k,
      edgeBitsMeasure M hρ n z {e} =
        ∏ p : UpperPair n,
          bernoulliMeasure true false (edgeProbI M hρ z p) {e p} := by
    intro z
    have hsing : ({e} : Set (UpperPair n → Bool)) = Set.univ.pi fun p ↦ {e p} := by
      ext f
      simp [funext_iff]
    rw [hsing, edgeBitsMeasure, Measure.pi_pi]
  simp_rw [hpi]
  refine Finset.measurable_prod Finset.univ fun p _ ↦ ?_
  have hker : Measurable fun z : Fin n → M.X × Fin k ↦ M.blockKernel (z p.1.1) (z p.1.2) := by
    have hpair : Measurable (fun z : Fin n → M.X × Fin k ↦ (z p.1.1, z p.1.2)) :=
      (measurable_pi_apply p.1.1).prodMk (measurable_pi_apply p.1.2)
    exact M.measurable_blockKernel.comp hpair
  have hmeas_p : Measurable fun z : Fin n → M.X × Fin k ↦ (edgeProbI M hρ z p : ℝ) :=
    measurable_const.mul hker
  cases e p
  · have hval : ∀ z, bernoulliMeasure true false (edgeProbI M hρ z p) {false} =
        ENNReal.ofReal (1 - (edgeProbI M hρ z p : ℝ)) := by
      intro z
      rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) rfl]
      rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr (edgeProbI M hρ z p).2.2)]
      rfl
    simp_rw [hval]
    exact (measurable_const.sub hmeas_p).ennreal_ofReal
  · have hval : ∀ z, bernoulliMeasure true false (edgeProbI M hρ z p) {true} =
        ENNReal.ofReal (edgeProbI M hρ z p : ℝ) := by
      intro z
      rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)]
      rw [ENNReal.ofReal_eq_coe_nnreal (edgeProbI M hρ z p).2.1]
      rfl
    simp_rw [hval]
    exact hmeas_p.ennreal_ofReal

/-- Markov kernel sampling upper-triangular edge bits conditionally independently given `(X, σ)`. -/
noncomputable def edgeBitsKernel {d k : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    Kernel (Fin n → M.X × Fin k) (UpperPair n → Bool) where
  toFun := edgeBitsMeasure M hρ n
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    have hsum : ∀ z, edgeBitsMeasure M hρ n z s =
        ∑ e ∈ s.toFinite.toFinset, edgeBitsMeasure M hρ n z {e} := by
      intro z
      rw [← measure_biUnion_finset (fun e _ e' _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ _ ↦ measurableSet_singleton _)]
      congr 1
      ext x
      simp
    simp_rw [hsum]
    exact Finset.measurable_sum _ fun e _ ↦ measurable_edgeBitsMeasure_singleton M hρ n e

lemma isMarkovKernel_edgeBitsKernel {d k : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    IsMarkovKernel (edgeBitsKernel M hρ n) :=
  ⟨fun z ↦ isProbabilityMeasure_edgeBitsMeasure M hρ n z⟩

/-- Markov kernel sampling the symmetric adjacency matrix `A` conditionally given `(X, σ)`
(`main.tex`, eq. (2)–(3) and (36)). -/
noncomputable def edgeKernel {d k : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    Kernel (Fin n → M.X × Fin k) (Matrix (Fin n) (Fin n) ℝ) :=
  (edgeBitsKernel M hρ n).map (upperEdgesToAdj n)

lemma edgeKernel_apply {d k : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (z : Fin n → M.X × Fin k) :
    edgeKernel M hρ n z = (edgeBitsMeasure M hρ n z).map (upperEdgesToAdj n) := by
  rw [edgeKernel, Kernel.map_apply _ (measurable_upperEdgesToAdj n)]
  rfl

lemma isMarkovKernel_edgeKernel {d k : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    IsMarkovKernel (edgeKernel M hρ n) := by
  have : IsMarkovKernel (edgeBitsKernel M hρ n) := isMarkovKernel_edgeBitsKernel M hρ n
  unfold edgeKernel
  exact Kernel.IsMarkovKernel.map (edgeBitsKernel M hρ n) (measurable_upperEdgesToAdj n)

/-- Product law `(μ ⊗ Q)^⊗n` of the `n` i.i.d. latent-position / cluster-label pairs. -/
noncomputable def latentClusterPiMeasure {d k : ℕ} (M : MultiClusterModel d k) (n : ℕ) :
    Measure (Fin n → M.X × Fin k) :=
  Measure.pi fun _ : Fin n ↦ M.latentClusterMeasure

lemma latentClusterPiMeasure_def {d k : ℕ} (M : MultiClusterModel d k) (n : ℕ) :
    latentClusterPiMeasure M n = Measure.pi fun _ : Fin n ↦ M.latentClusterMeasure := by rfl

lemma isProbabilityMeasure_latentClusterPiMeasure {d k : ℕ} (M : MultiClusterModel d k) (n : ℕ) :
    IsProbabilityMeasure (latentClusterPiMeasure M n) := by
  have : IsProbabilityMeasure M.latentClusterMeasure := M.isProbabilityMeasure_latentClusterMeasure
  unfold latentClusterPiMeasure
  infer_instance

/-- Joint law of `((X_v, σ_v)_{v=1}^n, A)` in the `k`-cluster block latent-space model. -/
noncomputable def jointModelMeasure {d k : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    Measure ((Fin n → M.X × Fin k) × Matrix (Fin n) (Fin n) ℝ) :=
  (latentClusterPiMeasure M n).compProd (edgeKernel M hρ n)

lemma jointModelMeasure_def {d k : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    jointModelMeasure M hρ n = (latentClusterPiMeasure M n).compProd (edgeKernel M hρ n) := by rfl

lemma isProbabilityMeasure_jointModelMeasure {d k : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    IsProbabilityMeasure (jointModelMeasure M hρ n) := by
  have : IsProbabilityMeasure (latentClusterPiMeasure M n) :=
    isProbabilityMeasure_latentClusterPiMeasure M n
  have : IsMarkovKernel (edgeKernel M hρ n) := isMarkovKernel_edgeKernel M hρ n
  unfold jointModelMeasure
  infer_instance

/-- A sequence of random samples `(X, σ, A)` drawn from the `k`-cluster block latent-space model
with sparsity sequence `ρ_n ∈ [0, 1]` on measurable spaces `Ω n`. -/
structure BlockLatentSpaceSample {d k : ℕ} (M : MultiClusterModel d k) (ρ : ℕ → ℝ)
    (hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1) (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] where
  /-- Probability measure `P_n` on `Ω n`. -/
  prob : ∀ n, Measure (Ω n)
  /-- `P_n` is a probability measure. -/
  instProb : ∀ n, IsProbabilityMeasure (prob n)
  /-- Random latent positions `X_1, ..., X_n ∈ X`. -/
  X_rv : ∀ n, Fin n → Ω n → M.X
  /-- Random cluster labels `σ_1, ..., σ_n ∈ Fin k`. -/
  label : ∀ n, Fin n → Ω n → Fin k
  /-- Random symmetric adjacency matrix `A ∈ {0, 1}^{n × n}`. -/
  A : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ
  /-- Measurability of `X_rv`. -/
  h_meas_X : ∀ n v, Measurable (X_rv n v)
  /-- Measurability of `label`. -/
  h_meas_label : ∀ n v, Measurable (label n v)
  /-- Measurability of `A`. -/
  h_meas_A : ∀ n, Measurable (A n)
  /-- Joint distribution matches `(μ ⊗ Q)^⊗n ⊗ₘ edgeKernel`. -/
  h_law : ∀ n, (prob n).map (fun ω ↦ (fun v ↦ (X_rv n v ω, label n v ω), A n ω)) =
      jointModelMeasure M (hρ n) n

/-- Canonical probability-space realization of `BlockLatentSpaceSample` via `jointModelMeasure`. -/
noncomputable def canonicalSample {d k : ℕ} (M : MultiClusterModel d k) (ρ : ℕ → ℝ)
    (hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1) :
    BlockLatentSpaceSample M ρ hρ
      (fun n ↦ (Fin n → M.X × Fin k) × Matrix (Fin n) (Fin n) ℝ) where
  prob n := jointModelMeasure M (hρ n) n
  instProb n := isProbabilityMeasure_jointModelMeasure M (hρ n) n
  X_rv _ v ω := (ω.1 v).1
  label _ v ω := (ω.1 v).2
  A _ ω := ω.2
  h_meas_X _ v := measurable_fst.comp ((measurable_pi_apply v).comp measurable_fst)
  h_meas_label _ v := measurable_snd.comp ((measurable_pi_apply v).comp measurable_fst)
  h_meas_A _ := measurable_snd
  h_law n := by
    have hid : (fun ω : (Fin n → M.X × Fin k) × Matrix (Fin n) (Fin n) ℝ ↦
        (fun v ↦ ((ω.1 v).1, (ω.1 v).2), ω.2)) = id := by
      ext ω : 1
      cases ω
      rfl
    rw [hid, Measure.map_id]

namespace BlockLatentSpaceSample

variable {d k : ℕ} {M : MultiClusterModel d k} {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample M ρ hρ Ω)

/-- Combined latent-position and cluster-label tuple `Z_n(ω) = (X_v(ω), σ_v(ω))_v`. -/
def Z (n : ℕ) (ω : Ω n) : Fin n → M.X × Fin k :=
  fun v ↦ (S.X_rv n v ω, S.label n v ω)

lemma Z_def (n : ℕ) (ω : Ω n) : S.Z n ω = fun v ↦ (S.X_rv n v ω, S.label n v ω) := by rfl

@[simp]
lemma Z_apply (n : ℕ) (ω : Ω n) (v : Fin n) : S.Z n ω v = (S.X_rv n v ω, S.label n v ω) := by rfl

lemma measurable_Z (n : ℕ) : Measurable (S.Z n) := by
  rw [measurable_pi_iff]
  intro v
  exact (S.h_meas_X n v).prodMk (S.h_meas_label n v)

lemma map_Z_eq (n : ℕ) : (S.prob n).map (S.Z n) = latentClusterPiMeasure M n := by
  have : IsProbabilityMeasure (latentClusterPiMeasure M n) :=
    isProbabilityMeasure_latentClusterPiMeasure M n
  have : IsMarkovKernel (edgeKernel M (hρ n) n) := isMarkovKernel_edgeKernel M (hρ n) n
  have hZ : S.Z n = Prod.fst ∘ fun ω ↦ (S.Z n ω, S.A n ω) := rfl
  have hZA : (fun ω ↦ (S.Z n ω, S.A n ω)) =
      (fun ω ↦ (fun v ↦ (S.X_rv n v ω, S.label n v ω), S.A n ω)) := rfl
  rw [hZ, ← Measure.map_map measurable_fst ((S.measurable_Z n).prodMk (S.h_meas_A n)),
    hZA, S.h_law n, jointModelMeasure]
  exact Measure.fst_compProd (latentClusterPiMeasure M n) (edgeKernel M (hρ n) n)

/-- Transfer of probabilities of measurable events on `(Z, A)` to `jointModelMeasure`. -/
lemma prob_preimage_eq (n : ℕ) {E : Set ((Fin n → M.X × Fin k) × Matrix (Fin n) (Fin n) ℝ)}
    (hE : MeasurableSet E) :
    S.prob n {ω | (S.Z n ω, S.A n ω) ∈ E} = jointModelMeasure M (hρ n) n E := by
  have hZA : (fun ω ↦ (S.Z n ω, S.A n ω)) =
      (fun ω ↦ (fun v ↦ (S.X_rv n v ω, S.label n v ω), S.A n ω)) := rfl
  rw [← S.h_law n, ← hZA, Measure.map_apply ((S.measurable_Z n).prodMk (S.h_meas_A n)) hE]
  rfl

/-- Almost surely the adjacency matrix `S.A n` is symmetric with zero diagonal. -/
lemma ae_isSymm_A (n : ℕ) : ∀ᵐ ω ∂(S.prob n), (S.A n ω).IsSymm := by
  have : IsProbabilityMeasure (latentClusterPiMeasure M n) :=
    isProbabilityMeasure_latentClusterPiMeasure M n
  have : IsMarkovKernel (edgeKernel M (hρ n) n) := isMarkovKernel_edgeKernel M (hρ n) n
  let E : Set ((Fin n → M.X × Fin k) × Matrix (Fin n) (Fin n) ℝ) := {p | p.2.IsSymm}
  have hE_meas : MeasurableSet E := by
    have hEq : E = ⋂ v : Fin n, ⋂ w : Fin n, {p | p.2 w v = p.2 v w} := by
      ext ⟨z, A⟩
      simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsSymm]
      constructor
      · intro h v w
        exact congrFun (congrFun h v) w
      · intro h
        ext v w
        exact h v w
    rw [hEq]
    refine MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun w ↦ ?_
    exact measurableSet_eq_fun
      (Measurable.eval_matrix measurable_snd)
      (Measurable.eval_matrix measurable_snd)
  rw [ae_iff]
  change S.prob n {ω | (S.Z n ω, S.A n ω) ∈ Eᶜ} = 0
  rw [S.prob_preimage_eq n hE_meas.compl, jointModelMeasure,
    Measure.compProd_apply hE_meas.compl]
  have hzero : ∀ z : Fin n → M.X × Fin k,
      edgeKernel M (hρ n) n z (Prod.mk z ⁻¹' Eᶜ) = 0 := by
    intro z
    rw [edgeKernel_apply, Measure.map_apply (measurable_upperEdgesToAdj n)
      (measurable_prodMk_left hE_meas.compl)]
    have hempty : upperEdgesToAdj n ⁻¹' (Prod.mk z ⁻¹' Eᶜ) = ∅ := by
      ext e
      simp [E, upperEdgesToAdj_isSymm]
    rw [hempty, measure_empty]
  simp_rw [hzero]
  simp

end BlockLatentSpaceSample

/-! ### 3. Sparsity Condition and Asymptotic Probability Predicates -/

/-- Superlogarithmic sparsity condition `ρ_n = ω(ln(n) / n)` (`main.tex`, Proposition 1). -/
def IsSuperLogSparsity (ρ : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (n : ℝ) * ρ n / Real.log n) atTop atTop

lemma isSuperLogSparsity_iff {ρ : ℕ → ℝ} :
    IsSuperLogSparsity ρ ↔ Tendsto (fun n : ℕ ↦ (n : ℝ) * ρ n / Real.log n) atTop atTop := by
  rfl

lemma IsSuperLogSparsity.eventually_pos {ρ : ℕ → ℝ} (hρ : IsSuperLogSparsity ρ) :
    ∀ᶠ n : ℕ in atTop, 0 < ρ n := by
  have h1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) < (n : ℝ) * ρ n / Real.log n :=
    hρ.eventually (eventually_gt_atTop 1)
  filter_upwards [h1, eventually_ge_atTop 3] with n hn h3
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hnum : 0 < (n : ℝ) * ρ n := by
    have := (lt_div_iff₀ hlog_pos).mp hn
    linarith
  exact pos_of_mul_pos_right hnum hn_pos.le

/-- Asymptotically almost surely (`a.a.s.`): `P_n(E_n) → 1` as `n → ∞`. -/
def Aas {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (E : ∀ n, Set (Ω n)) : Prop :=
  Tendsto (fun n ↦ (P n).real (E n)) atTop (nhds 1)

lemma aas_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {E : ∀ n, Set (Ω n)} :
    Aas P E ↔ Tendsto (fun n ↦ (P n).real (E n)) atTop (nhds 1) := by rfl

/-- Convergence in probability of real-valued random variables `f_n → L`. -/
def TendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (f : ∀ n, Ω n → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ |f n ω - L|}) atTop (nhds 0)

lemma tendstoInProb_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {f : ∀ n, Ω n → ℝ} {L : ℝ} :
    TendstoInProb P f L ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ |f n ω - L|}) atTop (nhds 0) := by
  rfl

lemma Aas.mono {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [hP : ∀ n, IsProbabilityMeasure (P n)]
    {E F : ∀ n, Set (Ω n)} (hE : Aas P E) (hEF : ∀ᶠ n in atTop, E n ⊆ F n) :
    Aas P F := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hE tendsto_const_nhds ?_ ?_
  · filter_upwards [hEF] with n hn
    have := hP n
    exact measureReal_mono hn
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have := hP n
    calc (P n).real (F n) ≤ (P n).real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ

lemma Aas.inter {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [hP : ∀ n, IsProbabilityMeasure (P n)]
    {E F : ∀ n, Set (Ω n)} (hE : Aas P E) (hF : Aas P F)
    (hFm : ∀ n, MeasurableSet (F n)) :
    Aas P (fun n ↦ E n ∩ F n) := by
  have hlow : Tendsto (fun n ↦ (P n).real (E n) + (P n).real (F n) - 1) atTop (nhds 1) := by
    have h1 := (hE.add hF).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [show (1 : ℝ) + 1 - 1 = 1 by norm_num] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have := hP n
    have hsplit : (P n).real (E n) = (P n).real (E n ∩ F n) + (P n).real (E n \ F n) := by
      have := measureReal_inter_add_sdiff (μ := P n) (s := E n) (hFm n)
      linarith
    have hdiff : (P n).real (E n \ F n) ≤ 1 - (P n).real (F n) := by
      have hsub : E n \ F n ⊆ (F n)ᶜ := fun _ hx ↦ hx.2
      calc (P n).real (E n \ F n)
          ≤ (P n).real (F n)ᶜ := measureReal_mono hsub
        _ = 1 - (P n).real (F n) := probReal_compl_eq_one_sub (hFm n)
    linarith
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have := hP n
    calc (P n).real (E n ∩ F n) ≤ (P n).real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ

lemma Aas.of_compl_tendsto_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [hP : ∀ n, IsProbabilityMeasure (P n)]
    {E : ∀ n, Set (Ω n)} (hEm : ∀ n, MeasurableSet (E n))
    (hcompl : Tendsto (fun n ↦ (P n).real (E n)ᶜ) atTop (nhds 0)) :
    Aas P E := by
  have h1 : Tendsto (fun n ↦ 1 - (P n).real (E n)ᶜ) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl
    simpa only [sub_zero] using h
  refine h1.congr fun n ↦ ?_
  have := hP n
  have := probReal_compl_eq_one_sub (μ := P n) (hEm n)
  linarith

lemma Aas.compl_tendsto_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [hP : ∀ n, IsProbabilityMeasure (P n)]
    {E : ∀ n, Set (Ω n)} (hEm : ∀ n, MeasurableSet (E n))
    (hE : Aas P E) :
    Tendsto (fun n ↦ (P n).real (E n)ᶜ) atTop (nhds 0) := by
  have h1 : Tendsto (fun n ↦ 1 - (P n).real (E n)) atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hE
    simpa only [sub_self] using h
  refine h1.congr fun n ↦ ?_
  have := hP n
  exact (probReal_compl_eq_one_sub (μ := P n) (hEm n)).symm

end Papers.arxiv_2608_11321
