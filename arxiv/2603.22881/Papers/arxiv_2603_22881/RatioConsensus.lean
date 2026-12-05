module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evagoras Makridis, Themistoklis
   Charalambous, "Cooperative Bandit Learning in Directed Networks with Arm-Access Constraints",
   arXiv:2603.22881 (v1), https://arxiv.org/abs/2603.22881. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Papers.arxiv_2603_22881.NetworkAndFormulation

/-!
# Running Ratio Consensus, Mass Preservation, and A2C-UCB Estimators

Formalizes Section 3 of Evagoras Makridis and Themistoklis Charalambous,
*Cooperative Bandit Learning in Directed Networks with Arm-Access Constraints*
(`arXiv:2603.22881v1`):

1. **Out-degree column-stochastic weight matrix and Perron–Frobenius vector (Section 3.2)**:
   `outDegreeWeightMatrix G`, proof that it is column-stochastic with
   strictly positive diagonal entries `p_{ii} = 1 / (1 + d_i^{\mathrm{out}})`, irreducible and
   primitive whenever `G` is strongly connected, with Perron root `1` and unique
   strictly positive right Perron eigenvector `\phi` satisfying `P *ᵥ \phi = \phi` and
   `\sum_i \phi_i = 1` (`existsUnique_perronVec`, `perronVec`).
2. **Running consensus recursions and exact global sum preservation (Sections 3.2–3.3 & 4)**:
   General running consensus dynamics `runningConsensusFrom P x₀ u` and zero-initialized
   `runningConsensus P u`, closed-form
   convolution expansion, specialization to cumulative reward estimates `\hat{s}_i^k(t)`
   (`rewardEstimate`), pull-count estimates `\hat{n}_i^k(t)` (`pullEstimate`), auxiliary weight
   iteration `\hat{y}_i(t)` (`auxWeight`), and accessibility iteration `\hat{u}_i^k(t)`
   (`accessEstimate`), together with the exact network-wide sum-preservation
   identities (`\label{eq:sum_preservation}`, Remark 3):
   `\sum_{i \in \mathcal{V}} \hat{s}_i^k(t) = \sum_{\tau < t} \sum_{i \in \mathcal{V}}
   \gamma_i^k(\tau) r_i(\tau)` and
   `\sum_{i \in \mathcal{V}} \hat{n}_i^k(t) = \sum_{\tau < t} \sum_{i \in \mathcal{V}}
   \gamma_i^k(\tau)`.
3. **Ratio-consensus estimators, asymptotic generation-mass recovery, and A2C-UCB index
   (Sections 3.2–3.4)**:
   Empirical mean estimate `\hat{\mu}_i^k(t)` (`empiricalMeanEstimate`), distributed pull-count
   estimate `\hat{\nu}_i^k(t)`
   (`globalPullEstimate`), distributed generation-mass estimate `\hat{g}_i^k(t)`
   (`generationMassEstimate`), asymptotic convergence `\hat{u}_i^k(t) / \hat{y}_i(t) \to g^k / N`
   and `\hat{g}_i^k(t) \to g^k` as `t \to \infty`, exploration bonus `B_i^k(t)` (`ucbBonus`), and
   A2C-UCB index `Q_i^k(t)` (`ucbIndex`).

## Main declarations

* `Papers.arxiv_2603_22881.outDegreeWeightMatrix`,
  `Papers.arxiv_2603_22881.outDegreeWeightMatrix_mem_colStochastic`,
  `Papers.arxiv_2603_22881.isIrreducible_outDegreeWeightMatrix`,
  `Papers.arxiv_2603_22881.isPrimitive_outDegreeWeightMatrix`,
  `Papers.arxiv_2603_22881.existsUnique_perronVec`,
  `Papers.arxiv_2603_22881.perronVec`
* `Papers.arxiv_2603_22881.runningConsensusFrom`,
  `Papers.arxiv_2603_22881.runningConsensus`,
  `Papers.arxiv_2603_22881.rewardEstimate`,
  `Papers.arxiv_2603_22881.pullEstimate`,
  `Papers.arxiv_2603_22881.auxWeight`,
  `Papers.arxiv_2603_22881.accessEstimate`,
  `Papers.arxiv_2603_22881.sum_rewardEstimate_eq_networkCumReward`,
  `Papers.arxiv_2603_22881.sum_pullEstimate_eq_networkPullCount`
* `Papers.arxiv_2603_22881.empiricalMeanEstimate`,
  `Papers.arxiv_2603_22881.globalPullEstimate`,
  `Papers.arxiv_2603_22881.generationMassEstimate`,
  `Papers.arxiv_2603_22881.tendsto_accessEstimate_div_auxWeight`,
  `Papers.arxiv_2603_22881.tendsto_generationMassEstimate`,
  `Papers.arxiv_2603_22881.ucbBonus`,
  `Papers.arxiv_2603_22881.ucbIndex`,
  `Papers.arxiv_2603_22881.IsA2CUCBActionSeq`

## Source correspondence

* Section 3.2 (`\label{sec:empirical_mean_estimation}`, lines 310–343):
  `\label{eq:weights}` → `outDegreeWeightMatrix`, `outDegreeWeightMatrix_mem_colStochastic`;
  `\label{eq:ratio}`, `\label{eq:ratio_n}` → `runningConsensus`,
  `rewardEstimate`, `pullEstimate`;
  `\label{eq:ratio_estimate}` → `empiricalMeanEstimate`;
  `\label{eq:sum_preservation}` and Remark 3 (lines 442–444) →
  `sum_rewardEstimate_eq_networkCumReward`, `sum_pullEstimate_eq_networkPullCount`.
* Section 3.3 (`\label{sec:pull_count_estimation}`, lines 345–360):
  `\label{eq:y_iter}` → `auxWeight`;
  `\label{eq:generation_mass_refined}` → `accessEstimate`;
  `\hat{\nu}_i^k(t)` and `\hat{g}_i^k(t)` convergence (lines 352–360) → `globalPullEstimate`,
  `generationMassEstimate`, `tendsto_accessEstimate_div_auxWeight`,
  `tendsto_generationMassEstimate`.
* Section 3.4 (lines 362–437):
  `\label{eq:ucb_bound}`, `\label{alg:A2C-UCB}` → `ucbBonus`, `ucbIndex`, `IsA2CUCBActionSeq`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2603_22881

open Filter Finset Function Matrix Relation
open scoped Matrix Topology

/-! ### 1. Out-Degree Column-Stochastic Mixing Matrix and Perron Vector (Section 3.2) -/

section OutDegreeWeights

variable {V : Type*} [Fintype V]

/-- Out-degree column-stochastic consensus weight matrix `P = [p_{ji}]`:
`p_{ji} = 1 / (1 + d_i^{\mathrm{out}})` if `j \in \mathcal{N}_i^{\mathrm{out}} \cup \{i\}`, and `0`
otherwise. -/
noncomputable def outDegreeWeightMatrix (G : Digraph V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun j i ↦
    if j ∈ closedOutNeighbors G i then (1 : ℝ) / (1 + (strictOutDegree G i : ℝ)) else 0

theorem outDegreeWeightMatrix_def (G : Digraph V) :
    outDegreeWeightMatrix G = by
      classical
      exact Matrix.of fun j i ↦
        if j ∈ closedOutNeighbors G i then (1 : ℝ) / (1 + (strictOutDegree G i : ℝ)) else 0 := rfl

/-- Every entry of `outDegreeWeightMatrix G` is nonnegative. -/
theorem outDegreeWeightMatrix_nonneg (G : Digraph V) (j i : V) :
    0 ≤ outDegreeWeightMatrix G j i := by
  classical
  unfold outDegreeWeightMatrix
  simp only [Matrix.of_apply]
  split_ifs
  · positivity
  · exact le_rfl

/-- Every diagonal entry `p_{ii} = 1 / (1 + d_i^{\mathrm{out}})` of `outDegreeWeightMatrix G` is
strictly positive. -/
theorem outDegreeWeightMatrix_diag_pos (G : Digraph V) (i : V) :
    0 < outDegreeWeightMatrix G i i := by
  classical
  have hmem : i ∈ closedOutNeighbors G i := .inl rfl
  unfold outDegreeWeightMatrix
  simp only [Matrix.of_apply, hmem, ↓reduceIte]
  positivity

/-- Positivity characterization of `outDegreeWeightMatrix G`: `0 < p_{ji}` iff
`j \in \mathcal{N}_i^{\mathrm{out}} \cup \{i\}`. -/
theorem outDegreeWeightMatrix_pos_iff (G : Digraph V) (j i : V) :
    0 < outDegreeWeightMatrix G j i ↔ j ∈ closedOutNeighbors G i := by
  classical
  unfold outDegreeWeightMatrix
  simp only [Matrix.of_apply]
  split_ifs with h
  · exact iff_of_true (by positivity) h
  · exact iff_of_false (lt_irrefl 0) h

/-- Every column of `outDegreeWeightMatrix G` sums to `1`. -/
theorem sum_col_outDegreeWeightMatrix (G : Digraph V) (i : V) :
    ∑ j : V, outDegreeWeightMatrix G j i = 1 := by
  classical
  unfold outDegreeWeightMatrix
  simp only [Matrix.of_apply, ← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun j : V ↦ j ∈ closedOutNeighbors G i)).card =
      1 + strictOutDegree G i := by
    rw [← ncard_closedOutNeighbors G i, ← Set.ncard_coe_finset]
    congr 1
    ext j
    simp
  rw [hcard]
  have hpos : (0 : ℝ) < 1 + (strictOutDegree G i : ℝ) := by positivity
  push_cast
  exact mul_one_div_cancel hpos.ne'

/-- `outDegreeWeightMatrix G` is column-stochastic (`1 ᵥ* P = 1` and `P ≥ 0`). -/
theorem outDegreeWeightMatrix_mem_colStochastic [DecidableEq V] (G : Digraph V) :
    outDegreeWeightMatrix G ∈ colStochastic ℝ V := by
  rw [mem_colStochastic_iff_sum]
  exact ⟨outDegreeWeightMatrix_nonneg G, sum_col_outDegreeWeightMatrix G⟩

/-- When the communication digraph `G` is strongly connected,
`outDegreeWeightMatrix G` is irreducible. -/
theorem isIrreducible_outDegreeWeightMatrix {G : Digraph V} (hG : G.IsStronglyConnected) :
    (outDegreeWeightMatrix G).IsIrreducible := by
  rw [← isIrreducible_transpose_iff]
  have hnn : ∀ i j : V, 0 ≤ (outDegreeWeightMatrix G)ᵀ i j :=
    fun i j ↦ outDegreeWeightMatrix_nonneg G j i
  rw [isIrreducible_iff_isStronglyConnected_and_exists_pos hnn]
  refine ⟨?_, fun i ↦ ⟨i, outDegreeWeightMatrix_diag_pos G i⟩⟩
  refine hG.mono fun i j hij ↦ ?_
  change 0 < (outDegreeWeightMatrix G)ᵀ i j
  rw [transpose_apply, outDegreeWeightMatrix_pos_iff, mem_closedOutNeighbors_iff]
  by_cases hne : j = i
  · exact .inl hne
  · exact .inr ⟨hij, Ne.symm hne⟩

/-- When the communication digraph `G` is strongly connected on a nonempty agent set,
`outDegreeWeightMatrix G` is primitive. -/
theorem isPrimitive_outDegreeWeightMatrix [DecidableEq V] [Nonempty V] {G : Digraph V}
    (hG : G.IsStronglyConnected) : (outDegreeWeightMatrix G).IsPrimitive := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  exact isPrimitive_of_isIrreducible_of_pos_diag (isIrreducible_outDegreeWeightMatrix hG)
    ⟨i₀, outDegreeWeightMatrix_diag_pos G i₀⟩

/-- On a nonempty agent set, every column-stochastic matrix has Perron root `1`. -/
theorem perronRoot_eq_one_of_mem_colStochastic [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) : P.perronRoot = 1 := by
  have htr : P.perronRoot = Pᵀ.perronRoot := by
    have hmap : Pᵀ.map Complex.ofReal = (P.map Complex.ofReal)ᵀ := by ext i j; rfl
    rw [perronRoot_def, perronRoot_def, hmap, spectralRadius_transpose]
  rw [htr]
  exact perronRoot_eq_one_of_mem_rowStochastic
    (transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hP)

/-- Every irreducible column-stochastic matrix `P` on a nonempty finite agent type admits a unique
strictly positive right Perron–Frobenius probability vector `\phi : V \to \mathbb{R}` satisfying
`P *ᵥ \phi = \phi` and `\sum_{i \in \mathcal{V}} \phi_i = 1`. -/
theorem existsUnique_perronVec [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (hirr : P.IsIrreducible) :
    ∃! φ : V → ℝ, (∀ i : V, 0 < φ i) ∧ (∑ i : V, φ i = 1) ∧ P *ᵥ φ = φ := by
  have hrow : Pᵀ ∈ rowStochastic ℝ V :=
    transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hP
  simpa only [vecMul_transpose] using
    existsUnique_stationaryVec_of_isIrreducible_rowStochastic hrow hirr.transpose

/-- The unique right Perron–Frobenius probability vector `\phi \in \mathbb{R}_{>0}^V` of an
irreducible column-stochastic matrix `P`, satisfying `P *ᵥ \phi = \phi` and
`\sum_{i \in \mathcal{V}} \phi_i = 1`. -/
noncomputable def perronVec [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (hirr : P.IsIrreducible) : V → ℝ :=
  (existsUnique_perronVec hP hirr).exists.choose

theorem perronVec_pos [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (hirr : P.IsIrreducible) (i : V) :
    0 < perronVec hP hirr i :=
  (existsUnique_perronVec hP hirr).exists.choose_spec.1 i

@[simp]
theorem sum_perronVec [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (hirr : P.IsIrreducible) :
    ∑ i : V, perronVec hP hirr i = 1 :=
  (existsUnique_perronVec hP hirr).exists.choose_spec.2.1

@[simp]
theorem one_dotProduct_perronVec [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (hirr : P.IsIrreducible) :
    (1 : V → ℝ) ⬝ᵥ perronVec hP hirr = 1 := by
  simp [dotProduct]

@[simp]
theorem mulVec_perronVec [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (hirr : P.IsIrreducible) :
    P *ᵥ perronVec hP hirr = perronVec hP hirr :=
  (existsUnique_perronVec hP hirr).exists.choose_spec.2.2

@[simp]
theorem pow_mulVec_perronVec [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (hirr : P.IsIrreducible) (t : ℕ) :
    (P ^ t) *ᵥ perronVec hP hirr = perronVec hP hirr := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_perronVec]

/-- For a primitive column-stochastic matrix `P`, the matrix powers `P ^ t` converge to the
rank-one Perron projection `\phi \mathbf{1}^\top = vecMulVec \phi 1`. -/
theorem tendsto_pow_colStochastic_isPrimitive [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) :
    Tendsto (fun t : ℕ ↦ P ^ t) atTop (𝓝 (vecMulVec (perronVec hP hprim.isIrreducible) 1)) := by
  have h1 : Pᵀ *ᵥ (1 : V → ℝ) = (1 : ℝ) • (1 : V → ℝ) := by
    rw [mulVec_transpose, one_smul]
    exact one_vecMul_of_mem_colStochastic hP
  have hφ : P *ᵥ perronVec hP hprim.isIrreducible =
      (1 : ℝ) • perronVec hP hprim.isIrreducible := by
    rw [one_smul, mulVec_perronVec]
  simpa only [inv_one, one_smul] using
    hprim.tendsto_pow_smul_vecMulVec zero_lt_one (perronVec_pos hP hprim.isIrreducible) hφ h1
      (one_dotProduct_perronVec hP hprim.isIrreducible)

end OutDegreeWeights

/-! ### 2. Running Consensus Dynamics and Global Sum Preservation (Sections 3.2–3.3 & 4) -/

section RunningConsensus

variable {V K : Type*} [Fintype V]

/-- Running consensus recursion `\hat{x}(t + 1) = P *ᵥ \hat{x}(t) + u(t)` starting from an
arbitrary initial vector `\hat{x}(0) = x_0`. -/
def runningConsensusFrom (P : Matrix V V ℝ) (x₀ : V → ℝ) (u : ℕ → V → ℝ) : ℕ → V → ℝ
  | 0 => x₀
  | t + 1 => P *ᵥ runningConsensusFrom P x₀ u t + u t

@[simp, grind =]
theorem runningConsensusFrom_zero (P : Matrix V V ℝ) (x₀ : V → ℝ) (u : ℕ → V → ℝ) :
    runningConsensusFrom P x₀ u 0 = x₀ := rfl

@[simp, grind =]
theorem runningConsensusFrom_succ (P : Matrix V V ℝ) (x₀ : V → ℝ) (u : ℕ → V → ℝ) (t : ℕ) :
    runningConsensusFrom P x₀ u (t + 1) = P *ᵥ runningConsensusFrom P x₀ u t + u t := rfl

/-- Zero-initialized running consensus recursion:
`\hat{x}(0) = 0` and `\hat{x}(t + 1) = P *ᵥ \hat{x}(t) + u(t)`. -/
def runningConsensus (P : Matrix V V ℝ) (u : ℕ → V → ℝ) : ℕ → V → ℝ :=
  runningConsensusFrom P 0 u

theorem runningConsensus_def (P : Matrix V V ℝ) (u : ℕ → V → ℝ) :
    runningConsensus P u = runningConsensusFrom P 0 u := rfl

@[simp, grind =]
theorem runningConsensus_zero (P : Matrix V V ℝ) (u : ℕ → V → ℝ) :
    runningConsensus P u 0 = 0 := rfl

@[simp, grind =]
theorem runningConsensus_succ (P : Matrix V V ℝ) (u : ℕ → V → ℝ) (t : ℕ) :
    runningConsensus P u (t + 1) = P *ᵥ runningConsensus P u t + u t := rfl

/-- Closed-form convolution representation of `runningConsensusFrom`:
`\hat{x}(t) = P^t *ᵥ x_0 + \sum_{\tau = 0}^{t - 1} P^{t - 1 - \tau} *ᵥ u(\tau)`. -/
theorem runningConsensusFrom_eq_pow_add_sum [DecidableEq V] (P : Matrix V V ℝ) (x₀ : V → ℝ)
    (u : ℕ → V → ℝ) (t : ℕ) :
    runningConsensusFrom P x₀ u t =
      (P ^ t) *ᵥ x₀ + ∑ τ ∈ Finset.range t, (P ^ (t - 1 - τ)) *ᵥ u τ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [runningConsensusFrom_succ, ih, mulVec_add, mulVec_mulVec, ← pow_succ',
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mulVec,
      mulVec_sum]
    have hpow : ∑ x ∈ Finset.range t, P *ᵥ ((P ^ (t - 1 - x)) *ᵥ u x) =
        ∑ x ∈ Finset.range t, (P ^ (t - x)) *ᵥ u x := by
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hlt : τ < t := Finset.mem_range.mp hτ
      rw [mulVec_mulVec, ← pow_succ', show t - 1 - τ + 1 = t - τ by omega]
    rw [hpow, add_assoc]

/-- Exact sum preservation for `runningConsensusFrom` under a column-stochastic matrix `P`:
`\sum_{i \in \mathcal{V}} \hat{x}_i(t) = \sum_{i \in \mathcal{V}} x_{0, i} +
\sum_{\tau = 0}^{t - 1} \sum_{i \in \mathcal{V}} u_i(\tau)`. -/
theorem sum_runningConsensusFrom_eq [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (x₀ : V → ℝ) (u : ℕ → V → ℝ) (t : ℕ) :
    ∑ i : V, runningConsensusFrom P x₀ u t i =
      (∑ i : V, x₀ i) + ∑ τ ∈ Finset.range t, ∑ i : V, u τ i := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [runningConsensusFrom_succ, Pi.add_apply, Finset.sum_add_distrib,
      sum_mulVec_of_mem_colStochastic hP, ih, Finset.sum_range_succ, add_assoc]

/-- Exact sum preservation for zero-initialized `runningConsensus`:
`\sum_{i \in \mathcal{V}} \hat{x}_i(t) = \sum_{\tau = 0}^{t - 1} \sum_{i \in \mathcal{V}}
u_i(\tau)`. -/
theorem sum_runningConsensus_eq [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (u : ℕ → V → ℝ) (t : ℕ) :
    ∑ i : V, runningConsensus P u t i = ∑ τ ∈ Finset.range t, ∑ i : V, u τ i := by
  simpa [runningConsensus] using sum_runningConsensusFrom_eq hP 0 u t

/-- Distributed cumulative reward estimate `\hat{s}_i^k(t)`. -/
noncomputable def rewardEstimate (P : Matrix V V ℝ) (a : ℕ → V → K) (r : ℕ → V → ℝ)
    (k : K) (t : ℕ) : V → ℝ :=
  runningConsensus P (fun τ i ↦ pullIndicator a τ i k * r τ i) t

theorem rewardEstimate_def (P : Matrix V V ℝ) (a : ℕ → V → K) (r : ℕ → V → ℝ)
    (k : K) (t : ℕ) :
    rewardEstimate P a r k t =
      runningConsensus P (fun τ i ↦ pullIndicator a τ i k * r τ i) t := rfl

@[simp]
theorem rewardEstimate_zero (P : Matrix V V ℝ) (a : ℕ → V → K) (r : ℕ → V → ℝ) (k : K) :
    rewardEstimate P a r k 0 = 0 := rfl

theorem rewardEstimate_succ (P : Matrix V V ℝ) (a : ℕ → V → K) (r : ℕ → V → ℝ)
    (k : K) (t : ℕ) :
    rewardEstimate P a r k (t + 1) =
      P *ᵥ rewardEstimate P a r k t + fun i ↦ pullIndicator a t i k * r t i := rfl

/-- Distributed pull-count estimate `\hat{n}_i^k(t)`. -/
noncomputable def pullEstimate (P : Matrix V V ℝ) (a : ℕ → V → K) (k : K) (t : ℕ) : V → ℝ :=
  runningConsensus P (fun τ i ↦ pullIndicator a τ i k) t

theorem pullEstimate_def (P : Matrix V V ℝ) (a : ℕ → V → K) (k : K) (t : ℕ) :
    pullEstimate P a k t = runningConsensus P (fun τ i ↦ pullIndicator a τ i k) t := rfl

@[simp]
theorem pullEstimate_zero (P : Matrix V V ℝ) (a : ℕ → V → K) (k : K) :
    pullEstimate P a k 0 = 0 := rfl

theorem pullEstimate_succ (P : Matrix V V ℝ) (a : ℕ → V → K) (k : K) (t : ℕ) :
    pullEstimate P a k (t + 1) =
      P *ᵥ pullEstimate P a k t + fun i ↦ pullIndicator a t i k := rfl

/-- Network-wide cumulative reward preservation (`\label{eq:sum_preservation}`, Eq. (12a)):
`\sum_{i \in \mathcal{V}} \hat{s}_i^k(t) = \sum_{\tau = 0}^{t - 1} \sum_{i \in \mathcal{V}}
\gamma_i^k(\tau) r_i(\tau) = s^k(t)`. -/
theorem sum_rewardEstimate_eq_networkCumReward [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (a : ℕ → V → K) (r : ℕ → V → ℝ) (k : K) (t : ℕ) :
    ∑ i : V, rewardEstimate P a r k t i = networkCumReward a r t k := by
  rw [rewardEstimate_def, sum_runningConsensus_eq hP, networkCumReward_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ (localCumReward_eq_sum a r t i k).symm

/-- Network-wide pull-count preservation (`\label{eq:sum_preservation}`, Eq. (12b)):
`\sum_{i \in \mathcal{V}} \hat{n}_i^k(t) = \sum_{\tau = 0}^{t - 1} \sum_{i \in \mathcal{V}}
\gamma_i^k(\tau) = n^k(t)`. -/
theorem sum_pullEstimate_eq_networkPullCount [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (a : ℕ → V → K) (k : K) (t : ℕ) :
    ∑ i : V, pullEstimate P a k t i = networkPullCount a t k := by
  rw [pullEstimate_def, sum_runningConsensus_eq hP, networkPullCount_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ (localPullCount_eq_sum a t i k).symm

/-- Auxiliary weight consensus sequence `\hat{y}(t)`:
`\hat{y}(0) = \mathbf{1}` and `\hat{y}(t + 1) = P *ᵥ \hat{y}(t)`. -/
def auxWeight (P : Matrix V V ℝ) : ℕ → V → ℝ
  | 0 => 1
  | t + 1 => P *ᵥ auxWeight P t

@[simp, grind =]
theorem auxWeight_zero (P : Matrix V V ℝ) : auxWeight P 0 = 1 := rfl

@[simp, grind =]
theorem auxWeight_succ (P : Matrix V V ℝ) (t : ℕ) :
    auxWeight P (t + 1) = P *ᵥ auxWeight P t := rfl

theorem auxWeight_eq_pow_mulVec [DecidableEq V] (P : Matrix V V ℝ) (t : ℕ) :
    auxWeight P t = (P ^ t) *ᵥ 1 := by
  induction t with
  | zero => simp
  | succ t ih => rw [auxWeight_succ, ih, mulVec_mulVec, ← pow_succ']

/-- Under a column-stochastic matrix `P`, `\sum_{i \in \mathcal{V}} \hat{y}_i(t) = N`. -/
theorem sum_auxWeight_eq_card [DecidableEq V] {P : Matrix V V ℝ} (hP : P ∈ colStochastic ℝ V)
    (t : ℕ) : ∑ i : V, auxWeight P t i = (Fintype.card V : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih => rw [auxWeight_succ, sum_mulVec_of_mem_colStochastic hP, ih]

/-- Under a nonnegative matrix `P` with positive diagonal entries, `\hat{y}_i(t) > 0` for all
`i \in \mathcal{V}` and `t \in \mathbb{N}`. -/
theorem auxWeight_pos {P : Matrix V V ℝ} (hnn : ∀ i j, 0 ≤ P i j) (hdiag : ∀ i, 0 < P i i)
    (t : ℕ) (i : V) : 0 < auxWeight P t i := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [auxWeight_succ, mulVec, dotProduct]
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hnn i j) (ih j).le)
      ⟨i, Finset.mem_univ i, mul_pos (hdiag i) (ih i)⟩

/-- Arm-accessibility consensus sequence `\hat{u}^k(t)`:
`\hat{u}_i^k(0) = C_{ik}` and `\hat{u}^k(t + 1) = P *ᵥ \hat{u}^k(t)`. -/
def accessEstimate (P : Matrix V V ℝ) (C : Matrix V K ℝ) (k : K) : ℕ → V → ℝ
  | 0 => fun i ↦ C i k
  | t + 1 => P *ᵥ accessEstimate P C k t

@[simp, grind =]
theorem accessEstimate_zero (P : Matrix V V ℝ) (C : Matrix V K ℝ) (k : K) :
    accessEstimate P C k 0 = fun i ↦ C i k := rfl

@[simp, grind =]
theorem accessEstimate_succ (P : Matrix V V ℝ) (C : Matrix V K ℝ) (k : K) (t : ℕ) :
    accessEstimate P C k (t + 1) = P *ᵥ accessEstimate P C k t := rfl

theorem accessEstimate_eq_pow_mulVec [DecidableEq V] (P : Matrix V V ℝ) (C : Matrix V K ℝ)
    (k : K) (t : ℕ) :
    accessEstimate P C k t = (P ^ t) *ᵥ fun i ↦ C i k := by
  induction t with
  | zero => simp
  | succ t ih => rw [accessEstimate_succ, ih, mulVec_mulVec, ← pow_succ']

/-- Under a column-stochastic matrix `P`, `\sum_{i \in \mathcal{V}} \hat{u}_i^k(t) = g^k`. -/
theorem sum_accessEstimate_eq_generationMass [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (C : Matrix V K ℝ) (k : K) (t : ℕ) :
    ∑ i : V, accessEstimate P C k t i = generationMass C k := by
  induction t with
  | zero => rfl
  | succ t ih => rw [accessEstimate_succ, sum_mulVec_of_mem_colStochastic hP, ih]

end RunningConsensus

/-! ### 3. Ratio-Consensus Estimators, Convergence, and A2C-UCB Index (Sections 3.2–3.4) -/

section RatioEstimatorsAndUCB

variable {V K : Type*} [Fintype V]

/-- Local ratio-consensus empirical mean estimate:
`\hat{\mu}_i^k(t) = \hat{s}_i^k(t) / \max(\hat{n}_i^k(t), 1)`. -/
noncomputable def empiricalMeanEstimate (P : Matrix V V ℝ) (a : ℕ → V → K) (r : ℕ → V → ℝ)
    (k : K) (t : ℕ) (i : V) : ℝ :=
  rewardEstimate P a r k t i / max (pullEstimate P a k t i) 1

theorem empiricalMeanEstimate_def (P : Matrix V V ℝ) (a : ℕ → V → K) (r : ℕ → V → ℝ)
    (k : K) (t : ℕ) (i : V) :
    empiricalMeanEstimate P a r k t i =
      rewardEstimate P a r k t i / max (pullEstimate P a k t i) 1 := rfl

/-- When `\hat{n}_i^k(t) \ge 1`, `\hat{\mu}_i^k(t) = \hat{s}_i^k(t) / \hat{n}_i^k(t)`. -/
theorem empiricalMeanEstimate_of_one_le {P : Matrix V V ℝ} {a : ℕ → V → K} {r : ℕ → V → ℝ}
    {k : K} {t : ℕ} {i : V} (hn : 1 ≤ pullEstimate P a k t i) :
    empiricalMeanEstimate P a r k t i =
      rewardEstimate P a r k t i / pullEstimate P a k t i := by
  rw [empiricalMeanEstimate_def, max_eq_left hn]

/-- Distributed network-wide pull-count estimate `\hat{\nu}_i^k(t) = N \hat{n}_i^k(t) /
\hat{y}_i(t)` (Section 3.3, line 352). -/
noncomputable def globalPullEstimate (P : Matrix V V ℝ) (a : ℕ → V → K) (k : K)
    (t : ℕ) (i : V) : ℝ :=
  (Fintype.card V : ℝ) * pullEstimate P a k t i / auxWeight P t i

theorem globalPullEstimate_def (P : Matrix V V ℝ) (a : ℕ → V → K) (k : K) (t : ℕ) (i : V) :
    globalPullEstimate P a k t i =
      (Fintype.card V : ℝ) * pullEstimate P a k t i / auxWeight P t i := rfl

/-- Distributed generation-mass estimate `\hat{g}_i^k(t) = N \hat{u}_i^k(t) / \hat{y}_i(t)`
(Section 3.3, line 359). -/
noncomputable def generationMassEstimate (P : Matrix V V ℝ) (C : Matrix V K ℝ) (k : K)
    (t : ℕ) (i : V) : ℝ :=
  (Fintype.card V : ℝ) * accessEstimate P C k t i / auxWeight P t i

theorem generationMassEstimate_def (P : Matrix V V ℝ) (C : Matrix V K ℝ) (k : K)
    (t : ℕ) (i : V) :
    generationMassEstimate P C k t i =
      (Fintype.card V : ℝ) * accessEstimate P C k t i / auxWeight P t i := rfl

/-- For a primitive column-stochastic matrix `P`, `\hat{y}_i(t)` converges to
`N \phi_i` as `t \to \infty`. -/
theorem tendsto_auxWeight [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (i : V) :
    Tendsto (fun t : ℕ ↦ auxWeight P t i) atTop
      (𝓝 ((Fintype.card V : ℝ) * perronVec hP hprim.isIrreducible i)) := by
  have hmat := tendsto_pow_colStochastic_isPrimitive hP hprim
  have hcont : Continuous (fun M : Matrix V V ℝ ↦ ∑ j : V, M i j * 1) := by fun_prop
  have hsum := (hcont.tendsto _).comp hmat
  simpa [Function.comp_def, auxWeight_eq_pow_mulVec, mulVec, dotProduct, vecMulVec_apply,
    Finset.sum_const, nsmul_eq_mul] using hsum

/-- For a primitive column-stochastic matrix `P`, `\hat{u}_i^k(t)` converges to
`g^k \phi_i` as `t \to \infty`. -/
theorem tendsto_accessEstimate [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (C : Matrix V K ℝ) (k : K) (i : V) :
    Tendsto (fun t : ℕ ↦ accessEstimate P C k t i) atTop
      (𝓝 (generationMass C k * perronVec hP hprim.isIrreducible i)) := by
  have hmat := tendsto_pow_colStochastic_isPrimitive hP hprim
  have hcont : Continuous (fun M : Matrix V V ℝ ↦ ∑ j : V, M i j * C j k) := by fun_prop
  have hsum := (hcont.tendsto _).comp hmat
  have hlim : (∑ j : V, vecMulVec (perronVec hP hprim.isIrreducible) 1 i j * C j k) =
      generationMass C k * perronVec hP hprim.isIrreducible i := by
    simp only [vecMulVec_apply, Pi.one_apply, mul_one, ← Finset.mul_sum, generationMass_def]
    ring
  rw [hlim] at hsum
  simpa [Function.comp_def, accessEstimate_eq_pow_mulVec, mulVec, dotProduct] using hsum

/-- Asymptotic ratio-consensus recovery of the average arm accessibility (Section 3.3, line 359):
for every agent `i \in \mathcal{V}` and arm `k \in \mathcal{K}`,
`\hat{u}_i^k(t) / \hat{y}_i(t) \to g^k / N` as `t \to \infty`. -/
theorem tendsto_accessEstimate_div_auxWeight [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (C : Matrix V K ℝ) (k : K) (i : V) :
    Tendsto (fun t : ℕ ↦ accessEstimate P C k t i / auxWeight P t i) atTop
      (𝓝 (generationMass C k / (Fintype.card V : ℝ))) := by
  have hφ : perronVec hP hprim.isIrreducible i ≠ 0 :=
    (perronVec_pos hP hprim.isIrreducible i).ne'
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hden : (Fintype.card V : ℝ) * perronVec hP hprim.isIrreducible i ≠ 0 :=
    mul_ne_zero hN hφ
  have hdiv := (tendsto_accessEstimate hP hprim C k i).div (tendsto_auxWeight hP hprim i) hden
  have hcancel : generationMass C k * perronVec hP hprim.isIrreducible i /
      ((Fintype.card V : ℝ) * perronVec hP hprim.isIrreducible i) =
      generationMass C k / (Fintype.card V : ℝ) :=
    mul_div_mul_right (generationMass C k) (Fintype.card V : ℝ) hφ
  rwa [hcancel] at hdiv

/-- Asymptotic ratio-consensus recovery of the exact arm generation mass (Section 3.3, line 359):
for every agent `i \in \mathcal{V}` and arm `k \in \mathcal{K}`,
`\hat{g}_i^k(t) = N \hat{u}_i^k(t) / \hat{y}_i(t) \to g^k` as `t \to \infty`. -/
theorem tendsto_generationMassEstimate [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (C : Matrix V K ℝ) (k : K) (i : V) :
    Tendsto (fun t : ℕ ↦ generationMassEstimate P C k t i) atTop (𝓝 (generationMass C k)) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul := (tendsto_accessEstimate_div_auxWeight hP hprim C k i).const_mul (Fintype.card V : ℝ)
  have heq : (fun t : ℕ ↦ (Fintype.card V : ℝ) * (accessEstimate P C k t i / auxWeight P t i)) =
      fun t : ℕ ↦ generationMassEstimate P C k t i := by
    funext t
    rw [generationMassEstimate_def, mul_div_assoc]
  rw [heq, mul_div_cancel₀ _ hN] at hmul
  exact hmul

/-- A2C-UCB exploration bonus:
`B_i^k(t) := \sqrt{\frac{\alpha \log(t \hat{g}_i^k(t))}{\hat{\nu}_i^k(t)}}`. -/
noncomputable def ucbBonus (α : ℝ) (P : Matrix V V ℝ) (C : Matrix V K ℝ) (a : ℕ → V → K)
    (k : K) (t : ℕ) (i : V) : ℝ :=
  Real.sqrt (α * Real.log ((t : ℝ) * generationMassEstimate P C k t i) /
    globalPullEstimate P a k t i)

theorem ucbBonus_def (α : ℝ) (P : Matrix V V ℝ) (C : Matrix V K ℝ) (a : ℕ → V → K)
    (k : K) (t : ℕ) (i : V) :
    ucbBonus α P C a k t i =
      Real.sqrt (α * Real.log ((t : ℝ) * generationMassEstimate P C k t i) /
        globalPullEstimate P a k t i) := rfl

theorem ucbBonus_nonneg (α : ℝ) (P : Matrix V V ℝ) (C : Matrix V K ℝ) (a : ℕ → V → K)
    (k : K) (t : ℕ) (i : V) :
    0 ≤ ucbBonus α P C a k t i :=
  Real.sqrt_nonneg _

/-- A2C-UCB decision index:
`Q_i^k(t) := \hat{\mu}_i^k(t) + B_i^k(t)`. -/
noncomputable def ucbIndex (α : ℝ) (P : Matrix V V ℝ) (C : Matrix V K ℝ) (a : ℕ → V → K)
    (r : ℕ → V → ℝ) (k : K) (t : ℕ) (i : V) : ℝ :=
  empiricalMeanEstimate P a r k t i + ucbBonus α P C a k t i

theorem ucbIndex_def (α : ℝ) (P : Matrix V V ℝ) (C : Matrix V K ℝ) (a : ℕ → V → K)
    (r : ℕ → V → ℝ) (k : K) (t : ℕ) (i : V) :
    ucbIndex α P C a r k t i =
      empiricalMeanEstimate P a r k t i + ucbBonus α P C a k t i := rfl

/-- Algorithm 1 (`\label{alg:A2C-UCB}`, `main.tex:385-437`) arm-selection condition: at every
time step `t`, each agent `i` selects an accessible arm `a_i(t) \in \mathcal{K}_i` maximizing the
A2C-UCB decision index `Q_i^k(t)` over `k \in \mathcal{K}_i`. -/
def IsA2CUCBActionSeq [Fintype K] (α : ℝ) (P : Matrix V V ℝ) (C : Matrix V K ℝ)
    (r : ℕ → V → ℝ) (a : ℕ → V → K) : Prop :=
  ∀ (t : ℕ) (i : V),
    a t i ∈ accessibleArms C i ∧
      ∀ k ∈ accessibleArms C i, ucbIndex α P C a r k t i ≤ ucbIndex α P C a r (a t i) t i

theorem isA2CUCBActionSeq_def [Fintype K] (α : ℝ) (P : Matrix V V ℝ) (C : Matrix V K ℝ)
    (r : ℕ → V → ℝ) (a : ℕ → V → K) :
    IsA2CUCBActionSeq α P C r a ↔
      ∀ (t : ℕ) (i : V),
        a t i ∈ accessibleArms C i ∧
          ∀ k ∈ accessibleArms C i, ucbIndex α P C a r k t i ≤ ucbIndex α P C a r (a t i) t i :=
  Iff.rfl

end RatioEstimatorsAndUCB

end Papers.arxiv_2603_22881
