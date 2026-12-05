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

public import PaperLib.Combinatorics.Digraph.Connectivity
public import Mathlib.Data.Matrix.Basic

/-!
# Directed Network Model, Arm-Accessibility Structure, and Regret Decomposition

Formalizes Sections 2 and 3.1 of Evagoras Makridis and Themistoklis
Charalambous, *Cooperative Bandit Learning in Directed Networks with Arm-Access Constraints*
(`arXiv:2603.22881v1`), together with the concrete 6-agent, 7-arm edge-computing network from
Section 5:

1. **Directed communication network model (Section 2.2)**:
   On a finite agent type `V` equipped with a communication digraph `G : Digraph V`, strict
   in-neighborhoods `inNeighbors G j`, strict out-neighborhoods `outNeighbors G j` (excluding
   self-loops), strict in-degree `strictInDegree G j`, strict out-degree `strictOutDegree G j`, and
   closed neighborhoods `closedInNeighbors G j`, `closedOutNeighbors G j` with cardinality
   `1 + strictOutDegree G i`.
2. **Problem formulation and arm-accessibility matrix (Sections 2.3–2.4)**:
   Binary agent–arm incidence matrix `C : Matrix V K ℝ` (`IsBinaryAccessMatrix C`), accessible arm
   sets `accessibleArms C i`, agent supports `armAgents C k`, arm generation mass
   `generationMass C k = ∑ i, C i k`, collective arm accessibility (`HasCollectiveArmAccess C`),
   global optimal mean `\mu^\star` (`globalOptimalMean`), local optimal mean `\mu_i^\star`
   (`localOptimalMean`), and suboptimality gap `\Delta_i^k` (`suboptimalityGap`).
3. **Pull counters, cumulative rewards, and regret decomposition (Sections 2.3 & 3.1)**:
   Pull indicator `\gamma_i^k(t)` (`pullIndicator`), local pull counter
   `n_i^k(t)` (`localPullCount`), network pull counter `n^k(t)`
   (`networkPullCount`), local cumulative reward `s_i^k(t)` (`localCumReward`), network
   cumulative reward `s^k(t)` (`networkCumReward`),
   individual pseudo-regret `R_i(T)` (`localRegret`), network feasible
   regret `R(T)` (`networkRegret`), the global regret
   decomposition into constraint-induced loss and learnable regret (Remark 1), and the exact
   pull-count regret identity `R_i(T) = ∑ k ∈ accessibleArms C i, \Delta_i^k n_i^k(T)`.
4. **Intended-domain instantiation (Section 5)**:
   The 6-agent, 7-arm edge-computing task offloading network `edgeComputingDigraph`,
   `edgeComputingAccessMatrix`, and `edgeComputingArmMeans`, verified to satisfy all standing
   assumptions with strictly positive
   constraint-induced loss.

## Main declarations

* `Papers.arxiv_2603_22881.inNeighbors`, `Papers.arxiv_2603_22881.outNeighbors`,
  `Papers.arxiv_2603_22881.strictInDegree`, `Papers.arxiv_2603_22881.strictOutDegree`,
  `Papers.arxiv_2603_22881.closedInNeighbors`, `Papers.arxiv_2603_22881.closedOutNeighbors`
* `Papers.arxiv_2603_22881.IsBinaryAccessMatrix`, `Papers.arxiv_2603_22881.accessibleArms`,
  `Papers.arxiv_2603_22881.armAgents`, `Papers.arxiv_2603_22881.generationMass`,
  `Papers.arxiv_2603_22881.HasCollectiveArmAccess`
* `Papers.arxiv_2603_22881.globalOptimalMean`, `Papers.arxiv_2603_22881.localOptimalMean`,
  `Papers.arxiv_2603_22881.suboptimalityGap`
* `Papers.arxiv_2603_22881.pullIndicator`, `Papers.arxiv_2603_22881.localPullCount`,
  `Papers.arxiv_2603_22881.networkPullCount`, `Papers.arxiv_2603_22881.localCumReward`,
  `Papers.arxiv_2603_22881.networkCumReward`
* `Papers.arxiv_2603_22881.localRegret`, `Papers.arxiv_2603_22881.networkRegret`,
  `Papers.arxiv_2603_22881.globalRegret`, `Papers.arxiv_2603_22881.constraintInducedLoss`,
  `Papers.arxiv_2603_22881.globalRegret_eq_constraintInducedLoss_add_networkRegret`,
  `Papers.arxiv_2603_22881.localRegret_eq_sum_suboptimalityGap_mul_localPullCount`
* `Papers.arxiv_2603_22881.edgeComputingDigraph`,
  `Papers.arxiv_2603_22881.edgeComputingAccessMatrix`,
  `Papers.arxiv_2603_22881.edgeComputingArmMeans`

## Source correspondence

* Section 2.2 (`main.tex`, lines 200–207):
  `inNeighbors`, `outNeighbors`, `strictInDegree`, `strictOutDegree`, `closedInNeighbors`,
  `closedOutNeighbors`, `ncard_closedOutNeighbors`.
* Section 2.3 (`\label{sec: problem}`, lines 208–248):
  `\label{eq:globally_optimal_mean}` → `globalOptimalMean`;
  `\label{eq:locally_optimal_mean}` → `localOptimalMean`;
  `\label{eq:local_regret}` → `localRegret`;
  `\label{eq:network_feasible_regret}` → `networkRegret`;
  Remark 1 (lines 234–245) → `globalRegret_eq_constraintInducedLoss_add_networkRegret`.
* Section 2.4 (lines 249–290):
  Eq. (5) → `IsBinaryAccessMatrix`, `accessibleArms`, `armAgents`;
  Eq. (6) → `generationMass`, `generationMass_eq_card_armAgents`;
  `\label{ass:1}` → `HasCollectiveArmAccess`, `hasCollectiveArmAccess_iff_biUnion_accessibleArms`;
  `\label{ass:4}` → `pullIndicator`.
* Section 3.1 (lines 294–308):
  `\label{eq:cumulative_pull}` → `localPullCount`, `localPullCount_succ`, `localPullCount_eq_sum`;
  `\label{eq:cumulative_reward}` → `localCumReward`, `localCumReward_succ`, `localCumReward_eq_sum`.
* Section 5 (lines 705–732):
  `\label{eq:arm_means}`, `\label{fig:simulation_setup}` → `edgeComputingDigraph`,
  `edgeComputingAccessMatrix`, `edgeComputingArmMeans`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2603_22881

open Finset Function Relation

/-! ### 1. Directed Communication Network Model (Section 2.2) -/

section NetworkModel

variable {V : Type*}

/-- Strict in-neighborhood `\mathcal{N}_j^{\mathrm{in}} = \{i \in \mathcal{V} \mid (i, j) \in
\mathcal{E}, i \neq j\}` of agent `j` in a communication digraph `G` (excluding the self-loop). -/
def inNeighbors (G : Digraph V) (j : V) : Set V := G.loopless.inNeighborSet j
theorem inNeighbors_def (G : Digraph V) (j : V) :
    inNeighbors G j = G.loopless.inNeighborSet j := rfl
@[simp, grind =] theorem mem_inNeighbors_iff {G : Digraph V} {i j : V} :
    i ∈ inNeighbors G j ↔ G.Adj i j ∧ i ≠ j := Iff.rfl
/-- No agent belongs to its own strict in-neighborhood. -/
theorem self_notMem_inNeighbors (G : Digraph V) (j : V) : j ∉ inNeighbors G j :=
  fun h ↦ h.2 rfl

/-- Strict out-neighborhood `\mathcal{N}_j^{\mathrm{out}} = \{l \in \mathcal{V} \mid (j, l) \in
\mathcal{E}, l \neq j\}` of agent `j` in a communication digraph `G` (excluding the self-loop). -/
def outNeighbors (G : Digraph V) (j : V) : Set V := G.loopless.outNeighborSet j
theorem outNeighbors_def (G : Digraph V) (j : V) :
    outNeighbors G j = G.loopless.outNeighborSet j := rfl
@[simp, grind =] theorem mem_outNeighbors_iff {G : Digraph V} {j l : V} :
    l ∈ outNeighbors G j ↔ G.Adj j l ∧ j ≠ l := Iff.rfl
/-- No agent belongs to its own strict out-neighborhood. -/
theorem self_notMem_outNeighbors (G : Digraph V) (j : V) : j ∉ outNeighbors G j :=
  fun h ↦ h.2 rfl

/-- Reciprocity between strict in-neighborhoods and strict out-neighborhoods:
`i ∈ inNeighbors G j ↔ j ∈ outNeighbors G i`. -/
theorem mem_inNeighbors_iff_mem_outNeighbors {G : Digraph V} {i j : V} :
    i ∈ inNeighbors G j ↔ j ∈ outNeighbors G i := Iff.rfl

/-- Closed in-neighborhood `\mathcal{N}_j^{\mathrm{in}} \cup \{j\}` including self-access. -/
def closedInNeighbors (G : Digraph V) (j : V) : Set V := insert j (inNeighbors G j)
theorem closedInNeighbors_def (G : Digraph V) (j : V) :
    closedInNeighbors G j = insert j (inNeighbors G j) := rfl
@[simp, grind =] theorem mem_closedInNeighbors_iff {G : Digraph V} {i j : V} :
    i ∈ closedInNeighbors G j ↔ i = j ∨ (G.Adj i j ∧ i ≠ j) := Iff.rfl

/-- Closed out-neighborhood `\mathcal{N}_i^{\mathrm{out}} \cup \{i\}` including self-access. -/
def closedOutNeighbors (G : Digraph V) (i : V) : Set V := insert i (outNeighbors G i)
theorem closedOutNeighbors_def (G : Digraph V) (i : V) :
    closedOutNeighbors G i = insert i (outNeighbors G i) := rfl
@[simp, grind =] theorem mem_closedOutNeighbors_iff {G : Digraph V} {i j : V} :
    j ∈ closedOutNeighbors G i ↔ j = i ∨ (G.Adj i j ∧ i ≠ j) := Iff.rfl

/-- Reciprocity between closed in-neighborhoods and closed out-neighborhoods:
`i ∈ closedInNeighbors G j ↔ j ∈ closedOutNeighbors G i`. -/
theorem mem_closedInNeighbors_iff_mem_closedOutNeighbors {G : Digraph V} {i j : V} :
    i ∈ closedInNeighbors G j ↔ j ∈ closedOutNeighbors G i := by
  simp only [mem_closedInNeighbors_iff, mem_closedOutNeighbors_iff, eq_comm]

variable [Fintype V]

/-- Strict in-degree `d_j^{\mathrm{in}} = |\mathcal{N}_j^{\mathrm{in}}|` of agent `j`. -/
noncomputable def strictInDegree (G : Digraph V) (j : V) : ℕ := G.loopless.inDegree j
theorem strictInDegree_def (G : Digraph V) (j : V) :
    strictInDegree G j = G.loopless.inDegree j := rfl
theorem strictInDegree_eq_ncard (G : Digraph V) (j : V) :
    strictInDegree G j = (inNeighbors G j).ncard := G.loopless.inDegree_eq_ncard j

/-- Strict out-degree `d_j^{\mathrm{out}} = |\mathcal{N}_j^{\mathrm{out}}|` of agent `j`. -/
noncomputable def strictOutDegree (G : Digraph V) (j : V) : ℕ := G.loopless.outDegree j
theorem strictOutDegree_def (G : Digraph V) (j : V) :
    strictOutDegree G j = G.loopless.outDegree j := rfl
theorem strictOutDegree_eq_ncard (G : Digraph V) (j : V) :
    strictOutDegree G j = (outNeighbors G j).ncard := G.loopless.outDegree_eq_ncard j

/-- The closed out-neighborhood `\mathcal{N}_i^{\mathrm{out}} \cup \{i\}` has cardinality
`1 + d_i^{\mathrm{out}}`. -/
theorem ncard_closedOutNeighbors (G : Digraph V) (i : V) :
    (closedOutNeighbors G i).ncard = 1 + strictOutDegree G i := by
  rw [closedOutNeighbors_def, strictOutDegree_eq_ncard,
    Set.ncard_insert_of_notMem (self_notMem_outNeighbors G i) (Set.toFinite _), add_comm]

end NetworkModel

/-! ### 2. Arm-Accessibility Matrix, Generation Mass, and Optimal Means (Sections 2.3–2.4) -/

section ProblemFormulation

variable {V K : Type*}

/-- An agent–arm matrix `C : Matrix V K ℝ` is a binary arm-access matrix if every entry belongs to
`{0, 1}`. -/
def IsBinaryAccessMatrix (C : Matrix V K ℝ) : Prop :=
  ∀ i : V, ∀ k : K, C i k = 0 ∨ C i k = 1

theorem isBinaryAccessMatrix_def (C : Matrix V K ℝ) :
    IsBinaryAccessMatrix C ↔ ∀ i : V, ∀ k : K, C i k = 0 ∨ C i k = 1 := Iff.rfl

/-- Every entry of a binary arm-access matrix is nonnegative. -/
theorem IsBinaryAccessMatrix.nonneg {C : Matrix V K ℝ} (hC : IsBinaryAccessMatrix C)
    (i : V) (k : K) : 0 ≤ C i k := by
  rcases hC i k with h0 | h1 <;> linarith

/-- Every entry of a binary arm-access matrix is at most `1`. -/
theorem IsBinaryAccessMatrix.le_one {C : Matrix V K ℝ} (hC : IsBinaryAccessMatrix C)
    (i : V) (k : K) : C i k ≤ 1 := by
  rcases hC i k with h0 | h1 <;> linarith

/-- The finite set `\mathcal{K}_i = \{k \in \mathcal{K} \mid C_{ik} = 1\}` of arms accessible to
agent `i`. -/
noncomputable def accessibleArms [Fintype K] (C : Matrix V K ℝ) (i : V) : Finset K := by
  classical exact Finset.univ.filter fun k ↦ C i k = 1

@[simp, grind =]
theorem mem_accessibleArms_iff [Fintype K] {C : Matrix V K ℝ} {i : V} {k : K} :
    k ∈ accessibleArms C i ↔ C i k = 1 := by
  classical simp [accessibleArms]

/-- The finite set `\mathcal{V}^k = \{i \in \mathcal{V} \mid C_{ik} = 1\}` of agents able to pull
arm `k`. -/
noncomputable def armAgents [Fintype V] (C : Matrix V K ℝ) (k : K) : Finset V := by
  classical exact Finset.univ.filter fun i ↦ C i k = 1

@[simp, grind =]
theorem mem_armAgents_iff [Fintype V] {C : Matrix V K ℝ} {i : V} {k : K} :
    i ∈ armAgents C k ↔ C i k = 1 := by
  classical simp [armAgents]

/-- Membership duality between `accessibleArms` and `armAgents`. -/
theorem mem_armAgents_iff_mem_accessibleArms [Fintype V] [Fintype K] {C : Matrix V K ℝ}
    {i : V} {k : K} : i ∈ armAgents C k ↔ k ∈ accessibleArms C i := by
  rw [mem_armAgents_iff, mem_accessibleArms_iff]

/-- Generation mass `g^k = \sum_{i \in \mathcal{V}} C_{ik}` of arm `k`, measuring the number of
agents capable of generating observations for arm `k`. -/
def generationMass [Fintype V] (C : Matrix V K ℝ) (k : K) : ℝ :=
  ∑ i : V, C i k

theorem generationMass_def [Fintype V] (C : Matrix V K ℝ) (k : K) :
    generationMass C k = ∑ i : V, C i k := rfl

/-- For a binary arm-access matrix `C`, the generation mass `g^k` equals the cardinality
`|\mathcal{V}^k|` of `armAgents C k`. -/
theorem IsBinaryAccessMatrix.generationMass_eq_card_armAgents [Fintype V] {C : Matrix V K ℝ}
    (hC : IsBinaryAccessMatrix C) (k : K) :
    generationMass C k = ((armAgents C k).card : ℝ) := by
  classical
  rw [generationMass_def, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun i : V ↦ C i k = 1)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : V ↦ C i k = 1), C i k =
      ((armAgents C k).card : ℝ) := by
    calc ∑ i ∈ Finset.univ.filter (fun i : V ↦ C i k = 1), C i k
        = ∑ _i ∈ armAgents C k, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          exact (mem_armAgents_iff.mp hi)
      _ = ((armAgents C k).card : ℝ) := by simp
  have h0 : ∑ i ∈ Finset.univ.filter (fun i : V ↦ ¬C i k = 1), C i k = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact (hC i k).resolve_right hi
  linarith

/-- Collective arm-accessibility condition: every arm `k` has generation mass at
least `1`, i.e., `\sum_{i \in \mathcal{V}} C_{ik} \ge 1`. -/
def HasCollectiveArmAccess [Fintype V] (C : Matrix V K ℝ) : Prop :=
  ∀ k : K, 1 ≤ generationMass C k

theorem hasCollectiveArmAccess_def [Fintype V] (C : Matrix V K ℝ) :
    HasCollectiveArmAccess C ↔ ∀ k : K, 1 ≤ generationMass C k := Iff.rfl

/-- For a binary arm-access matrix `C`, `HasCollectiveArmAccess C` holds if and only if the union of
the agents' accessible arm sets covers all arms (`\bigcup_{i \in \mathcal{V}} \mathcal{K}_i =
\mathcal{K}`). -/
theorem IsBinaryAccessMatrix.hasCollectiveArmAccess_iff_biUnion_accessibleArms
    [Fintype V] [Fintype K] [DecidableEq K] {C : Matrix V K ℝ} (hC : IsBinaryAccessMatrix C) :
    HasCollectiveArmAccess C ↔
      Finset.univ.biUnion (accessibleArms C) = Finset.univ := by
  rw [hasCollectiveArmAccess_def]
  constructor
  · intro h
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_accessibleArms_iff, iff_true]
    have hcard : 1 ≤ ((armAgents C k).card : ℝ) := by
      rw [← hC.generationMass_eq_card_armAgents k]
      exact h k
    have hpos : 0 < (armAgents C k).card := by exact_mod_cast hcard
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, mem_armAgents_iff.mp hi⟩
  · intro h k
    rw [hC.generationMass_eq_card_armAgents k]
    have hk : k ∈ Finset.univ.biUnion (accessibleArms C) := by
      rw [h]
      exact Finset.mem_univ k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_accessibleArms_iff] at hk
    obtain ⟨i, hi⟩ := hk
    have hpos : 1 ≤ (armAgents C k).card :=
      Finset.card_pos.mpr ⟨i, mem_armAgents_iff.mpr hi⟩
    exact_mod_cast hpos

/-- Globally optimal mean reward `\mu^\star := \max_{k \in \mathcal{K}} \mu^k`
(`0` on an empty arm type). -/
noncomputable def globalOptimalMean [Fintype K] (μ : K → ℝ) : ℝ :=
  if h : (Finset.univ : Finset K).Nonempty then Finset.univ.sup' h μ else 0

theorem globalOptimalMean_def [Fintype K] (μ : K → ℝ) :
    globalOptimalMean μ =
      if h : (Finset.univ : Finset K).Nonempty then Finset.univ.sup' h μ else 0 := rfl

/-- On a nonempty arm set, `globalOptimalMean μ` equals `Finset.univ.sup' univ_nonempty μ`. -/
theorem globalOptimalMean_eq_sup' [Fintype K] [Nonempty K] (μ : K → ℝ) :
    globalOptimalMean μ = Finset.univ.sup' Finset.univ_nonempty μ := by
  simp [globalOptimalMean, Finset.univ_nonempty]

/-- Every arm mean `\mu^k` is at most the globally optimal mean `\mu^\star`. -/
theorem le_globalOptimalMean [Fintype K] (μ : K → ℝ) (k : K) :
    μ k ≤ globalOptimalMean μ := by
  have : Nonempty K := ⟨k⟩
  rw [globalOptimalMean_eq_sup']
  exact Finset.le_sup' μ (Finset.mem_univ k)

/-- Existence of a globally optimal arm `k^\star \in \arg\max_{k \in \mathcal{K}} \mu^k`. -/
theorem exists_globalOptimalArm [Fintype K] [Nonempty K] (μ : K → ℝ) :
    ∃ k_star : K, μ k_star = globalOptimalMean μ ∧ ∀ k : K, μ k ≤ μ k_star := by
  rw [globalOptimalMean_eq_sup']
  obtain ⟨k_star, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty μ
  exact ⟨k_star, hk.symm, fun k ↦ hk ▸ Finset.le_sup' μ (Finset.mem_univ k)⟩

/-- Best accessible arm mean `\mu_i^\star := \max_{k \in \mathcal{K}_i} \mu^k` for agent `i`
(`0` if `\mathcal{K}_i` is empty). -/
noncomputable def localOptimalMean [Fintype K] (C : Matrix V K ℝ) (μ : K → ℝ) (i : V) : ℝ :=
  if h : (accessibleArms C i).Nonempty then (accessibleArms C i).sup' h μ else 0

theorem localOptimalMean_def [Fintype K] (C : Matrix V K ℝ) (μ : K → ℝ) (i : V) :
    localOptimalMean C μ i =
      if h : (accessibleArms C i).Nonempty then (accessibleArms C i).sup' h μ else 0 := rfl

/-- When agent `i` has a nonempty accessible arm set, `localOptimalMean C μ i` is the maximum of
`μ` over `accessibleArms C i`. -/
theorem localOptimalMean_eq_sup' [Fintype K] {C : Matrix V K ℝ} (μ : K → ℝ) {i : V}
    (hi : (accessibleArms C i).Nonempty) :
    localOptimalMean C μ i = (accessibleArms C i).sup' hi μ := by
  simp [localOptimalMean, hi]

/-- Every arm `k \in \mathcal{K}_i` accessible to agent `i` satisfies `\mu^k \le \mu_i^\star`. -/
theorem le_localOptimalMean_of_mem_accessibleArms [Fintype K] {C : Matrix V K ℝ} (μ : K → ℝ)
    {i : V} {k : K} (hk : k ∈ accessibleArms C i) :
    μ k ≤ localOptimalMean C μ i := by
  have hi : (accessibleArms C i).Nonempty := ⟨k, hk⟩
  rw [localOptimalMean_eq_sup' μ hi]
  exact Finset.le_sup' μ hk

/-- Existence of a locally optimal accessible arm `k_i^\star \in \arg\max_{k \in \mathcal{K}_i}
\mu^k` for agent `i`. -/
theorem exists_localOptimalArm [Fintype K] {C : Matrix V K ℝ} (μ : K → ℝ) {i : V}
    (hi : (accessibleArms C i).Nonempty) :
    ∃ k_star ∈ accessibleArms C i,
      μ k_star = localOptimalMean C μ i ∧ ∀ k ∈ accessibleArms C i, μ k ≤ μ k_star := by
  rw [localOptimalMean_eq_sup' μ hi]
  obtain ⟨k_star, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup' hi μ
  exact ⟨k_star, hk_mem, hk_eq.symm, fun k hk ↦ hk_eq ▸ Finset.le_sup' μ hk⟩

/-- The best accessible mean `\mu_i^\star` of agent `i` never exceeds the globally optimal mean
`\mu^\star`. -/
theorem localOptimalMean_le_globalOptimalMean [Fintype K] {C : Matrix V K ℝ} (μ : K → ℝ) {i : V}
    (hi : (accessibleArms C i).Nonempty) :
    localOptimalMean C μ i ≤ globalOptimalMean μ := by
  rw [localOptimalMean_eq_sup' μ hi]
  exact Finset.sup'_le hi μ fun k _ ↦ le_globalOptimalMean μ k

/-- Local suboptimality gap `\Delta_i^k := \mu_i^\star - \mu^k` of arm `k` for agent `i`. -/
noncomputable def suboptimalityGap [Fintype K] (C : Matrix V K ℝ) (μ : K → ℝ) (i : V) (k : K) : ℝ :=
  localOptimalMean C μ i - μ k

theorem suboptimalityGap_def [Fintype K] (C : Matrix V K ℝ) (μ : K → ℝ) (i : V) (k : K) :
    suboptimalityGap C μ i k = localOptimalMean C μ i - μ k := rfl

/-- For every accessible arm `k \in \mathcal{K}_i`, the local suboptimality gap `\Delta_i^k` is
nonnegative. -/
theorem suboptimalityGap_nonneg_of_mem_accessibleArms [Fintype K] {C : Matrix V K ℝ} (μ : K → ℝ)
    {i : V} {k : K} (hk : k ∈ accessibleArms C i) :
    0 ≤ suboptimalityGap C μ i k :=
  sub_nonneg.mpr (le_localOptimalMean_of_mem_accessibleArms μ hk)

end ProblemFormulation

/-! ### 3. Pull Counters, Cumulative Rewards, and Regret Decomposition (Sections 2.3 & 3.1) -/

section PullsRewardsAndRegret

variable {V K : Type*}

/-- Pull indicator `\gamma_i^k(t) := \mathbf{1}\{a_i(t) = k\}` equal to `1` if agent `i` selects
arm `k` at step `t`, and `0` otherwise. -/
noncomputable def pullIndicator (a : ℕ → V → K) (t : ℕ) (i : V) (k : K) : ℝ := by
  classical exact if a t i = k then 1 else 0

theorem pullIndicator_def [DecidableEq K] (a : ℕ → V → K) (t : ℕ) (i : V) (k : K) :
    pullIndicator a t i k = if a t i = k then 1 else 0 := by
  unfold pullIndicator
  congr

@[simp]
theorem pullIndicator_self (a : ℕ → V → K) (t : ℕ) (i : V) :
    pullIndicator a t i (a t i) = 1 := by
  classical simp [pullIndicator]

theorem pullIndicator_of_ne {a : ℕ → V → K} {t : ℕ} {i : V} {k : K} (h : a t i ≠ k) :
    pullIndicator a t i k = 0 := by
  classical simp [pullIndicator, h]

theorem pullIndicator_nonneg (a : ℕ → V → K) (t : ℕ) (i : V) (k : K) :
    0 ≤ pullIndicator a t i k := by
  classical
  unfold pullIndicator
  split_ifs <;> norm_num

theorem pullIndicator_le_one (a : ℕ → V → K) (t : ℕ) (i : V) (k : K) :
    pullIndicator a t i k ≤ 1 := by
  classical
  unfold pullIndicator
  split_ifs <;> norm_num

/-- At each time step `t`, an agent selects exactly one arm: `\sum_{k \in \mathcal{K}} \gamma_i^k(t)
= 1`. -/
@[simp]
theorem sum_pullIndicator_eq_one [Fintype K] (a : ℕ → V → K) (t : ℕ) (i : V) :
    ∑ k : K, pullIndicator a t i k = 1 := by
  classical
  simp [pullIndicator_def]

/-- Local sampling (pull) counter `n_i^k(t)` counting how many times agent `i` has pulled arm `k`
up to time `t`, satisfying `n_i^k(0) = 0` and `n_i^k(t + 1) = n_i^k(t) + \gamma_i^k(t)`. -/
noncomputable def localPullCount (a : ℕ → V → K) : ℕ → V → K → ℝ
  | 0, _, _ => 0
  | t + 1, i, k => localPullCount a t i k + pullIndicator a t i k

@[simp, grind =]
theorem localPullCount_zero (a : ℕ → V → K) (i : V) (k : K) :
    localPullCount a 0 i k = 0 := rfl

@[simp, grind =]
theorem localPullCount_succ (a : ℕ → V → K) (t : ℕ) (i : V) (k : K) :
    localPullCount a (t + 1) i k = localPullCount a t i k + pullIndicator a t i k := rfl

/-- Closed-form sum representation of `localPullCount`:
`n_i^k(t) = \sum_{\tau = 0}^{t - 1} \gamma_i^k(\tau)`. -/
theorem localPullCount_eq_sum (a : ℕ → V → K) (t : ℕ) (i : V) (k : K) :
    localPullCount a t i k = ∑ τ ∈ Finset.range t, pullIndicator a τ i k := by
  induction t with
  | zero => simp
  | succ t ih => rw [localPullCount_succ, ih, Finset.sum_range_succ]

theorem localPullCount_nonneg (a : ℕ → V → K) (t : ℕ) (i : V) (k : K) :
    0 ≤ localPullCount a t i k := by
  rw [localPullCount_eq_sum]
  exact Finset.sum_nonneg fun τ _ ↦ pullIndicator_nonneg a τ i k

/-- Network-wide pull count `n^k(t) = \sum_{i \in \mathcal{V}} n_i^k(t)` for arm `k`. -/
noncomputable def networkPullCount [Fintype V] (a : ℕ → V → K) (t : ℕ) (k : K) : ℝ :=
  ∑ i : V, localPullCount a t i k

theorem networkPullCount_def [Fintype V] (a : ℕ → V → K) (t : ℕ) (k : K) :
    networkPullCount a t k = ∑ i : V, localPullCount a t i k := rfl

@[simp]
theorem networkPullCount_zero [Fintype V] (a : ℕ → V → K) (k : K) :
    networkPullCount a 0 k = 0 := by
  simp [networkPullCount]

theorem networkPullCount_succ [Fintype V] (a : ℕ → V → K) (t : ℕ) (k : K) :
    networkPullCount a (t + 1) k =
      networkPullCount a t k + ∑ i : V, pullIndicator a t i k := by
  simp [networkPullCount, Finset.sum_add_distrib]

/-- Local cumulative reward `s_i^k(t)` collected by agent `i` from arm `k` up to time `t`,
satisfying `s_i^k(0) = 0` and `s_i^k(t + 1) = s_i^k(t) + \gamma_i^k(t) r_i(t)`. -/
noncomputable def localCumReward (a : ℕ → V → K) (r : ℕ → V → ℝ) : ℕ → V → K → ℝ
  | 0, _, _ => 0
  | t + 1, i, k => localCumReward a r t i k + pullIndicator a t i k * r t i

@[simp, grind =]
theorem localCumReward_zero (a : ℕ → V → K) (r : ℕ → V → ℝ) (i : V) (k : K) :
    localCumReward a r 0 i k = 0 := rfl

@[simp, grind =]
theorem localCumReward_succ (a : ℕ → V → K) (r : ℕ → V → ℝ) (t : ℕ) (i : V) (k : K) :
    localCumReward a r (t + 1) i k =
      localCumReward a r t i k + pullIndicator a t i k * r t i := rfl

/-- Closed-form sum representation of `localCumReward`:
`s_i^k(t) = \sum_{\tau = 0}^{t - 1} \gamma_i^k(\tau) r_i(\tau)`. -/
theorem localCumReward_eq_sum (a : ℕ → V → K) (r : ℕ → V → ℝ) (t : ℕ) (i : V) (k : K) :
    localCumReward a r t i k = ∑ τ ∈ Finset.range t, pullIndicator a τ i k * r τ i := by
  induction t with
  | zero => simp
  | succ t ih => rw [localCumReward_succ, ih, Finset.sum_range_succ]

/-- When observed rewards satisfy `0 \le r_i(\tau) \le 1`, the local cumulative reward satisfies
`0 \le s_i^k(t) \le n_i^k(t)`. -/
theorem localCumReward_bounds (a : ℕ → V → K) {r : ℕ → V → ℝ} {t : ℕ} {i : V}
    (hr : ∀ τ < t, 0 ≤ r τ i ∧ r τ i ≤ 1) (k : K) :
    0 ≤ localCumReward a r t i k ∧ localCumReward a r t i k ≤ localPullCount a t i k := by
  rw [localCumReward_eq_sum, localPullCount_eq_sum]
  refine ⟨Finset.sum_nonneg fun τ hτ ↦ mul_nonneg (pullIndicator_nonneg a τ i k)
    (hr τ (Finset.mem_range.mp hτ)).1, Finset.sum_le_sum fun τ hτ ↦ ?_⟩
  exact mul_le_of_le_one_right (pullIndicator_nonneg a τ i k) (hr τ (Finset.mem_range.mp hτ)).2

/-- Network-wide cumulative reward `s^k(t) = \sum_{i \in \mathcal{V}} s_i^k(t)` for arm `k`. -/
noncomputable def networkCumReward [Fintype V] (a : ℕ → V → K) (r : ℕ → V → ℝ)
    (t : ℕ) (k : K) : ℝ :=
  ∑ i : V, localCumReward a r t i k

theorem networkCumReward_def [Fintype V] (a : ℕ → V → K) (r : ℕ → V → ℝ) (t : ℕ) (k : K) :
    networkCumReward a r t k = ∑ i : V, localCumReward a r t i k := rfl

@[simp]
theorem networkCumReward_zero [Fintype V] (a : ℕ → V → K) (r : ℕ → V → ℝ) (k : K) :
    networkCumReward a r 0 k = 0 := by
  simp [networkCumReward]

theorem networkCumReward_succ [Fintype V] (a : ℕ → V → K) (r : ℕ → V → ℝ) (t : ℕ) (k : K) :
    networkCumReward a r (t + 1) k =
      networkCumReward a r t k + ∑ i : V, pullIndicator a t i k * r t i := by
  simp [networkCumReward, Finset.sum_add_distrib]

variable [Fintype K]

/-- Individual cumulative pseudo-regret `R_i(T) = \sum_{t = 0}^{T - 1} (\mu_i^\star - \mu^{a_i(t)})`
of agent `i` with respect to its best accessible arm over horizon `T`. -/
noncomputable def localRegret (C : Matrix V K ℝ) (μ : K → ℝ) (a : ℕ → V → K)
    (i : V) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, (localOptimalMean C μ i - μ (a t i))

theorem localRegret_def (C : Matrix V K ℝ) (μ : K → ℝ) (a : ℕ → V → K) (i : V) (T : ℕ) :
    localRegret C μ a i T = ∑ t ∈ Finset.range T, (localOptimalMean C μ i - μ (a t i)) := rfl

/-- Total network feasible regret `R(T) = \sum_{i \in \mathcal{V}} R_i(T)`. -/
noncomputable def networkRegret [Fintype V] (C : Matrix V K ℝ) (μ : K → ℝ)
    (a : ℕ → V → K) (T : ℕ) : ℝ :=
  ∑ i : V, localRegret C μ a i T

theorem networkRegret_def [Fintype V] (C : Matrix V K ℝ) (μ : K → ℝ) (a : ℕ → V → K) (T : ℕ) :
    networkRegret C μ a T = ∑ i : V, localRegret C μ a i T := rfl

/-- Unconstrained global benchmark regret `\sum_{i \in \mathcal{V}} \sum_{t = 0}^{T - 1}
(\mu^\star - \mu^{a_i(t)})` measured against the globally optimal mean `\mu^\star`. -/
noncomputable def globalRegret [Fintype V] (μ : K → ℝ) (a : ℕ → V → K) (T : ℕ) : ℝ :=
  ∑ i : V, ∑ t ∈ Finset.range T, (globalOptimalMean μ - μ (a t i))

theorem globalRegret_def [Fintype V] (μ : K → ℝ) (a : ℕ → V → K) (T : ℕ) :
    globalRegret μ a T = ∑ i : V, ∑ t ∈ Finset.range T, (globalOptimalMean μ - μ (a t i)) := rfl

/-- Unavoidable constraint-induced performance loss
`\sum_{i \in \mathcal{V}} T (\mu^\star - \mu_i^\star)` due to arm-accessibility restrictions. -/
noncomputable def constraintInducedLoss [Fintype V] (C : Matrix V K ℝ) (μ : K → ℝ) (T : ℕ) : ℝ :=
  ∑ i : V, (T : ℝ) * (globalOptimalMean μ - localOptimalMean C μ i)

theorem constraintInducedLoss_def [Fintype V] (C : Matrix V K ℝ) (μ : K → ℝ) (T : ℕ) :
    constraintInducedLoss C μ T =
      ∑ i : V, (T : ℝ) * (globalOptimalMean μ - localOptimalMean C μ i) := rfl

/-- Decomposition of total global regret into unavoidable constraint-induced loss and learnable
network feasible regret (Remark 1):
`\sum_{i \in \mathcal{V}} \sum_{t < T} (\mu^\star - \mu^{a_i(t)}) =
\sum_{i \in \mathcal{V}} T (\mu^\star - \mu_i^\star) + R(T)`. -/
theorem globalRegret_eq_constraintInducedLoss_add_networkRegret [Fintype V]
    (C : Matrix V K ℝ) (μ : K → ℝ) (a : ℕ → V → K) (T : ℕ) :
    globalRegret μ a T = constraintInducedLoss C μ T + networkRegret C μ a T := by
  rw [globalRegret_def, constraintInducedLoss_def, networkRegret_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [localRegret_def]
  have hconst : (T : ℝ) * (globalOptimalMean μ - localOptimalMean C μ i) =
      ∑ _t ∈ Finset.range T, (globalOptimalMean μ - localOptimalMean C μ i) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hconst, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ by ring

/-- When every agent has at least one accessible arm, the constraint-induced loss is nonnegative. -/
theorem constraintInducedLoss_nonneg [Fintype V] {C : Matrix V K ℝ} (μ : K → ℝ) (T : ℕ)
    (hacc : ∀ i : V, (accessibleArms C i).Nonempty) :
    0 ≤ constraintInducedLoss C μ T := by
  rw [constraintInducedLoss_def]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg T) ?_
  exact sub_nonneg.mpr (localOptimalMean_le_globalOptimalMean μ (hacc i))

/-- Pull-count decomposition of individual pseudo-regret: whenever agent `i` selects only
accessible arms (`a_i(t) \in \mathcal{K}_i`),
`R_i(T) = \sum_{k \in \mathcal{K}_i} \Delta_i^k n_i^k(T)`. -/
theorem localRegret_eq_sum_suboptimalityGap_mul_localPullCount {C : Matrix V K ℝ} (μ : K → ℝ)
    {a : ℕ → V → K} {i : V} {T : ℕ} (ha : ∀ t < T, a t i ∈ accessibleArms C i) :
    localRegret C μ a i T =
      ∑ k ∈ accessibleArms C i, suboptimalityGap C μ i k * localPullCount a T i k := by
  classical
  rw [localRegret_def]
  have hstep : ∀ t ∈ Finset.range T,
      localOptimalMean C μ i - μ (a t i) =
        ∑ k ∈ accessibleArms C i, suboptimalityGap C μ i k * pullIndicator a t i k := by
    intro t ht
    have hmem : a t i ∈ accessibleArms C i := ha t (Finset.mem_range.mp ht)
    simp [pullIndicator_def, suboptimalityGap_def, hmem]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [localPullCount_eq_sum, Finset.mul_sum]

/-- Pull-count decomposition of individual pseudo-regret excluding a locally optimal arm
`k_i^\star \in \mathcal{K}_i` with `\mu^{k_i^\star} = \mu_i^\star`:
`R_i(T) = \sum_{k \in \mathcal{K}_i \setminus \{k_i^\star\}} \Delta_i^k n_i^k(T)`. -/
theorem localRegret_eq_sum_sdiff_optimalArm [DecidableEq K] {C : Matrix V K ℝ} (μ : K → ℝ)
    {a : ℕ → V → K} {i : V} {T : ℕ} {k_star : K}
    (ha : ∀ t < T, a t i ∈ accessibleArms C i) (hk_mem : k_star ∈ accessibleArms C i)
    (hk_opt : μ k_star = localOptimalMean C μ i) :
    localRegret C μ a i T =
      ∑ k ∈ (accessibleArms C i).erase k_star,
        suboptimalityGap C μ i k * localPullCount a T i k := by
  rw [localRegret_eq_sum_suboptimalityGap_mul_localPullCount μ ha,
    ← Finset.add_sum_erase _ _ hk_mem]
  have hzero : suboptimalityGap C μ i k_star * localPullCount a T i k_star = 0 := by
    simp [suboptimalityGap_def, hk_opt]
  linarith

/-- When all arm means lie in `[0, 1]` and agent `i` selects accessible arms, `0 \le R_i(T) \le T`.
-/
theorem localRegret_bounds {C : Matrix V K ℝ} {μ : K → ℝ} {a : ℕ → V → K} {i : V} {T : ℕ}
    (hμ : ∀ k : K, 0 ≤ μ k ∧ μ k ≤ 1) (ha : ∀ t < T, a t i ∈ accessibleArms C i) :
    0 ≤ localRegret C μ a i T ∧ localRegret C μ a i T ≤ T := by
  rw [localRegret_def]
  have hterm : ∀ t ∈ Finset.range T,
      0 ≤ localOptimalMean C μ i - μ (a t i) ∧ localOptimalMean C μ i - μ (a t i) ≤ 1 := by
    intro t ht
    have hmem : a t i ∈ accessibleArms C i := ha t (Finset.mem_range.mp ht)
    have hle : μ (a t i) ≤ localOptimalMean C μ i :=
      le_localOptimalMean_of_mem_accessibleArms μ hmem
    have hopt_le : localOptimalMean C μ i ≤ 1 := by
      have hi : (accessibleArms C i).Nonempty := ⟨a t i, hmem⟩
      rw [localOptimalMean_eq_sup' μ hi]
      exact Finset.sup'_le hi μ fun k _ ↦ (hμ k).2
    have h_nonneg : 0 ≤ μ (a t i) := (hμ (a t i)).1
    exact ⟨sub_nonneg.mpr hle, by linarith⟩
  refine ⟨Finset.sum_nonneg fun t ht ↦ (hterm t ht).1, ?_⟩
  calc ∑ t ∈ Finset.range T, (localOptimalMean C μ i - μ (a t i))
      ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) := Finset.sum_le_sum fun t ht ↦ (hterm t ht).2
    _ = T := by simp

end PullsRewardsAndRegret

/-! ### 4. Intended-Domain Concrete Instantiation: Edge-Computing 6-Agent, 7-Arm Setup -/

section EdgeComputingSetup

/-- Directed communication graph of the 6-agent edge-computing network from Section 5
(`simulation_setup.pdf`), with
directed cycle `0 → 5 → 4 → 3 → 2 → 1 → 0` and chords `1 → 4` and `3 → 1` (0-indexed for agents
`1, …, 6`). -/
def edgeComputingDigraph : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 5) ∨
    (u = 1 ∧ (v = 0 ∨ v = 4)) ∨
    (u = 2 ∧ v = 1) ∨
    (u = 3 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 4 ∧ v = 3) ∨
    (u = 5 ∧ v = 4)

instance instDecidableRelEdgeComputingDigraph : DecidableRel edgeComputingDigraph.Adj :=
  fun u v ↦ by unfold edgeComputingDigraph; infer_instance

/-- The 6-agent edge-computing communication digraph is strongly connected. -/
theorem isStronglyConnected_edgeComputingDigraph : edgeComputingDigraph.IsStronglyConnected := by
  have h05 : edgeComputingDigraph.Adj 0 5 := by decide
  have h54 : edgeComputingDigraph.Adj 5 4 := by decide
  have h43 : edgeComputingDigraph.Adj 4 3 := by decide
  have h32 : edgeComputingDigraph.Adj 3 2 := by decide
  have h21 : edgeComputingDigraph.Adj 2 1 := by decide
  have h10 : edgeComputingDigraph.Adj 1 0 := by decide
  have h04 : ReflTransGen edgeComputingDigraph.Adj 0 4 := (ReflTransGen.single h05).tail h54
  have h03 : ReflTransGen edgeComputingDigraph.Adj 0 3 := h04.tail h43
  have h02 : ReflTransGen edgeComputingDigraph.Adj 0 2 := h03.tail h32
  have h01 : ReflTransGen edgeComputingDigraph.Adj 0 1 := h02.tail h21
  have h20 : ReflTransGen edgeComputingDigraph.Adj 2 0 := (ReflTransGen.single h21).tail h10
  have h30 : ReflTransGen edgeComputingDigraph.Adj 3 0 := (ReflTransGen.single h32).trans h20
  have h40 : ReflTransGen edgeComputingDigraph.Adj 4 0 := (ReflTransGen.single h43).trans h30
  have h50 : ReflTransGen edgeComputingDigraph.Adj 5 0 := (ReflTransGen.single h54).trans h40
  have hto0 : ∀ u : Fin 6, ReflTransGen edgeComputingDigraph.Adj u 0 := by
    intro u; fin_cases u
    exacts [.refl, .single h10, h20, h30, h40, h50]
  have hfrom0 : ∀ v : Fin 6, ReflTransGen edgeComputingDigraph.Adj 0 v := by
    intro v; fin_cases v
    exacts [.refl, h01, h02, h03, h04, .single h05]
  exact fun u v ↦ (hto0 u).trans (hfrom0 v)

/-- Binary `6 × 7` agent–arm incidence matrix `C` from Figure 2 (`\label{fig:simulation_setup}`,
`main.tex`, lines 719–728). -/
def edgeComputingAccessMatrix : Matrix (Fin 6) (Fin 7) ℝ :=
  Matrix.of fun i k ↦
    if (i = 0 ∧ k = 0) ∨
       (i = 1 ∧ k = 0) ∨
       (i = 2 ∧ (k = 1 ∨ k = 2 ∨ k = 3)) ∨
       (i = 3 ∧ (k = 3 ∨ k = 4 ∨ k = 5)) ∨
       (i = 4 ∧ k = 5) ∨
       (i = 5 ∧ k = 6)
    then 1 else 0

/-- `edgeComputingAccessMatrix` has binary `{0, 1}` entries. -/
theorem isBinaryAccessMatrix_edgeComputingAccessMatrix :
    IsBinaryAccessMatrix edgeComputingAccessMatrix := by
  intro i k
  unfold edgeComputingAccessMatrix
  simp only [Matrix.of_apply]
  split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- `edgeComputingAccessMatrix` satisfies Assumption 1: every arm is accessible
by at least one agent (`g = [2, 1, 1, 2, 1, 2, 1]`). -/
theorem hasCollectiveArmAccess_edgeComputingAccessMatrix :
    HasCollectiveArmAccess edgeComputingAccessMatrix := by
  intro k
  rw [generationMass_def, Fin.sum_univ_six]
  fin_cases k <;> simp [edgeComputingAccessMatrix]

/-- True arm reward mean vector `\mu = [0.9, 0.8, 0.6, 0.5, 0.3, 0.2, 0.1]` from Section 5
(`\label{eq:arm_means}`, line 707). -/
noncomputable def edgeComputingArmMeans : Fin 7 → ℝ
  | 0 => 9 / 10
  | 1 => 8 / 10
  | 2 => 6 / 10
  | 3 => 5 / 10
  | 4 => 3 / 10
  | 5 => 2 / 10
  | 6 => 1 / 10

/-- All arm means in `edgeComputingArmMeans` lie in `[0, 1]`, with global optimum `\mu^\star = 0.9`
achieved at arm `0` and strictly positive per-step constraint-induced loss `2`. -/
theorem edgeComputingArmMeans_properties :
    (∀ k : Fin 7, 0 ≤ edgeComputingArmMeans k ∧ edgeComputingArmMeans k ≤ 1) ∧
      globalOptimalMean edgeComputingArmMeans = 9 / 10 ∧
      constraintInducedLoss edgeComputingAccessMatrix edgeComputingArmMeans 1 = 2 := by
  refine ⟨fun k ↦ by fin_cases k <;> simp [edgeComputingArmMeans] <;> norm_num, ?_, ?_⟩
  · apply le_antisymm
    · rw [globalOptimalMean_eq_sup']
      refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
      fin_cases k <;> simp [edgeComputingArmMeans] <;> norm_num
    · exact le_globalOptimalMean edgeComputingArmMeans 0
  · have hglob : globalOptimalMean edgeComputingArmMeans = 9 / 10 := by
      apply le_antisymm
      · rw [globalOptimalMean_eq_sup']
        refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
        fin_cases k <;> simp [edgeComputingArmMeans] <;> norm_num
      · exact le_globalOptimalMean edgeComputingArmMeans 0
    have hloc0 : localOptimalMean edgeComputingAccessMatrix edgeComputingArmMeans 0 = 9 / 10 := by
      have hset : accessibleArms edgeComputingAccessMatrix 0 = {0} := by
        ext k; fin_cases k <;> simp [accessibleArms, edgeComputingAccessMatrix]
      simp [localOptimalMean, hset, edgeComputingArmMeans]
    have hloc1 : localOptimalMean edgeComputingAccessMatrix edgeComputingArmMeans 1 = 9 / 10 := by
      have hset : accessibleArms edgeComputingAccessMatrix 1 = {0} := by
        ext k; fin_cases k <;> simp [accessibleArms, edgeComputingAccessMatrix]
      simp [localOptimalMean, hset, edgeComputingArmMeans]
    have hloc2 : localOptimalMean edgeComputingAccessMatrix edgeComputingArmMeans 2 = 8 / 10 := by
      have hset : accessibleArms edgeComputingAccessMatrix 2 = {1, 2, 3} := by
        ext k; fin_cases k <;> simp [accessibleArms, edgeComputingAccessMatrix]
      simp [localOptimalMean, hset, edgeComputingArmMeans]
      norm_num
    have hloc3 : localOptimalMean edgeComputingAccessMatrix edgeComputingArmMeans 3 = 5 / 10 := by
      have hset : accessibleArms edgeComputingAccessMatrix 3 = {3, 4, 5} := by
        ext k; fin_cases k <;> simp [accessibleArms, edgeComputingAccessMatrix]
      simp [localOptimalMean, hset, edgeComputingArmMeans]
      norm_num
    have hloc4 : localOptimalMean edgeComputingAccessMatrix edgeComputingArmMeans 4 = 2 / 10 := by
      have hset : accessibleArms edgeComputingAccessMatrix 4 = {5} := by
        ext k; fin_cases k <;> simp [accessibleArms, edgeComputingAccessMatrix]
      simp [localOptimalMean, hset, edgeComputingArmMeans]
    have hloc5 : localOptimalMean edgeComputingAccessMatrix edgeComputingArmMeans 5 = 1 / 10 := by
      have hset : accessibleArms edgeComputingAccessMatrix 5 = {6} := by
        ext k; fin_cases k <;> simp [accessibleArms, edgeComputingAccessMatrix]
      simp [localOptimalMean, hset, edgeComputingArmMeans]
    rw [constraintInducedLoss_def, Fin.sum_univ_six, hglob, hloc0, hloc1, hloc2, hloc3, hloc4,
      hloc5]
    norm_num

end EdgeComputingSetup

end Papers.arxiv_2603_22881
