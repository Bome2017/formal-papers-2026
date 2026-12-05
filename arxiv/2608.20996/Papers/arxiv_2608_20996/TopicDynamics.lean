module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blekanov I., Gubar E., Fan X., "Bridging
   Semantics and Behavior: An Agent-Based Evolutionary Model of Topic Competition with
   BERTopic", arXiv:2608.20996 (v1), https://arxiv.org/abs/2608.20996v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.EvolutionaryGame.ImitationDynamics
public import Papers.arxiv_2608_20996.PostPayoff

/-!
# Evolutionary Topic Competition Payoff Matrices, Markov Equivalence, and Crossover Thresholds

Formalization of the evolutionary game payoff matrix constructions, noisy pairwise imitation
regimes, and self-versus-opponent sensitivity thresholds from Blekanov, Gubar, and Fan,
*Bridging Semantics and Behavior: An Agent-Based Evolutionary Model of Topic Competition with
BERTopic* (`arXiv:2608.20996v1`).

Given base topic influence scores $P : S \to \mathbb{R}$ extracted from post engagement deciles,
agents interact via either the symmetric additive payoff matrix $A_{ij} = P_i + P_j$
(`additiveTopicMatrix`) or the convex-weighted payoff matrix
$A_{ij}(\alpha) = \alpha P_i + (1 - \alpha) P_j$ (`weightedTopicMatrix`) with $\alpha \in [0, 1]$,
coupled to synchronous finite-population noisy pairwise imitation (`imitationStepPMF`,
`partnerImitationStepPMF`, `imitationTrajectoryPMF`). We establish:

1. **Additive, convex-weighted, and corpus-induced topic payoff matrices**: entrywise formulas,
   diagonal identities, transpose duality, sharp interval bounds $[2, 20]$ for unweighted corpora
   (`corpusAdditiveMatrix_mem_Icc_two_twenty`) and $[1, 30]$ for interaction-weighted corpora
   (`corpusWeightedMatrix_mem_Icc_one_thirty`).
2. **Matrix symmetry trichotomy**: $(A(\alpha))_{ij} - (A(\alpha))_{ji} = (2\alpha - 1)(P_i - P_j)$,
   so `weightedTopicMatrix α P` is symmetric if and only if $\alpha = 1/2$ or $P$ is constant
   (`isSymm_weightedTopicMatrix_iff`).
3. **Exact baseline–midpoint Markov equivalence**: because $A(1/2) = \frac{1}{2} A_{\mathrm{add}}$,
   positive-affine invariance of strict imitate-if-better dynamics yields identical single-agent,
   synchronous one-step, partner-imitation, multi-step trajectory laws, and expected empirical
   topic shares between the $\alpha = 1/2$ weighted game and the additive baseline game across all
   finite populations, topic sets, revision rates $\rho \in [0, 1]$, and noise levels
   $\eta \in [0, 1]$.
4. **Boundary regimes, common-partner rank preservation, and self-reinforcing drift**: at the
   self-perception limit $\alpha = 1$, realized payoffs depend solely on an agent's own topic,
   resampled-opponent and partner imitation coincide identically, the synchronous kernel factors as
   an independent product over agents, and a strictly dominant topic $s^*$ obeys an exact
   closed-form expected-share update (`expectedPopulationShare_weighted_one_of_dominant`,
   `expectedPopulationShare_weighted_one_zero_noise_of_dominant`) exhibiting strict positive drift
   under $\eta = 0$ (`populationShare_lt_expectedPopulationShare_weighted_one_zero_noise`).
5. **Exact crossover thresholds and chamber constancy in $\alpha$**: for mixed encounters with
   $P_{i_1} < P_{i_2}$ and $P_{j_2} < P_{j_1}$, encounter dominance reverses strictly across the
   unique threshold $\alpha^* = \frac{P_{j_1} - P_{j_2}}{(P_{i_2} - P_{i_1}) + (P_{j_1} - P_{j_2})}
   \in (0, 1)$ (`crossoverAlpha`), equals $1/2$ in every symmetric head-to-head encounter, and the
   entire synchronous Markov kernel is piecewise constant on open chambers avoiding crossover
   thresholds (`imitationStepPMF_weightedTopicMatrix_eq_of_lt_iff`,
   `imitationStepPMF_eq_of_disjoint_crossoverAlpha_Icc`).

## Main declarations

* `Papers.arxiv_2608_20996.additiveTopicMatrix`,
  `Papers.arxiv_2608_20996.weightedTopicMatrix`,
  `Papers.arxiv_2608_20996.corpusAdditiveMatrix`,
  `Papers.arxiv_2608_20996.corpusWeightedMatrix`,
  `Papers.arxiv_2608_20996.corpusAdditiveMatrix_mem_Icc_two_twenty`,
  `Papers.arxiv_2608_20996.corpusWeightedMatrix_mem_Icc_one_thirty`: additive, convex-weighted,
  and corpus-level topic payoff matrices and their sharp interval bounds.
* `Papers.arxiv_2608_20996.weightedTopicMatrix_sub_swap`,
  `Papers.arxiv_2608_20996.transpose_weightedTopicMatrix`,
  `Papers.arxiv_2608_20996.isSymm_weightedTopicMatrix_iff`,
  `Papers.arxiv_2608_20996.not_isSymm_weightedTopicMatrix`: matrix symmetry trichotomy.
* `Papers.arxiv_2608_20996.weightedTopicMatrix_half_eq_smul`,
  `Papers.arxiv_2608_20996.agentImitationPMF_weighted_half_eq_additive`,
  `Papers.arxiv_2608_20996.imitationStepPMF_weighted_half_eq_additive`,
  `Papers.arxiv_2608_20996.partnerImitationStepPMF_weighted_half_eq_additive`,
  `Papers.arxiv_2608_20996.imitationTrajectoryPMF_weighted_half_eq_additive`,
  `Papers.arxiv_2608_20996.expectedPopulationShare_weighted_half_eq_additive`,
  `Papers.arxiv_2608_20996.imitationStepPMF_corpusWeighted_half_one_eq_corpusAdditive`:
  exact Markov equivalence between $\alpha = 1/2$ weighted payoffs and additive baseline payoffs.
* `Papers.arxiv_2608_20996.imitationStepPMF_weighted_one_eq_partner`,
  `Papers.arxiv_2608_20996.selfPerceptionAgentPMF`,
  `Papers.arxiv_2608_20996.imitationStepPMF_weighted_one_eq_prodPMF`,
  `Papers.arxiv_2608_20996.expectedPopulationShare_weighted_one_of_dominant`,
  `Papers.arxiv_2608_20996.expectedPopulationShare_weighted_one_zero_noise_of_dominant`,
  `Papers.arxiv_2608_20996.populationShare_lt_expectedPopulationShare_weighted_one_zero_noise`,
  `Papers.arxiv_2608_20996.weightedTopicMatrix_lt_iff_of_pos`: boundary regimes $\alpha \in
  \{0, 1\}$, exact dominant-topic expected share update, strict noiseless drift, and common-partner
  rank preservation.
* `Papers.arxiv_2608_20996.crossoverAlpha`,
  `Papers.arxiv_2608_20996.crossoverAlpha_mem_Ioo`,
  `Papers.arxiv_2608_20996.weightedTopicMatrix_lt_iff_lt_crossoverAlpha`,
  `Papers.arxiv_2608_20996.weightedTopicMatrix_eq_iff_eq_crossoverAlpha`,
  `Papers.arxiv_2608_20996.weightedTopicMatrix_gt_iff_crossoverAlpha_lt`,
  `Papers.arxiv_2608_20996.crossoverAlpha_swap_eq_half`,
  `Papers.arxiv_2608_20996.imitationStepPMF_weightedTopicMatrix_eq_of_lt_iff`,
  `Papers.arxiv_2608_20996.partnerImitationStepPMF_weightedTopicMatrix_eq_of_lt_iff`,
  `Papers.arxiv_2608_20996.imitationStepPMF_eq_of_disjoint_crossoverAlpha_Icc`,
  `Papers.arxiv_2608_20996.imitationStepPMF_weighted_fin2_phase_transition`: exact encounter
  crossover thresholds, open-chamber constancy, and sharp three-regime phase transition on `Fin 2`.

## Source correspondence

* Section 3.3 (line 288) and Section 3.5 (lines 377–383): `additiveTopicMatrix`,
  `weightedTopicMatrix`, `corpusAdditiveMatrix`, `corpusWeightedMatrix`,
  `corpusWeightedMatrix_one_one_one`, `corpusAdditiveMatrix_mem_Icc_two_twenty`,
  `corpusWeightedMatrix_mem_Icc_one_thirty`.
* Section 3.4 (lines 308–340, 317): `weightedTopicMatrix_sub_swap`,
  `isSymm_weightedTopicMatrix_iff`, `not_isSymm_weightedTopicMatrix`, and exact midpoint–baseline
  equivalence (`imitationStepPMF_weighted_half_eq_additive`,
  `imitationTrajectoryPMF_weighted_half_eq_additive`,
  `expectedPopulationShare_weighted_half_eq_additive`).
* Section 4.2 (lines 518–571, especially line 526 on self-reinforcing evolution at large $\alpha$)
  and Section 4.3 (line 728): `imitationStepPMF_weighted_one_eq_partner`,
  `expectedPopulationShare_weighted_one_of_dominant`,
  `expectedPopulationShare_weighted_one_zero_noise_of_dominant`,
  `populationShare_lt_expectedPopulationShare_weighted_one_zero_noise`,
  `crossoverAlpha_swap_eq_half`, `imitationStepPMF_weighted_fin2_phase_transition`.
* Section 4.4 (lines 817–820 on $\alpha$-sensitivity threshold regions): `crossoverAlpha`,
  `crossoverAlpha_mem_Ioo`, `weightedTopicMatrix_lt_iff_lt_crossoverAlpha`,
  `weightedTopicMatrix_eq_iff_eq_crossoverAlpha`, `weightedTopicMatrix_gt_iff_crossoverAlpha_lt`,
  `imitationStepPMF_weightedTopicMatrix_eq_of_lt_iff`,
  `partnerImitationStepPMF_weightedTopicMatrix_eq_of_lt_iff`,
  `imitationStepPMF_eq_of_disjoint_crossoverAlpha_Icc`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib.GameTheory GameTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2608_20996

/-! ### 1. Additive, convex-weighted, and corpus-induced topic payoff matrices -/

section PayoffMatrices

/-- Symmetric additive topic payoff matrix $A_{ij} = P_i + P_j$ constructed from base topic
influence scores $P : S \to \mathbb{R}$. -/
noncomputable def additiveTopicMatrix {S : Type*} (P : S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ P i + P j

/-- Definitional unfolding of `additiveTopicMatrix`. -/
theorem additiveTopicMatrix_def {S : Type*} (P : S → ℝ) :
    additiveTopicMatrix P = Matrix.of fun i j ↦ P i + P j :=
  rfl

/-- Entrywise evaluation of `additiveTopicMatrix`. -/
@[simp, grind =]
theorem additiveTopicMatrix_apply {S : Type*} (P : S → ℝ) (i j : S) :
    additiveTopicMatrix P i j = P i + P j :=
  rfl

/-- Diagonal entries of `additiveTopicMatrix` equal $2 P_i$. -/
theorem additiveTopicMatrix_diag {S : Type*} (P : S → ℝ) (i : S) :
    additiveTopicMatrix P i i = 2 * P i := by
  rw [additiveTopicMatrix_apply]
  ring

/-- `additiveTopicMatrix P` is invariant under matrix transposition. -/
@[simp]
theorem transpose_additiveTopicMatrix {S : Type*} (P : S → ℝ) :
    (additiveTopicMatrix P)ᵀ = additiveTopicMatrix P := by
  ext i j
  simp only [Matrix.transpose_apply, additiveTopicMatrix_apply, add_comm]

/-- For every base payoff vector $P : S \to \mathbb{R}$, `additiveTopicMatrix P` is symmetric. -/
theorem isSymm_additiveTopicMatrix {S : Type*} (P : S → ℝ) :
    (additiveTopicMatrix P).IsSymm :=
  transpose_additiveTopicMatrix P

/-- When $P_i, P_j \in [a, b]$, the additive encounter payoff $P_i + P_j$ lies in $[2a, 2b]$. -/
theorem additiveTopicMatrix_mem_Icc {S : Type*} {P : S → ℝ} {a b : ℝ} {i j : S}
    (hi : P i ∈ Set.Icc a b) (hj : P j ∈ Set.Icc a b) :
    additiveTopicMatrix P i j ∈ Set.Icc (2 * a) (2 * b) := by
  rw [additiveTopicMatrix_apply]
  exact ⟨by linarith [hi.1, hj.1], by linarith [hi.2, hj.2]⟩

/-- When every topic has base payoff at least $1$, every entry of `additiveTopicMatrix P` is at
least $2$. -/
theorem two_le_additiveTopicMatrix_of_one_le {S : Type*} {P : S → ℝ} (hP : ∀ k, 1 ≤ P k)
    (i j : S) :
    2 ≤ additiveTopicMatrix P i j := by
  rw [additiveTopicMatrix_apply]
  linarith [hP i, hP j]

/-- When every topic has base payoff at most $10$, every entry of `additiveTopicMatrix P` is at
most $20$. -/
theorem additiveTopicMatrix_le_twenty_of_le_ten {S : Type*} {P : S → ℝ} (hP : ∀ k, P k ≤ 10)
    (i j : S) :
    additiveTopicMatrix P i j ≤ 20 := by
  rw [additiveTopicMatrix_apply]
  linarith [hP i, hP j]

/-- Convex-weighted topic payoff matrix $A_{ij} = \alpha P_i + (1 - \alpha) P_j$ balancing
self-strategy influence $P_i$ and opponent-strategy influence $P_j$ with weight $\alpha$. -/
noncomputable def weightedTopicMatrix {S : Type*} (α : ℝ) (P : S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ α * P i + (1 - α) * P j

/-- Definitional unfolding of `weightedTopicMatrix`. -/
theorem weightedTopicMatrix_def {S : Type*} (α : ℝ) (P : S → ℝ) :
    weightedTopicMatrix α P = Matrix.of fun i j ↦ α * P i + (1 - α) * P j :=
  rfl

/-- Entrywise evaluation of `weightedTopicMatrix`. -/
@[simp, grind =]
theorem weightedTopicMatrix_apply {S : Type*} (α : ℝ) (P : S → ℝ) (i j : S) :
    weightedTopicMatrix α P i j = α * P i + (1 - α) * P j :=
  rfl

/-- Same-topic interactions under `weightedTopicMatrix` recover the intrinsic topic payoff $P_i$
for every $\alpha \in \mathbb{R}$. -/
@[simp high]
theorem weightedTopicMatrix_diag {S : Type*} (α : ℝ) (P : S → ℝ) (i : S) :
    weightedTopicMatrix α P i i = P i := by
  rw [weightedTopicMatrix_apply]
  ring

/-- Convex-hull interval preservation: for $\alpha \in [0, 1]$ and $P_i, P_j \in [a, b]$, the
weighted encounter payoff $A_{ij}(\alpha)$ lies in $[a, b]$. -/
theorem weightedTopicMatrix_mem_Icc {S : Type*} {α a b : ℝ} {P : S → ℝ} (hα : α ∈ Set.Icc 0 1)
    {i j : S} (hi : P i ∈ Set.Icc a b) (hj : P j ∈ Set.Icc a b) :
    weightedTopicMatrix α P i j ∈ Set.Icc a b := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  rw [weightedTopicMatrix_apply]
  refine ⟨?_, ?_⟩
  · calc
      a = α * a + (1 - α) * a := by ring
      _ ≤ α * P i + (1 - α) * P j :=
        add_le_add (mul_le_mul_of_nonneg_left hi.1 hα.1) (mul_le_mul_of_nonneg_left hj.1 h1α)
  · calc
      α * P i + (1 - α) * P j ≤ α * b + (1 - α) * b :=
        add_le_add (mul_le_mul_of_nonneg_left hi.2 hα.1) (mul_le_mul_of_nonneg_left hj.2 h1α)
      _ = b := by ring

/-- For $\alpha \in [0, 1]$, `weightedTopicMatrix α P i j` lies between $\min(P_i, P_j)$ and
$\max(P_i, P_j)$. -/
theorem weightedTopicMatrix_mem_Icc_min_max {S : Type*} {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    (P : S → ℝ) (i j : S) :
    weightedTopicMatrix α P i j ∈ Set.Icc (min (P i) (P j)) (max (P i) (P j)) :=
  weightedTopicMatrix_mem_Icc hα ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩

/-- End-to-end unweighted corpus additive payoff matrix whose base topic payoffs are the empirical
post-decile topic averages `topicPayoff (topics i) posts`. -/
noncomputable def corpusAdditiveMatrix {S κ : Type*} (topics : S → Finset κ)
    (posts : κ → PostRanks) : Matrix S S ℝ :=
  additiveTopicMatrix fun i ↦ topicPayoff (topics i) posts

/-- Definitional unfolding of `corpusAdditiveMatrix`. -/
theorem corpusAdditiveMatrix_def {S κ : Type*} (topics : S → Finset κ)
    (posts : κ → PostRanks) :
    corpusAdditiveMatrix topics posts =
      additiveTopicMatrix fun i ↦ topicPayoff (topics i) posts :=
  rfl

/-- Entrywise evaluation of `corpusAdditiveMatrix`. -/
@[simp, grind =]
theorem corpusAdditiveMatrix_apply {S κ : Type*} (topics : S → Finset κ)
    (posts : κ → PostRanks) (i j : S) :
    corpusAdditiveMatrix topics posts i j =
      topicPayoff (topics i) posts + topicPayoff (topics j) posts :=
  rfl

/-- `corpusAdditiveMatrix topics posts` is symmetric for any topic assignment and post corpus. -/
theorem isSymm_corpusAdditiveMatrix {S κ : Type*} (topics : S → Finset κ)
    (posts : κ → PostRanks) :
    (corpusAdditiveMatrix topics posts).IsSymm :=
  isSymm_additiveTopicMatrix _

/-- When every topic contains at least one post, all entries of `corpusAdditiveMatrix` lie in the
closed interval $[2, 20]$. -/
theorem corpusAdditiveMatrix_mem_Icc_two_twenty {S κ : Type*} {topics : S → Finset κ}
    (htopics : ∀ i, (topics i).Nonempty) (posts : κ → PostRanks) (i j : S) :
    corpusAdditiveMatrix topics posts i j ∈ Set.Icc 2 20 := by
  rw [corpusAdditiveMatrix_def]
  exact ⟨two_le_additiveTopicMatrix_of_one_le (fun k ↦ one_le_topicPayoff (htopics k) posts) i j,
    additiveTopicMatrix_le_twenty_of_le_ten (fun k ↦ topicPayoff_le_ten (htopics k) posts) i j⟩

/-- End-to-end interaction-weighted corpus payoff matrix combining convex game weight $\alpha$ with
post interaction-dimension weights $(\beta, \gamma, \delta)$ via `weightedTopicPayoff`. -/
noncomputable def corpusWeightedMatrix {S κ : Type*} (α β γ δ : ℝ) (topics : S → Finset κ)
    (posts : κ → PostRanks) : Matrix S S ℝ :=
  weightedTopicMatrix α fun i ↦ weightedTopicPayoff β γ δ (topics i) posts

/-- Definitional unfolding of `corpusWeightedMatrix`. -/
theorem corpusWeightedMatrix_def {S κ : Type*} (α β γ δ : ℝ) (topics : S → Finset κ)
    (posts : κ → PostRanks) :
    corpusWeightedMatrix α β γ δ topics posts =
      weightedTopicMatrix α fun i ↦ weightedTopicPayoff β γ δ (topics i) posts :=
  rfl

/-- Entrywise evaluation of `corpusWeightedMatrix`. -/
@[simp, grind =]
theorem corpusWeightedMatrix_apply {S κ : Type*} (α β γ δ : ℝ) (topics : S → Finset κ)
    (posts : κ → PostRanks) (i j : S) :
    corpusWeightedMatrix α β γ δ topics posts i j =
      α * weightedTopicPayoff β γ δ (topics i) posts +
        (1 - α) * weightedTopicPayoff β γ δ (topics j) posts :=
  rfl

/-- At equal interaction weights $(\beta, \gamma, \delta) = (1, 1, 1)$, `corpusWeightedMatrix`
reduces to `weightedTopicMatrix` over unweighted `topicPayoff`. -/
@[simp]
theorem corpusWeightedMatrix_one_one_one {S κ : Type*} (α : ℝ) (topics : S → Finset κ)
    (posts : κ → PostRanks) :
    corpusWeightedMatrix α 1 1 1 topics posts =
      weightedTopicMatrix α fun i ↦ topicPayoff (topics i) posts := by
  ext i j
  simp only [corpusWeightedMatrix_apply, weightedTopicPayoff_one_one_one,
    weightedTopicMatrix_apply]

/-- For $\alpha \in [0, 1]$, admissible interaction weights $(\beta, \gamma, \delta) \in [1, 3]^3$,
and nonempty topics, all entries of `corpusWeightedMatrix` lie in $[1, 30]$. -/
theorem corpusWeightedMatrix_mem_Icc_one_thirty {S κ : Type*} {α β γ δ : ℝ}
    (hα : α ∈ Set.Icc 0 1) (hw : IsInteractionWeightTriple β γ δ) {topics : S → Finset κ}
    (htopics : ∀ i, (topics i).Nonempty) (posts : κ → PostRanks) (i j : S) :
    corpusWeightedMatrix α β γ δ topics posts i j ∈ Set.Icc 1 30 := by
  rw [corpusWeightedMatrix_def]
  exact weightedTopicMatrix_mem_Icc hα (weightedTopicPayoff_mem_Icc hw (htopics i) posts)
    (weightedTopicPayoff_mem_Icc hw (htopics j) posts)

end PayoffMatrices

/-! ### 2. Matrix symmetry trichotomy -/

section SymmetryTrichotomy

/-- Transposing `weightedTopicMatrix α P` reflects the convexity weight across $1/2$:
$(A(\alpha))^{\mathsf{T}} = A(1 - \alpha)$. -/
@[simp]
theorem transpose_weightedTopicMatrix {S : Type*} (α : ℝ) (P : S → ℝ) :
    (weightedTopicMatrix α P)ᵀ = weightedTopicMatrix (1 - α) P := by
  ext i j
  simp only [Matrix.transpose_apply, weightedTopicMatrix_apply]
  ring

/-- Antisymmetric payoff gap between opposite off-diagonal entries of `weightedTopicMatrix`:
$A_{ij}(\alpha) - A_{ji}(\alpha) = (2\alpha - 1)(P_i - P_j)$. -/
theorem weightedTopicMatrix_sub_swap {S : Type*} (α : ℝ) (P : S → ℝ) (i j : S) :
    weightedTopicMatrix α P i j - weightedTopicMatrix α P j i = (2 * α - 1) * (P i - P j) := by
  simp only [weightedTopicMatrix_apply]
  ring

/-- Exact symmetry trichotomy for `weightedTopicMatrix`: $(A(\alpha))_{ij} = (A(\alpha))_{ji}$ holds
for all $i, j \in S$ if and only if $\alpha = 1/2$ or all topics have identical base payoff. -/
theorem isSymm_weightedTopicMatrix_iff {S : Type*} (α : ℝ) (P : S → ℝ) :
    (weightedTopicMatrix α P).IsSymm ↔ α = 1 / 2 ∨ ∀ i j : S, P i = P j := by
  constructor
  · intro hsym
    by_cases hα : α = 1 / 2
    · exact Or.inl hα
    · refine Or.inr fun i j ↦ ?_
      have h2α : 2 * α - 1 ≠ 0 := fun h0 ↦ hα (by linarith)
      have hswap : weightedTopicMatrix α P j i = weightedTopicMatrix α P i j := hsym.apply i j
      have hprod : (2 * α - 1) * (P i - P j) = 0 := by
        rw [← weightedTopicMatrix_sub_swap, hswap, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left h2α)
  · rintro (rfl | hconst)
    · rw [Matrix.IsSymm, transpose_weightedTopicMatrix]
      norm_num
    · ext i j
      simp only [Matrix.transpose_apply, weightedTopicMatrix_apply, hconst j i]

/-- At the midpoint $\alpha = 1/2$, `weightedTopicMatrix` is symmetric for every $P$. -/
theorem isSymm_weightedTopicMatrix_half {S : Type*} (P : S → ℝ) :
    (weightedTopicMatrix (1 / 2) P).IsSymm :=
  (isSymm_weightedTopicMatrix_iff (1 / 2) P).mpr (Or.inl rfl)

/-- Whenever $\alpha \ne 1/2$ and at least two topics have distinct base payoffs, the weighted
topic payoff matrix is non-symmetric. -/
theorem not_isSymm_weightedTopicMatrix {S : Type*} {α : ℝ} {P : S → ℝ} (hα : α ≠ 1 / 2)
    (hP : ∃ i j : S, P i ≠ P j) :
    ¬ (weightedTopicMatrix α P).IsSymm := by
  rw [isSymm_weightedTopicMatrix_iff]
  rintro (h1 | h2)
  · exact hα h1
  · rcases hP with ⟨i, j, hij⟩
    exact hij (h2 i j)

end SymmetryTrichotomy

/-! ### 3. Exact baseline–midpoint Markov equivalence -/

section BaselineMidpointEquivalence

/-- At $\alpha = 1/2$, `weightedTopicMatrix` equals $\frac{1}{2}$ times `additiveTopicMatrix`. -/
theorem weightedTopicMatrix_half_eq_smul {S : Type*} (P : S → ℝ) :
    weightedTopicMatrix (1 / 2) P = (1 / 2 : ℝ) • additiveTopicMatrix P := by
  ext i j
  simp only [weightedTopicMatrix_apply, Matrix.smul_apply, additiveTopicMatrix_apply, smul_eq_mul]
  ring

/-- Pointwise positive-affine representation of `weightedTopicMatrix (1 / 2) P` in terms of
`additiveTopicMatrix P`. -/
theorem weightedTopicMatrix_half_apply_eq_affine {S : Type*} (P : S → ℝ) (i j : S) :
    weightedTopicMatrix (1 / 2) P i j = (1 / 2 : ℝ) * additiveTopicMatrix P i j + 0 := by
  simp only [weightedTopicMatrix_apply, additiveTopicMatrix_apply]
  ring

/-- Matrix-level positive-affine representation `A(1/2) = (1/2) * A_add + 0` matching the
hypothesis of `imitationStepPMF_affine`. -/
theorem weightedTopicMatrix_half_eq_affine {S : Type*} (P : S → ℝ) :
    weightedTopicMatrix (1 / 2) P =
      Matrix.of fun i j ↦ (1 / 2 : ℝ) * additiveTopicMatrix P i j + 0 := by
  ext i j
  exact weightedTopicMatrix_half_apply_eq_affine P i j

/-- Single-agent partner imitation at $\alpha = 1/2$ coincides identically with the additive
baseline game. -/
theorem agentPartnerImitationPMF_weighted_half_eq_additive {ι S : Type*} [Fintype S] [Nonempty S]
    (P : S → ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1)
    (cfg : ι → S) (opp : ι → ι) (a : ι) :
    agentPartnerImitationPMF (weightedTopicMatrix (1 / 2) P) ρ η hρ hη cfg opp a =
      agentPartnerImitationPMF (additiveTopicMatrix P) ρ η hρ hη cfg opp a := by
  rw [weightedTopicMatrix_half_eq_affine]
  exact agentPartnerImitationPMF_affine (additiveTopicMatrix P) (by norm_num) 0 ρ η hρ hη
    cfg opp a

section MarkovEquivalence

variable {ι S : Type*} [Fintype ι] [Fintype S] [Nonempty S]

/-- Single-agent resampled-opponent imitation at $\alpha = 1/2$ coincides identically with the
additive baseline game. -/
theorem agentImitationPMF_weighted_half_eq_additive (P : S → ℝ) (ρ η : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι)
    (cfg : ι → S) (opp : ι → ι) (a : ι) :
    agentImitationPMF (weightedTopicMatrix (1 / 2) P) ρ η hρ hη hcard cfg opp a =
      agentImitationPMF (additiveTopicMatrix P) ρ η hρ hη hcard cfg opp a := by
  rw [weightedTopicMatrix_half_eq_affine]
  exact agentImitationPMF_affine (additiveTopicMatrix P) (by norm_num) 0 ρ η hρ hη hcard cfg opp a

/-- Synchronous one-step Markov transition equivalence: `weightedTopicMatrix (1 / 2) P` and
`additiveTopicMatrix P` induce the exact same population transition kernel `imitationStepPMF`. -/
theorem imitationStepPMF_weighted_half_eq_additive (P : S → ℝ) (ρ η : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) (cfg : ι → S) :
    imitationStepPMF (weightedTopicMatrix (1 / 2) P) ρ η hρ hη hcard cfg =
      imitationStepPMF (additiveTopicMatrix P) ρ η hρ hη hcard cfg := by
  rw [weightedTopicMatrix_half_eq_affine]
  exact imitationStepPMF_affine (additiveTopicMatrix P) (by norm_num) 0 ρ η hρ hη hcard cfg

/-- Synchronous one-step partner-imitation equivalence between `weightedTopicMatrix (1 / 2) P` and
`additiveTopicMatrix P`. -/
theorem partnerImitationStepPMF_weighted_half_eq_additive (P : S → ℝ) (ρ η : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) (cfg : ι → S) :
    partnerImitationStepPMF (weightedTopicMatrix (1 / 2) P) ρ η hρ hη hcard cfg =
      partnerImitationStepPMF (additiveTopicMatrix P) ρ η hρ hη hcard cfg := by
  rw [weightedTopicMatrix_half_eq_affine]
  exact partnerImitationStepPMF_affine (additiveTopicMatrix P) (by norm_num) 0 ρ η hρ hη hcard cfg

/-- Multi-step Markov trajectory equivalence: at every time step $t \in \mathbb{N}$, the $\alpha =
1/2$ weighted game and the additive baseline game generate identical configuration distributions. -/
theorem imitationTrajectoryPMF_weighted_half_eq_additive (P : S → ℝ) (ρ η : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι)
    (cfg₀ : ι → S) (t : ℕ) :
    imitationTrajectoryPMF (weightedTopicMatrix (1 / 2) P) ρ η hρ hη hcard cfg₀ t =
      imitationTrajectoryPMF (additiveTopicMatrix P) ρ η hρ hη hcard cfg₀ t := by
  rw [weightedTopicMatrix_half_eq_affine]
  exact imitationTrajectoryPMF_affine (additiveTopicMatrix P) (by norm_num) 0 ρ η hρ hη hcard
    cfg₀ t

/-- Expected empirical population shares along any $t$-step trajectory coincide identically between
`weightedTopicMatrix (1 / 2) P` and `additiveTopicMatrix P`. -/
theorem expectedPopulationShare_weighted_half_eq_additive (P : S → ℝ) (ρ η : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι)
    (cfg₀ : ι → S) (t : ℕ) (s : S) :
    expectedPopulationShare
        (imitationTrajectoryPMF (weightedTopicMatrix (1 / 2) P) ρ η hρ hη hcard cfg₀ t) s =
      expectedPopulationShare
        (imitationTrajectoryPMF (additiveTopicMatrix P) ρ η hρ hη hcard cfg₀ t) s := by
  rw [imitationTrajectoryPMF_weighted_half_eq_additive]

/-- One-step expected empirical population shares coincide identically between
`weightedTopicMatrix (1 / 2) P` and `additiveTopicMatrix P`. -/
theorem expectedPopulationShare_imitationStepPMF_weighted_half_eq_additive (P : S → ℝ) (ρ η : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι)
    (cfg : ι → S) (s : S) :
    expectedPopulationShare
        (imitationStepPMF (weightedTopicMatrix (1 / 2) P) ρ η hρ hη hcard cfg) s =
      expectedPopulationShare
        (imitationStepPMF (additiveTopicMatrix P) ρ η hρ hη hcard cfg) s := by
  rw [imitationStepPMF_weighted_half_eq_additive]

/-- End-to-end corpus Markov equivalence: for any post corpus and topic assignment, the midpoint
equal-dimension weighted matrix `corpusWeightedMatrix (1 / 2) 1 1 1` and `corpusAdditiveMatrix`
induce identical synchronous population Markov transitions. -/
theorem imitationStepPMF_corpusWeighted_half_one_eq_corpusAdditive {κ : Type*}
    (topics : S → Finset κ) (posts : κ → PostRanks) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) (cfg : ι → S) :
    imitationStepPMF (corpusWeightedMatrix (1 / 2) 1 1 1 topics posts) ρ η hρ hη hcard cfg =
      imitationStepPMF (corpusAdditiveMatrix topics posts) ρ η hρ hη hcard cfg := by
  rw [corpusWeightedMatrix_one_one_one, corpusAdditiveMatrix_def]
  exact imitationStepPMF_weighted_half_eq_additive _ ρ η hρ hη hcard cfg

/-- End-to-end multi-step trajectory equivalence between `corpusWeightedMatrix (1 / 2) 1 1 1` and
`corpusAdditiveMatrix`. -/
theorem imitationTrajectoryPMF_corpusWeighted_half_one_eq_corpusAdditive {κ : Type*}
    (topics : S → Finset κ) (posts : κ → PostRanks) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) (cfg₀ : ι → S) (t : ℕ) :
    imitationTrajectoryPMF (corpusWeightedMatrix (1 / 2) 1 1 1 topics posts) ρ η hρ hη hcard
        cfg₀ t =
      imitationTrajectoryPMF (corpusAdditiveMatrix topics posts) ρ η hρ hη hcard cfg₀ t := by
  rw [corpusWeightedMatrix_one_one_one, corpusAdditiveMatrix_def]
  exact imitationTrajectoryPMF_weighted_half_eq_additive _ ρ η hρ hη hcard cfg₀ t

end MarkovEquivalence

end BaselineMidpointEquivalence

/-! ### 4. Boundary regimes, common-partner rank preservation, and self-reinforcing drift -/

section BoundaryRegimesAndDrift

/-- Self-perception limit ($\alpha = 1$): every entry in row $i$ of `weightedTopicMatrix 1 P`
equals $P_i$, independent of the opponent's topic $j$. -/
@[simp high]
theorem weightedTopicMatrix_one_apply {S : Type*} (P : S → ℝ) (i j : S) :
    weightedTopicMatrix 1 P i j = P i := by
  simp only [weightedTopicMatrix_apply, one_mul, sub_self, zero_mul, add_zero]

/-- At $\alpha = 1$, every agent's realized payoff equals its own topic's base influence
$P_{\mathrm{cfg}(a)}$, independent of the interaction matching $\mathrm{opp}$. -/
theorem realizedPayoff_weighted_one {ι S : Type*} (P : S → ℝ) (cfg : ι → S) (opp : ι → ι)
    (a : ι) :
    realizedPayoff (weightedTopicMatrix 1 P) cfg opp a = P (cfg a) := by
  rw [realizedPayoff_apply, weightedTopicMatrix_one_apply]

/-- Opponent-perception limit ($\alpha = 0$): every entry in column $j$ of
`weightedTopicMatrix 0 P` equals $P_j$, independent of the agent's own topic $i$. -/
@[simp high]
theorem weightedTopicMatrix_zero_apply {S : Type*} (P : S → ℝ) (i j : S) :
    weightedTopicMatrix 0 P i j = P j := by
  simp only [weightedTopicMatrix_apply, zero_mul, sub_zero, one_mul, zero_add]

/-- At $\alpha = 0$, agent $a$'s realized payoff equals its matched partner's topic influence
$P_{\mathrm{cfg}(\mathrm{opp}(a))}$. -/
theorem realizedPayoff_weighted_zero {ι S : Type*} (P : S → ℝ) (cfg : ι → S) (opp : ι → ι)
    (a : ι) :
    realizedPayoff (weightedTopicMatrix 0 P) cfg opp a = P (cfg (opp a)) := by
  rw [realizedPayoff_apply, weightedTopicMatrix_zero_apply]

/-- Common-partner rank preservation for `weightedTopicMatrix`: for every $\alpha > 0$ and fixed
opponent strategy $j$, $A_{i_1 j}(\alpha) < A_{i_2 j}(\alpha)$ holds iff $P_{i_1} < P_{i_2}$. -/
theorem weightedTopicMatrix_lt_iff_of_pos {S : Type*} {α : ℝ} (hα : 0 < α) (P : S → ℝ)
    (i₁ i₂ j : S) :
    weightedTopicMatrix α P i₁ j < weightedTopicMatrix α P i₂ j ↔ P i₁ < P i₂ := by
  simp only [weightedTopicMatrix_apply, add_lt_add_iff_right, mul_lt_mul_iff_right₀ hα]

/-- Common-partner rank preservation for `additiveTopicMatrix`: $A_{i_1 j} < A_{i_2 j}$ holds iff
$P_{i_1} < P_{i_2}$. -/
theorem additiveTopicMatrix_lt_iff {S : Type*} (P : S → ℝ) (i₁ i₂ j : S) :
    additiveTopicMatrix P i₁ j < additiveTopicMatrix P i₂ j ↔ P i₁ < P i₂ := by
  simp only [additiveTopicMatrix_apply, add_lt_add_iff_right]

/-- Against a common opponent topic $j$, `imitateChoice` under `weightedTopicMatrix α P` for any
$\alpha > 0$ agrees with intrinsic-payoff comparison `imitateChoice i₁ i₂ (P i₁) (P i₂)`. -/
theorem imitateChoice_weightedTopicMatrix_common_partner {S : Type*} {α : ℝ} (hα : 0 < α)
    (P : S → ℝ) (i₁ i₂ j : S) :
    imitateChoice i₁ i₂ (weightedTopicMatrix α P i₁ j) (weightedTopicMatrix α P i₂ j) =
      imitateChoice i₁ i₂ (P i₁) (P i₂) := by
  simp only [imitateChoice_def, weightedTopicMatrix_lt_iff_of_pos hα]

private lemma map_imitateChoice_dominant_of_eq {ι S : Type*} [Fintype ι] {P : S → ℝ} {sStar : S}
    (hcard : 2 ≤ Fintype.card ι) (hdom : ∀ s : S, s ≠ sStar → P s < P sStar) {cfg : ι → S}
    {a : ι} (ha : cfg a = sStar) :
    ((uniformOtherPMF hcard a).map fun b ↦
      imitateChoice (cfg a) (cfg b) (P (cfg a)) (P (cfg b))) = PMF.pure sStar := by
  have hconst :
      (fun b : ι ↦ imitateChoice (cfg a) (cfg b) (P (cfg a)) (P (cfg b))) =
        Function.const ι sStar := by
    funext b
    rw [ha, Function.const_apply]
    by_cases hb : cfg b = sStar
    · rw [hb, imitateChoice_self]
    · exact imitateChoice_of_le _ _ (hdom (cfg b) hb).le
  rw [hconst, PMF.map_const]

private lemma map_imitateChoice_dominant_apply_of_ne {ι S : Type*} [Fintype ι] {P : S → ℝ}
    {sStar : S} (hcard : 2 ≤ Fintype.card ι) (hdom : ∀ s : S, s ≠ sStar → P s < P sStar)
    {cfg : ι → S} {a : ι} (ha : cfg a ≠ sStar) :
    ((uniformOtherPMF hcard a).map fun b ↦
      imitateChoice (cfg a) (cfg b) (P (cfg a)) (P (cfg b))) sStar =
      (strategyCount cfg sStar : ℝ≥0∞) * ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have hiff : ∀ b : ι,
      sStar = imitateChoice (cfg a) (cfg b) (P (cfg a)) (P (cfg b)) ↔ cfg b = sStar := by
    intro b
    constructor
    · intro heq
      by_cases hb : cfg b = sStar
      · exact hb
      · rw [imitateChoice_def] at heq
        split_ifs at heq
        · exact absurd heq.symm hb
        · exact absurd heq.symm ha
    · intro hb
      rw [imitateChoice_of_lt _ _ (hb ▸ hdom (cfg a) ha), hb]
  have hterm : ∀ b : ι,
      (if sStar = imitateChoice (cfg a) (cfg b) (P (cfg a)) (P (cfg b)) then
        uniformOtherPMF hcard a b else 0) =
      if cfg b = sStar then ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
    intro b
    rw [hiff b]
    by_cases hb : cfg b = sStar
    · have hba : b ≠ a := fun hba ↦ ha (hba ▸ hb)
      rw [ite_eq_left hb, ite_eq_left hb, uniformOtherPMF_apply_of_ne hcard hba]
    · rw [ite_eq_right hb, ite_eq_right hb]
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, strategyCount_def]

section SelfPerceptionDynamics

variable {ι S : Type*} [Fintype ι] [Fintype S] [Nonempty S]

/-- Protocol coincidence at $\alpha = 1$: because `weightedTopicMatrix 1 P` is row-constant,
resampled-opponent imitation and direct partner imitation induce identical Markov transitions. -/
theorem imitationStepPMF_weighted_one_eq_partner (P : S → ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) (cfg : ι → S) :
    imitationStepPMF (weightedTopicMatrix 1 P) ρ η hρ hη hcard cfg =
      partnerImitationStepPMF (weightedTopicMatrix 1 P) ρ η hρ hη hcard cfg :=
  imitationStepPMF_eq_partnerImitationStepPMF_of_row_const
    (fun i j k ↦ by rw [weightedTopicMatrix_one_apply, weightedTopicMatrix_one_apply])
    ρ η hρ hη hcard cfg

/-- Matching-independent single-agent revision law at $\alpha = 1$: agent $a$ compares intrinsic
topic influences $P_{\mathrm{cfg}(a)}$ and $P_{\mathrm{cfg}(b)}$ against a uniformly drawn distinct
peer $b$. -/
noncomputable def selfPerceptionAgentPMF (P : S → ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) (cfg : ι → S) (a : ι) : PMF S :=
  noisyRevisionPMF ρ η hρ hη (cfg a)
    ((uniformOtherPMF hcard a).map fun b ↦
      imitateChoice (cfg a) (cfg b) (P (cfg a)) (P (cfg b)))

/-- Definitional unfolding of `selfPerceptionAgentPMF`. -/
theorem selfPerceptionAgentPMF_def (P : S → ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) (cfg : ι → S) (a : ι) :
    selfPerceptionAgentPMF P ρ η hρ hη hcard cfg a =
      noisyRevisionPMF ρ η hρ hη (cfg a)
        ((uniformOtherPMF hcard a).map fun b ↦
          imitateChoice (cfg a) (cfg b) (P (cfg a)) (P (cfg b))) :=
  rfl

/-- Pointwise evaluation of `selfPerceptionAgentPMF`. -/
@[simp, grind =]
theorem selfPerceptionAgentPMF_apply (P : S → ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) (cfg : ι → S) (a : ι) (s : S) :
    selfPerceptionAgentPMF P ρ η hρ hη hcard cfg a s =
      ENNReal.ofReal (1 - ρ) * PMF.pure (cfg a) s +
        ENNReal.ofReal (ρ * η) * uniformStrategyPMF S s +
        ENNReal.ofReal (ρ * (1 - η)) *
          ((uniformOtherPMF hcard a).map fun b ↦
            imitateChoice (cfg a) (cfg b) (P (cfg a)) (P (cfg b))) s := by
  rw [selfPerceptionAgentPMF_def, noisyRevisionPMF_apply]

/-- At $\alpha = 1$, `agentImitationPMF` equals `selfPerceptionAgentPMF` for every interaction
matching $\mathrm{opp}$. -/
theorem agentImitationPMF_weighted_one_eq (P : S → ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) (cfg : ι → S) (opp : ι → ι) (a : ι) :
    agentImitationPMF (weightedTopicMatrix 1 P) ρ η hρ hη hcard cfg opp a =
      selfPerceptionAgentPMF P ρ η hρ hη hcard cfg a := by
  ext s
  simp only [agentImitationPMF_apply, selfPerceptionAgentPMF_apply, realizedPayoff_weighted_one]

/-- Independent-product factorization at $\alpha = 1$: synchronous population revision reduces to
the product distribution of `selfPerceptionAgentPMF` across agents. -/
theorem imitationStepPMF_weighted_one_eq_prodPMF (P : S → ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) (cfg : ι → S) :
    imitationStepPMF (weightedTopicMatrix 1 P) ρ η hρ hη hcard cfg =
      ProbabilityTheory.prodPMF (selfPerceptionAgentPMF P ρ η hρ hη hcard cfg) := by
  rw [imitationStepPMF_def]
  simp_rw [agentImitationPMF_weighted_one_eq, PMF.bind_const]

private lemma toProbDist_noisyRevisionPMF [DecidableEq S] {ρ η : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (s₀ : S) (q : PMF S) (s : S) :
    (noisyRevisionPMF ρ η hρ hη s₀ q).toProbDist s =
      (1 - ρ) * (if s = s₀ then 1 else 0) +
        ρ * η / (Fintype.card S : ℝ) +
        ρ * (1 - η) * q.toProbDist s := by
  have h1 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have h2 : 0 ≤ ρ * η := mul_nonneg hρ.1 hη.1
  have h3 : 0 ≤ ρ * (1 - η) := mul_nonneg hρ.1 (sub_nonneg.mpr hη.2)
  have hf1 : ENNReal.ofReal (1 - ρ) * PMF.pure s₀ s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((PMF.pure s₀).apply_ne_top s)
  have hf2 : ENNReal.ofReal (ρ * η) * uniformStrategyPMF S s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((uniformStrategyPMF S).apply_ne_top s)
  have hf3 : ENNReal.ofReal (ρ * (1 - η)) * q s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (q.apply_ne_top s)
  rw [PMF.toProbDist_apply, noisyRevisionPMF_apply,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) hf3,
    ENNReal.toReal_add hf1 hf2,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, ENNReal.toReal_ofReal h3,
    uniformStrategyPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← div_eq_mul_inv, PMF.toProbDist_apply q s, PMF.pure_apply]
  split_ifs <;> simp

/-- At $\alpha = 1$ and $\eta = 0$, an agent already playing a strictly dominant topic $s^*$
retains $s^*$ with probability $1$. -/
theorem agentImitationPMF_weighted_one_zero_noise_of_eq {P : S → ℝ} {sStar : S}
    (hdom : ∀ s : S, s ≠ sStar → P s < P sStar) (ρ : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : (0 : ℝ) ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) {cfg : ι → S} (opp : ι → ι)
    {a : ι} (ha : cfg a = sStar) :
    agentImitationPMF (weightedTopicMatrix 1 P) ρ 0 hρ hη hcard cfg opp a = PMF.pure sStar := by
  rw [agentImitationPMF_weighted_one_eq]
  ext s
  have hsum : ENNReal.ofReal (1 - ρ) + ENNReal.ofReal ρ = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hρ.2) hρ.1, sub_add_cancel, ENNReal.ofReal_one]
  rw [selfPerceptionAgentPMF_apply, map_imitateChoice_dominant_of_eq hcard hdom ha, ha]
  simp only [mul_zero, ENNReal.ofReal_zero, zero_mul, add_zero, sub_zero, mul_one]
  rw [← add_mul, hsum, one_mul]

/-- At $\alpha = 1$ and $\eta = 0$, an agent playing $s \ne s^*$ switches to the strictly dominant
topic $s^*$ with exact real probability $\rho \, N_{\mathrm{cfg}}(s^*) / (|\iota| - 1)$. -/
theorem toProbDist_agentImitationPMF_weighted_one_zero_noise_of_ne {P : S → ℝ} {sStar : S}
    (hdom : ∀ s : S, s ≠ sStar → P s < P sStar) (ρ : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : (0 : ℝ) ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) {cfg : ι → S} (opp : ι → ι)
    {a : ι} (ha : cfg a ≠ sStar) :
    (agentImitationPMF (weightedTopicMatrix 1 P) ρ 0 hρ hη hcard cfg opp a).toProbDist sStar =
      ρ * (strategyCount cfg sStar : ℝ) / ((Fintype.card ι : ℝ) - 1) := by
  classical
  rw [agentImitationPMF_weighted_one_eq, selfPerceptionAgentPMF_def,
    toProbDist_noisyRevisionPMF hρ hη, ite_eq_right ha.symm, PMF.toProbDist_apply,
    map_imitateChoice_dominant_apply_of_ne hcard hdom ha, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_sub (by omega), Nat.cast_one]
  ring

/-- Closed-form one-step expected population share of a strictly dominant topic $s^*$ at the
self-perception limit $\alpha = 1$ across all revision rates $\rho \in [0, 1]$ and noise levels
$\eta \in [0, 1]$. -/
theorem expectedPopulationShare_weighted_one_of_dominant {P : S → ℝ} {sStar : S}
    (hdom : ∀ s : S, s ≠ sStar → P s < P sStar) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) (cfg : ι → S) :
    expectedPopulationShare
        (imitationStepPMF (weightedTopicMatrix 1 P) ρ η hρ hη hcard cfg) sStar =
      (1 - ρ * η) * populationShare cfg sStar +
        ρ * η / (Fintype.card S : ℝ) +
        ρ * (1 - η) * populationShare cfg sStar *
          (((Fintype.card ι : ℝ) - (strategyCount cfg sStar : ℝ)) /
            ((Fintype.card ι : ℝ) - 1)) := by
  classical
  let f : ι → ℝ := fun a ↦ (selfPerceptionAgentPMF P ρ η hρ hη hcard cfg a).toProbDist sStar
  have hf_eq : ∀ a : ι, cfg a = sStar →
      f a = (1 - ρ * η) + ρ * η / (Fintype.card S : ℝ) := by
    intro a ha
    change (selfPerceptionAgentPMF P ρ η hρ hη hcard cfg a).toProbDist sStar = _
    rw [selfPerceptionAgentPMF_def, toProbDist_noisyRevisionPMF hρ hη,
      map_imitateChoice_dominant_of_eq hcard hdom ha, ite_eq_left ha.symm, PMF.toProbDist_apply,
      PMF.pure_apply_self, ENNReal.toReal_one]
    ring
  have hf_ne : ∀ a : ι, cfg a ≠ sStar →
      f a = ρ * η / (Fintype.card S : ℝ) +
        ρ * (1 - η) * ((strategyCount cfg sStar : ℝ) / ((Fintype.card ι : ℝ) - 1)) := by
    intro a ha
    change (selfPerceptionAgentPMF P ρ η hρ hη hcard cfg a).toProbDist sStar = _
    rw [selfPerceptionAgentPMF_def, toProbDist_noisyRevisionPMF hρ hη, ite_eq_right ha.symm,
      PMF.toProbDist_apply, map_imitateChoice_dominant_apply_of_ne hcard hdom ha,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hsc : (Finset.univ.filter fun a : ι ↦ cfg a = sStar).card = strategyCount cfg sStar :=
    (strategyCount_def cfg sStar).symm
  have hcard_compl :
      ((Finset.univ.filter fun a : ι ↦ cfg a ≠ sStar).card : ℝ) =
        (Fintype.card ι : ℝ) - (strategyCount cfg sStar : ℝ) := by
    have hpart : (Finset.univ.filter fun a : ι ↦ cfg a = sStar).card +
        (Finset.univ.filter fun a : ι ↦ cfg a ≠ sStar).card = Fintype.card ι := by
      simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, ne_eq] using
        Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
          (fun a : ι ↦ cfg a = sStar) (fun _ ↦ (1 : ℕ))
    rw [hsc] at hpart
    have hpart_real : (strategyCount cfg sStar : ℝ) +
        ((Finset.univ.filter fun a : ι ↦ cfg a ≠ sStar).card : ℝ) = (Fintype.card ι : ℝ) := by
      exact_mod_cast hpart
    linarith
  have hsum : ∑ a : ι, f a =
      (strategyCount cfg sStar : ℝ) * ((1 - ρ * η) + ρ * η / (Fintype.card S : ℝ)) +
        ((Fintype.card ι : ℝ) - (strategyCount cfg sStar : ℝ)) *
          (ρ * η / (Fintype.card S : ℝ) +
            ρ * (1 - η) * ((strategyCount cfg sStar : ℝ) / ((Fintype.card ι : ℝ) - 1))) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : ι ↦ cfg a = sStar) f,
      Finset.sum_congr rfl fun a ha ↦ hf_eq a (Finset.mem_filter.mp ha).2,
      Finset.sum_congr rfl fun a ha ↦ hf_ne a (Finset.mem_filter.mp ha).2,
      Finset.sum_const, Finset.sum_const, hsc, nsmul_eq_mul, nsmul_eq_mul]
    simpa only [ne_eq] using congrArg
      (fun x ↦ (strategyCount cfg sStar : ℝ) * ((1 - ρ * η) + ρ * η / (Fintype.card S : ℝ)) +
        x * (ρ * η / (Fintype.card S : ℝ) +
          ρ * (1 - η) * ((strategyCount cfg sStar : ℝ) / ((Fintype.card ι : ℝ) - 1))))
      hcard_compl
  have hN_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [imitationStepPMF_weighted_one_eq_prodPMF, expectedPopulationShare_prodPMF]
  change (∑ a : ι, f a) / (Fintype.card ι : ℝ) = _
  rw [hsum, populationShare_def]
  field_simp [hN_ne]
  ring

/-- Closed-form noiseless ($\eta = 0$) expected population share of a strictly dominant topic $s^*$
at $\alpha = 1$:
$\mathbb{E}[x'(s^*)] = x(s^*) +
\rho \, x(s^*) \, \frac{|\iota| - N_{\mathrm{cfg}}(s^*)}{|\iota| - 1}$. -/
theorem expectedPopulationShare_weighted_one_zero_noise_of_dominant {P : S → ℝ} {sStar : S}
    (hdom : ∀ s : S, s ≠ sStar → P s < P sStar) (ρ : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : (0 : ℝ) ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) (cfg : ι → S) :
    expectedPopulationShare
        (imitationStepPMF (weightedTopicMatrix 1 P) ρ 0 hρ hη hcard cfg) sStar =
      populationShare cfg sStar +
        ρ * populationShare cfg sStar *
          (((Fintype.card ι : ℝ) - (strategyCount cfg sStar : ℝ)) /
            ((Fintype.card ι : ℝ) - 1)) := by
  rw [expectedPopulationShare_weighted_one_of_dominant hdom ρ 0 hρ hη hcard cfg]
  ring

/-- Logistic finite-population form of the noiseless expected share update at $\alpha = 1$:
$\mathbb{E}[x'(s^*)] = x(s^*) + \rho \, x(s^*)(1 - x(s^*)) \frac{|\iota|}{|\iota| - 1}$. -/
theorem expectedPopulationShare_weighted_one_zero_noise_logistic {P : S → ℝ} {sStar : S}
    (hdom : ∀ s : S, s ≠ sStar → P s < P sStar) (ρ : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : (0 : ℝ) ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) (cfg : ι → S) :
    expectedPopulationShare
        (imitationStepPMF (weightedTopicMatrix 1 P) ρ 0 hρ hη hcard cfg) sStar =
      populationShare cfg sStar +
        ρ * populationShare cfg sStar * (1 - populationShare cfg sStar) *
          ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) := by
  have hN_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [expectedPopulationShare_weighted_one_zero_noise_of_dominant hdom ρ hρ hη hcard cfg,
    populationShare_def]
  field_simp [hN_ne]

/-- Strict self-reinforcing drift at $\alpha = 1$, $\eta = 0$: whenever $\rho > 0$ and a strictly
dominant topic $s^*$ is neither extinct ($0 < x(s^*)$) nor already monomorphic ($x(s^*) < 1$), its
expected population share strictly increases in one step. -/
theorem populationShare_lt_expectedPopulationShare_weighted_one_zero_noise {P : S → ℝ} {sStar : S}
    (hdom : ∀ s : S, s ≠ sStar → P s < P sStar) {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hη : (0 : ℝ) ∈ Set.Icc 0 1) (hρ_pos : 0 < ρ) (hcard : 2 ≤ Fintype.card ι) {cfg : ι → S}
    (hx_pos : 0 < populationShare cfg sStar) (hx_lt : populationShare cfg sStar < 1) :
    populationShare cfg sStar <
      expectedPopulationShare
        (imitationStepPMF (weightedTopicMatrix 1 P) ρ 0 hρ hη hcard cfg) sStar := by
  have hN2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have h1x_pos : 0 < 1 - populationShare cfg sStar := sub_pos.mpr hx_lt
  have hdrift_pos :
      0 < ρ * populationShare cfg sStar * (1 - populationShare cfg sStar) *
        ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) :=
    mul_pos (mul_pos (mul_pos hρ_pos hx_pos) h1x_pos) (div_pos hN_pos hden_pos)
  rw [expectedPopulationShare_weighted_one_zero_noise_logistic hdom ρ hρ hη hcard cfg]
  linarith

end SelfPerceptionDynamics

end BoundaryRegimesAndDrift

/-! ### 5. Exact crossover thresholds and piecewise-constant chamber sensitivity in $\alpha$ -/

section CrossoverThresholdsAndChambers

/-- Exact self-perception weight threshold
$\alpha^* = \frac{P_{j_1} - P_{j_2}}{(P_{i_2} - P_{i_1}) + (P_{j_1} - P_{j_2})}$ at which the
encounter payoff $A_{i_1 j_1}(\alpha)$ equals $A_{i_2 j_2}(\alpha)$. -/
noncomputable def crossoverAlpha {S : Type*} (P : S → ℝ) (i₁ j₁ i₂ j₂ : S) : ℝ :=
  (P j₁ - P j₂) / ((P i₂ - P i₁) + (P j₁ - P j₂))

/-- Definitional unfolding of `crossoverAlpha`. -/
theorem crossoverAlpha_def {S : Type*} (P : S → ℝ) (i₁ j₁ i₂ j₂ : S) :
    crossoverAlpha P i₁ j₁ i₂ j₂ = (P j₁ - P j₂) / ((P i₂ - P i₁) + (P j₁ - P j₂)) :=
  rfl

/-- Whenever $P_{i_1} < P_{i_2}$ and $P_{j_2} < P_{j_1}$, the crossover threshold
`crossoverAlpha P i₁ j₁ i₂ j₂` lies strictly inside the open unit interval $(0, 1)$. -/
theorem crossoverAlpha_mem_Ioo {S : Type*} {P : S → ℝ} {i₁ j₁ i₂ j₂ : S} (hi : P i₁ < P i₂)
    (hj : P j₂ < P j₁) :
    crossoverAlpha P i₁ j₁ i₂ j₂ ∈ Set.Ioo 0 1 := by
  have hdi : 0 < P i₂ - P i₁ := sub_pos.mpr hi
  have hdj : 0 < P j₁ - P j₂ := sub_pos.mpr hj
  have hden : 0 < (P i₂ - P i₁) + (P j₁ - P j₂) := add_pos hdi hdj
  rw [crossoverAlpha_def]
  exact ⟨div_pos hdj hden, (div_lt_one hden).mpr (lt_add_of_pos_left _ hdi)⟩

/-- Exact linear factorization of the encounter payoff difference around `crossoverAlpha`. -/
theorem weightedTopicMatrix_sub_eq_mul_sub_crossoverAlpha {S : Type*} {P : S → ℝ}
    {i₁ j₁ i₂ j₂ : S} (hi : P i₁ < P i₂) (hj : P j₂ < P j₁) (α : ℝ) :
    weightedTopicMatrix α P i₂ j₂ - weightedTopicMatrix α P i₁ j₁ =
      (α - crossoverAlpha P i₁ j₁ i₂ j₂) * ((P i₂ - P i₁) + (P j₁ - P j₂)) := by
  have hden : (P i₂ - P i₁) + (P j₁ - P j₂) ≠ 0 :=
    (add_pos (sub_pos.mpr hi) (sub_pos.mpr hj)).ne'
  rw [weightedTopicMatrix_apply, weightedTopicMatrix_apply, crossoverAlpha_def]
  field_simp [hden]
  ring

/-- Opponent-influence reversal below `crossoverAlpha`: when $P_{i_1} < P_{i_2}$ and
$P_{j_2} < P_{j_1}$, the lower-intrinsic-influence topic $i_1$ (paired with $j_1$) strictly
outperforms $i_2$ (paired with $j_2$) if and only if $\alpha < \alpha^*$. -/
theorem weightedTopicMatrix_lt_iff_lt_crossoverAlpha {S : Type*} {P : S → ℝ} {i₁ j₁ i₂ j₂ : S}
    (hi : P i₁ < P i₂) (hj : P j₂ < P j₁) (α : ℝ) :
    weightedTopicMatrix α P i₂ j₂ < weightedTopicMatrix α P i₁ j₁ ↔
      α < crossoverAlpha P i₁ j₁ i₂ j₂ := by
  have hden : 0 < (P i₂ - P i₁) + (P j₁ - P j₂) := add_pos (sub_pos.mpr hi) (sub_pos.mpr hj)
  have hsub : weightedTopicMatrix α P i₁ j₁ - weightedTopicMatrix α P i₂ j₂ =
      (crossoverAlpha P i₁ j₁ i₂ j₂ - α) * ((P i₂ - P i₁) + (P j₁ - P j₂)) := by
    linarith [weightedTopicMatrix_sub_eq_mul_sub_crossoverAlpha hi hj α]
  rw [← sub_pos, hsub, mul_pos_iff_of_pos_right hden, sub_pos]

/-- Encounter payoff tie characterization: when $P_{i_1} < P_{i_2}$ and $P_{j_2} < P_{j_1}$,
$A_{i_2 j_2}(\alpha) = A_{i_1 j_1}(\alpha)$ holds if and only if $\alpha = \alpha^*$. -/
theorem weightedTopicMatrix_eq_iff_eq_crossoverAlpha {S : Type*} {P : S → ℝ} {i₁ j₁ i₂ j₂ : S}
    (hi : P i₁ < P i₂) (hj : P j₂ < P j₁) (α : ℝ) :
    weightedTopicMatrix α P i₂ j₂ = weightedTopicMatrix α P i₁ j₁ ↔
      α = crossoverAlpha P i₁ j₁ i₂ j₂ := by
  have hden : (P i₂ - P i₁) + (P j₁ - P j₂) ≠ 0 :=
    (add_pos (sub_pos.mpr hi) (sub_pos.mpr hj)).ne'
  rw [← sub_eq_zero, weightedTopicMatrix_sub_eq_mul_sub_crossoverAlpha hi hj α, mul_eq_zero,
    or_iff_left hden, sub_eq_zero]

/-- Self-influence dominance above `crossoverAlpha`: when $P_{i_1} < P_{i_2}$ and
$P_{j_2} < P_{j_1}$, the higher-intrinsic-influence topic $i_2$ (paired with $j_2$) strictly
outperforms $i_1$ (paired with $j_1$) if and only if $\alpha^* < \alpha$. -/
theorem weightedTopicMatrix_gt_iff_crossoverAlpha_lt {S : Type*} {P : S → ℝ} {i₁ j₁ i₂ j₂ : S}
    (hi : P i₁ < P i₂) (hj : P j₂ < P j₁) (α : ℝ) :
    weightedTopicMatrix α P i₁ j₁ < weightedTopicMatrix α P i₂ j₂ ↔
      crossoverAlpha P i₁ j₁ i₂ j₂ < α := by
  have hden : 0 < (P i₂ - P i₁) + (P j₁ - P j₂) := add_pos (sub_pos.mpr hi) (sub_pos.mpr hj)
  rw [← sub_pos, weightedTopicMatrix_sub_eq_mul_sub_crossoverAlpha hi hj α,
    mul_pos_iff_of_pos_right hden, sub_pos]

/-- Below `crossoverAlpha`, an $i_2$-agent matched with $j_2$ switches to the lower-payoff topic
$i_1$ when comparing against an $i_1$-agent matched with $j_1$. -/
theorem imitateChoice_weightedTopicMatrix_of_lt_crossoverAlpha {S : Type*} {P : S → ℝ}
    {i₁ j₁ i₂ j₂ : S} (hi : P i₁ < P i₂) (hj : P j₂ < P j₁) {α : ℝ}
    (hα : α < crossoverAlpha P i₁ j₁ i₂ j₂) :
    imitateChoice i₂ i₁ (weightedTopicMatrix α P i₂ j₂) (weightedTopicMatrix α P i₁ j₁) = i₁ :=
  imitateChoice_of_lt _ _ ((weightedTopicMatrix_lt_iff_lt_crossoverAlpha hi hj α).mpr hα)

/-- Above `crossoverAlpha`, an $i_2$-agent matched with $j_2$ retains $i_2$ against an $i_1$-agent
matched with $j_1$, whereas the $i_1$-agent switches to $i_2$. -/
theorem imitateChoice_weightedTopicMatrix_of_crossoverAlpha_lt {S : Type*} {P : S → ℝ}
    {i₁ j₁ i₂ j₂ : S} (hi : P i₁ < P i₂) (hj : P j₂ < P j₁) {α : ℝ}
    (hα : crossoverAlpha P i₁ j₁ i₂ j₂ < α) :
    imitateChoice i₂ i₁ (weightedTopicMatrix α P i₂ j₂) (weightedTopicMatrix α P i₁ j₁) = i₂ ∧
      imitateChoice i₁ i₂ (weightedTopicMatrix α P i₁ j₁) (weightedTopicMatrix α P i₂ j₂) = i₂ := by
  have hgt := (weightedTopicMatrix_gt_iff_crossoverAlpha_lt hi hj α).mpr hα
  exact ⟨imitateChoice_of_le _ _ hgt.le, imitateChoice_of_lt _ _ hgt⟩

/-- For any two distinct-payoff topics $P_i < P_j$, the symmetric head-to-head encounter
$(i, j)$ versus $(j, i)$ has universal crossover threshold $\alpha^* = 1/2$, independent of the
values $P_i$ and $P_j$. -/
theorem crossoverAlpha_swap_eq_half {S : Type*} {P : S → ℝ} {i j : S} (h : P i < P j) :
    crossoverAlpha P i j j i = 1 / 2 := by
  have hpos : P j - P i ≠ 0 := (sub_pos.mpr h).ne'
  rw [crossoverAlpha_def]
  field_simp [hpos]
  ring

/-- Complete encounter-order characterization on $(0, 1)$: if $[\alpha_1, \alpha_2] \subseteq
(0, 1)$ contains no crossover threshold `crossoverAlpha P i₁ j₁ i₂ j₂` with $P_{i_1} < P_{i_2}$
and $P_{j_2} < P_{j_1}$, then $\alpha_1$ and $\alpha_2$ induce the exact same strict encounter
order across all quadruples $(i_1, j_1, i_2, j_2) \in S^4$. -/
theorem weightedTopicMatrix_lt_iff_of_disjoint_crossoverAlpha_Icc {S : Type*} {α₁ α₂ : ℝ}
    {P : S → ℝ} (hα₁ : 0 < α₁) (h12 : α₁ ≤ α₂) (hα₂ : α₂ < 1)
    (havoid : ∀ i₁ j₁ i₂ j₂ : S, P i₁ < P i₂ → P j₂ < P j₁ →
      crossoverAlpha P i₁ j₁ i₂ j₂ ∉ Set.Icc α₁ α₂)
    (i₁ j₁ i₂ j₂ : S) :
    weightedTopicMatrix α₁ P i₁ j₁ < weightedTopicMatrix α₁ P i₂ j₂ ↔
      weightedTopicMatrix α₂ P i₁ j₁ < weightedTopicMatrix α₂ P i₂ j₂ := by
  have h1_lt1 : α₁ < 1 := lt_of_le_of_lt h12 hα₂
  have h2_pos : 0 < α₂ := lt_of_lt_of_le hα₁ h12
  rcases lt_trichotomy (P i₁) (P i₂) with hi_lt | hi_eq | hi_gt
  · rcases lt_trichotomy (P j₁) (P j₂) with hj_lt | hj_eq | hj_gt
    · have hpos : ∀ α : ℝ, 0 < α → α < 1 →
          weightedTopicMatrix α P i₁ j₁ < weightedTopicMatrix α P i₂ j₂ := by
        intro α h0 h1
        rw [weightedTopicMatrix_apply, weightedTopicMatrix_apply]
        have hterm1 : α * P i₁ < α * P i₂ := mul_lt_mul_of_pos_left hi_lt h0
        have hterm2 : (1 - α) * P j₁ < (1 - α) * P j₂ :=
          mul_lt_mul_of_pos_left hj_lt (sub_pos.mpr h1)
        linarith
      exact iff_of_true (hpos α₁ hα₁ h1_lt1) (hpos α₂ h2_pos hα₂)
    · simp only [weightedTopicMatrix_apply, hj_eq, add_lt_add_iff_right,
        mul_lt_mul_iff_right₀ hα₁, mul_lt_mul_iff_right₀ h2_pos]
    · rw [weightedTopicMatrix_gt_iff_crossoverAlpha_lt hi_lt hj_gt,
        weightedTopicMatrix_gt_iff_crossoverAlpha_lt hi_lt hj_gt]
      have hnot := havoid i₁ j₁ i₂ j₂ hi_lt hj_gt
      exact ⟨fun h ↦ lt_of_lt_of_le h h12,
        fun h ↦ lt_of_not_ge fun hge ↦ hnot ⟨hge, h.le⟩⟩
  · simp only [weightedTopicMatrix_apply, hi_eq, add_lt_add_iff_left,
      mul_lt_mul_iff_right₀ (sub_pos.mpr h1_lt1), mul_lt_mul_iff_right₀ (sub_pos.mpr hα₂)]
  · rcases lt_trichotomy (P j₁) (P j₂) with hj_lt | hj_eq | hj_gt
    · rw [weightedTopicMatrix_lt_iff_lt_crossoverAlpha hi_gt hj_lt,
        weightedTopicMatrix_lt_iff_lt_crossoverAlpha hi_gt hj_lt]
      have hnot := havoid i₂ j₂ i₁ j₁ hi_gt hj_lt
      exact ⟨fun h ↦ lt_of_not_ge fun hge ↦ hnot ⟨h.le, hge⟩,
        fun h ↦ lt_of_le_of_lt h12 h⟩
    · simp only [weightedTopicMatrix_apply, hj_eq, add_lt_add_iff_right,
        mul_lt_mul_iff_right₀ hα₁, mul_lt_mul_iff_right₀ h2_pos]
    · have hnot_lt : ∀ α : ℝ, 0 < α → α < 1 →
          ¬ weightedTopicMatrix α P i₁ j₁ < weightedTopicMatrix α P i₂ j₂ := by
        intro α h0 h1
        rw [weightedTopicMatrix_apply, weightedTopicMatrix_apply, not_lt]
        have hterm1 : α * P i₂ ≤ α * P i₁ := mul_le_mul_of_nonneg_left hi_gt.le h0.le
        have hterm2 : (1 - α) * P j₂ ≤ (1 - α) * P j₁ :=
          mul_le_mul_of_nonneg_left hj_gt.le (sub_pos.mpr h1).le
        linarith
      exact iff_of_false (hnot_lt α₁ hα₁ h1_lt1) (hnot_lt α₂ h2_pos hα₂)

/-- Single-agent partner-imitation revision invariance under strict ordinal equivalence of
encounter payoffs. -/
theorem agentPartnerImitationPMF_eq_of_lt_iff {ι S : Type*} [Fintype S] [Nonempty S]
    {A B : Matrix S S ℝ} (hord : ∀ i₁ j₁ i₂ j₂ : S, A i₁ j₁ < A i₂ j₂ ↔ B i₁ j₁ < B i₂ j₂)
    (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (cfg : ι → S)
    (opp : ι → ι) (a : ι) :
    agentPartnerImitationPMF A ρ η hρ hη cfg opp a =
      agentPartnerImitationPMF B ρ η hρ hη cfg opp a := by
  ext s
  simp only [agentPartnerImitationPMF_apply, realizedPayoff_apply, imitateChoice_def, hord]

section ChamberConstancy

variable {ι S : Type*} [Fintype ι] [Fintype S] [Nonempty S]

/-- Single-agent resampled-opponent revision invariance under strict ordinal equivalence of
encounter payoffs. -/
theorem agentImitationPMF_eq_of_lt_iff {A B : Matrix S S ℝ}
    (hord : ∀ i₁ j₁ i₂ j₂ : S, A i₁ j₁ < A i₂ j₂ ↔ B i₁ j₁ < B i₂ j₂) (ρ η : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) (cfg : ι → S)
    (opp : ι → ι) (a : ι) :
    agentImitationPMF A ρ η hρ hη hcard cfg opp a =
      agentImitationPMF B ρ η hρ hη hcard cfg opp a := by
  ext s
  simp only [agentImitationPMF_apply, realizedPayoff_apply, imitateChoice_def, hord]

/-- Chamber constancy for `imitationStepPMF`: whenever $\alpha_1$ and $\alpha_2$ induce the same
strict pairwise ordering on encounter payoffs of `weightedTopicMatrix`, their synchronous Markov
kernels coincide identically across all population states. -/
theorem imitationStepPMF_weightedTopicMatrix_eq_of_lt_iff {α₁ α₂ : ℝ} {P : S → ℝ}
    (hord : ∀ i₁ j₁ i₂ j₂ : S,
      weightedTopicMatrix α₁ P i₁ j₁ < weightedTopicMatrix α₁ P i₂ j₂ ↔
        weightedTopicMatrix α₂ P i₁ j₁ < weightedTopicMatrix α₂ P i₂ j₂)
    (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) :
    imitationStepPMF (weightedTopicMatrix α₁ P) ρ η hρ hη hcard =
      imitationStepPMF (weightedTopicMatrix α₂ P) ρ η hρ hη hcard := by
  funext cfg
  simp_rw [imitationStepPMF_def, agentImitationPMF_eq_of_lt_iff hord]

/-- Chamber constancy for `partnerImitationStepPMF`: whenever $\alpha_1$ and $\alpha_2$ induce the
same strict pairwise ordering on encounter payoffs of `weightedTopicMatrix`, their partner-imitation
Markov kernels coincide identically across all population states. -/
theorem partnerImitationStepPMF_weightedTopicMatrix_eq_of_lt_iff {α₁ α₂ : ℝ} {P : S → ℝ}
    (hord : ∀ i₁ j₁ i₂ j₂ : S,
      weightedTopicMatrix α₁ P i₁ j₁ < weightedTopicMatrix α₁ P i₂ j₂ ↔
        weightedTopicMatrix α₂ P i₁ j₁ < weightedTopicMatrix α₂ P i₂ j₂)
    (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) :
    partnerImitationStepPMF (weightedTopicMatrix α₁ P) ρ η hρ hη hcard =
      partnerImitationStepPMF (weightedTopicMatrix α₂ P) ρ η hρ hη hcard := by
  funext cfg
  simp_rw [partnerImitationStepPMF_def, agentPartnerImitationPMF_eq_of_lt_iff hord]

/-- Multi-step trajectory constancy on chambers where $\alpha_1$ and $\alpha_2$ induce the same
strict encounter payoff ordering. -/
theorem imitationTrajectoryPMF_weightedTopicMatrix_eq_of_lt_iff {α₁ α₂ : ℝ} {P : S → ℝ}
    (hord : ∀ i₁ j₁ i₂ j₂ : S,
      weightedTopicMatrix α₁ P i₁ j₁ < weightedTopicMatrix α₁ P i₂ j₂ ↔
        weightedTopicMatrix α₂ P i₁ j₁ < weightedTopicMatrix α₂ P i₂ j₂)
    (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι)
    (cfg₀ : ι → S) (t : ℕ) :
    imitationTrajectoryPMF (weightedTopicMatrix α₁ P) ρ η hρ hη hcard cfg₀ t =
      imitationTrajectoryPMF (weightedTopicMatrix α₂ P) ρ η hρ hη hcard cfg₀ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [imitationTrajectoryPMF_succ, imitationTrajectoryPMF_succ, ih,
      imitationStepPMF_weightedTopicMatrix_eq_of_lt_iff hord]

/-- Open-chamber constancy theorem on $(0, 1)$: if $[\alpha_1, \alpha_2] \subseteq (0, 1)$ avoids
all crossover thresholds `crossoverAlpha P i₁ j₁ i₂ j₂` ($P_{i_1} < P_{i_2}$, $P_{j_2} < P_{j_1}$),
then both `imitationStepPMF` and `partnerImitationStepPMF` are identical at $\alpha_1$ and
$\alpha_2$. -/
theorem imitationStepPMF_eq_of_disjoint_crossoverAlpha_Icc {α₁ α₂ : ℝ} {P : S → ℝ}
    (hα₁ : 0 < α₁) (h12 : α₁ ≤ α₂) (hα₂ : α₂ < 1)
    (havoid : ∀ i₁ j₁ i₂ j₂ : S, P i₁ < P i₂ → P j₂ < P j₁ →
      crossoverAlpha P i₁ j₁ i₂ j₂ ∉ Set.Icc α₁ α₂)
    (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) :
    imitationStepPMF (weightedTopicMatrix α₁ P) ρ η hρ hη hcard =
        imitationStepPMF (weightedTopicMatrix α₂ P) ρ η hρ hη hcard ∧
      partnerImitationStepPMF (weightedTopicMatrix α₁ P) ρ η hρ hη hcard =
        partnerImitationStepPMF (weightedTopicMatrix α₂ P) ρ η hρ hη hcard := by
  have hord := weightedTopicMatrix_lt_iff_of_disjoint_crossoverAlpha_Icc hα₁ h12 hα₂ havoid
  exact ⟨imitationStepPMF_weightedTopicMatrix_eq_of_lt_iff hord ρ η hρ hη hcard,
    partnerImitationStepPMF_weightedTopicMatrix_eq_of_lt_iff hord ρ η hρ hη hcard⟩

end ChamberConstancy

/-- Sharp three-regime phase transition across $\alpha^* = 1/2$ on `Fin 2`: for any base payoffs
with $P_0 < P_1$ at noiseless full revision ($\rho = 1, \eta = 0$) from the heterogeneous profile
`id : Fin 2 → Fin 2`, `imitationStepPMF` transitions from `PMF.pure (fun _ ↦ 0)` for $\alpha < 1/2$,
to `PMF.pure id` at $\alpha = 1/2$, to `PMF.pure (fun _ ↦ 1)` for $1/2 < \alpha$. -/
theorem imitationStepPMF_weighted_fin2_phase_transition {P : Fin 2 → ℝ} (hP : P 0 < P 1)
    (hρ : (1 : ℝ) ∈ Set.Icc 0 1) (hη : (0 : ℝ) ∈ Set.Icc 0 1)
    (hcard : 2 ≤ Fintype.card (Fin 2)) :
    (∀ α : ℝ, α < 1 / 2 →
      imitationStepPMF (weightedTopicMatrix α P) 1 0 hρ hη hcard id = PMF.pure (fun _ ↦ 0)) ∧
    imitationStepPMF (weightedTopicMatrix (1 / 2) P) 1 0 hρ hη hcard id = PMF.pure id ∧
    (∀ α : ℝ, 1 / 2 < α →
      imitationStepPMF (weightedTopicMatrix α P) 1 0 hρ hη hcard id = PMF.pure (fun _ ↦ 1)) := by
  have hcard2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have hcross : crossoverAlpha P 0 1 1 0 = 1 / 2 := crossoverAlpha_swap_eq_half hP
  have hopp : ∀ opp : Fin 2 → Fin 2, interactionProfilePMF hcard opp ≠ 0 →
      opp 0 = 1 ∧ opp 1 = 0 := by
    intro opp hopp
    have hne := (interactionProfilePMF_apply_pos_iff hcard).mp (pos_iff_ne_zero.mpr hopp)
    have h0 := hne 0
    have h1 := hne 1
    exact ⟨by omega, by omega⟩
  have hstep_eq : ∀ (α : ℝ) (target : Fin 2 → Fin 2),
      (∀ opp : Fin 2 → Fin 2, opp 0 = 1 → opp 1 = 0 →
        ∀ a : Fin 2,
          imitateChoice (id a) (id (opp a))
            (weightedTopicMatrix α P (id a) (id (opp a)))
            (weightedTopicMatrix α P (id (opp a)) (id (opp (opp a)))) = target a) →
      imitationStepPMF (weightedTopicMatrix α P) 1 0 hρ hη hcard id = PMF.pure target := by
    intro α target hchoice
    rw [imitationStepPMF_eq_partnerImitationStepPMF_of_card_eq_two _ _ _ hρ hη hcard hcard2]
    ext cfg'
    rw [partnerImitationStepPMF_apply]
    have hcongr : ∀ opp : Fin 2 → Fin 2,
        interactionProfilePMF hcard opp *
          (∏ a : Fin 2,
            agentPartnerImitationPMF (weightedTopicMatrix α P) 1 0 hρ hη id opp a (cfg' a)) =
        interactionProfilePMF hcard opp * PMF.pure target cfg' := by
      intro opp
      by_cases hz : interactionProfilePMF hcard opp = 0
      · simp only [hz, zero_mul]
      · obtain ⟨ho0, ho1⟩ := hopp opp hz
        congr 1
        have hprod_pure : (∏ a : Fin 2, PMF.pure (target a) (cfg' a)) = PMF.pure target cfg' := by
          rw [← ProbabilityTheory.prodPMF_apply, PMF.pure_apply]
          by_cases hct : cfg' = target
          · subst hct
            rw [ite_eq_left rfl, ProbabilityTheory.prodPMF_apply]
            exact Finset.prod_eq_one fun a _ ↦ PMF.pure_apply_self (cfg' a)
          · rw [ite_eq_right hct, ProbabilityTheory.prodPMF_apply]
            obtain ⟨a, ha⟩ : ∃ a, cfg' a ≠ target a := not_forall.mp (hct ∘ funext)
            exact Finset.prod_eq_zero (Finset.mem_univ a)
              (PMF.pure_apply_of_ne (target a) (cfg' a) ha)
        rw [← hprod_pure]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        simp only [agentPartnerImitationPMF_apply, sub_self, mul_zero, sub_zero, mul_one,
          ENNReal.ofReal_zero, ENNReal.ofReal_one, zero_mul, one_mul, zero_add,
          realizedPayoff_apply, hchoice opp ho0 ho1 a]
    simp_rw [hcongr]
    rw [ENNReal.tsum_mul_right, (interactionProfilePMF hcard).tsum_coe, one_mul]
  refine ⟨fun α hlt ↦ hstep_eq α (fun _ ↦ 0) fun opp ho0 ho1 a ↦ ?_,
    hstep_eq (1 / 2) id fun opp ho0 ho1 a ↦ ?_,
    fun α hgt ↦ hstep_eq α (fun _ ↦ 1) fun opp ho0 ho1 a ↦ ?_⟩
  · have hcmp : weightedTopicMatrix α P 1 0 < weightedTopicMatrix α P 0 1 :=
      (weightedTopicMatrix_lt_iff_lt_crossoverAlpha hP hP α).mpr (hcross ▸ hlt)
    match a with
    | 0 =>
      simp only [id_eq, ho0, ho1]
      exact imitateChoice_of_le _ _ hcmp.le
    | 1 =>
      simp only [id_eq, ho1, ho0]
      exact imitateChoice_of_lt _ _ hcmp
  · have heq : weightedTopicMatrix (1 / 2) P 1 0 = weightedTopicMatrix (1 / 2) P 0 1 :=
      (weightedTopicMatrix_eq_iff_eq_crossoverAlpha hP hP (1 / 2)).mpr hcross.symm
    match a with
    | 0 =>
      simp only [id_eq, ho0, ho1]
      exact imitateChoice_of_le _ _ heq.le
    | 1 =>
      simp only [id_eq, ho1, ho0]
      exact imitateChoice_of_le _ _ heq.ge
  · have hcmp : weightedTopicMatrix α P 0 1 < weightedTopicMatrix α P 1 0 :=
      (weightedTopicMatrix_gt_iff_crossoverAlpha_lt hP hP α).mpr (hcross ▸ hgt)
    match a with
    | 0 =>
      simp only [id_eq, ho0, ho1]
      exact imitateChoice_of_lt _ _ hcmp
    | 1 =>
      simp only [id_eq, ho1, ho0]
      exact imitateChoice_of_le _ _ hcmp.le

end CrossoverThresholdsAndChambers

end Papers.arxiv_2608_20996

end
