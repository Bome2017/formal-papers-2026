module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mar Gonzàlez I Català, Haitz Sáez de Ocáriz
   Borde, Davide Murari, Carola Bibiane-Schönlieb, Pietro Liò, George Montañez,
   "Answer-Distribution Trajectories: A Stochastic-Dynamics View of LLM Reasoning",
   arXiv:2609.09030 (v2), https://arxiv.org/abs/2609.09030. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Papers.arxiv_2609_09030.Trajectories

/-!
# Trajectory-Level Dynamical Reasoning Profiles, Mechanisms, and Variance Decomposition

This module formalizes Section 4 (`\label{sec:diagnostics}`) and Appendix B
(`\label{app:visualization_reproduction}`) of *Answer-Distribution Trajectories: A
Stochastic-Dynamics View of LLM Reasoning* (`arXiv:2609.09030v2`):

- **Dynamical reasoning profiles (`\label{sec:target_agnostic}`)**:
  1. *Exploration*: effective support $S_k^{\mathrm{eff}} = \exp(H(p_k))$ and mean effective
     support $S_{\mathrm{eff}}$ across checkpoints, with sharp bounds
     $1 \le S_k^{\mathrm{eff}} \le |\mathcal{A}|$.
  2. *Revision*: dominance switch count $N_{\mathrm{switch}}$ and dominance recurrence count
     $N_{\mathrm{return}}$.
  3. *Motion*: consecutive total-variation step size $J_k = \mathrm{TV}(p_k, p_{k+1})$, total
     path length $V = \sum_{k=0}^{K-1} J_k$, participation ratio
     $\mathrm{PR} = (\sum_k J_k)^2 / (K \sum_k J_k^2)$ with $1/K \le \mathrm{PR} \le 1$ for
     $V > 0$, and movement directness $R_{\mathrm{direct}} = \mathrm{TV}(p_0, p_K) / V$ with
     $R_{\mathrm{direct}} \in [0, 1]$ for $V > 0$.
  4. *Commitment*: commitment step $k_{\mathrm{commit}}(\tau)$ and normalized commitment time
     $t_{\mathrm{commit}}(\tau) = k_{\mathrm{commit}}(\tau) / K$ for $\tau \in (0.5, 1]$,
     proving that the committed dominant answer is unique for all
     $j \ge k_{\mathrm{commit}}(\tau)$.
- **Mechanisms of success and failure (`\label{sec:success-failure-mechanisms}`)**:
  Mutual exclusivity and exhaustiveness of the four success mechanisms (stable success, rescue,
  detour success, fragile success) and four failure mechanisms (never discovered, escape, failed
  rescue, stochastic miss).
- **Balanced two-way ANOVA variance decomposition (`\label{app:visualization_reproduction}`)**:
  Exact orthogonal decomposition $\sigma^2_{\mathrm{total}} = \sigma^2_{\mathrm{model}} +
  \sigma^2_{\mathrm{task}} + \sigma^2_{\mathrm{interaction}} + \sigma^2_{\mathrm{within}}$.

## Main declarations

- `effectiveSupport`, `one_le_effectiveSupport`, `effectiveSupport_le_card`,
  `meanEffectiveSupportOn`, `meanEffectiveSupport`, `one_le_meanEffectiveSupport`,
  `meanEffectiveSupport_le_card`: exploration diagnostics and bounds.
- `switchCount`, `switchCount_le`, `returnCount`, `returnCount_le`: revision diagnostics.
- `stepTvDist`, `totalPathLength`, `totalPathLength_eq_zero_iff`,
  `tvDistVec_endpoint_le_totalPathLength`, `participationRatio`, `participationRatio_mem_Icc`,
  `movementDirectness`, `movementDirectness_mem_Icc`: motion diagnostics and range bounds.
- `IsCommittedFrom`, `commitStep`, `commitTime`, `commitStep_isSome_iff`,
  `dominantSet_eq_singleton_of_committed`, `DynamicalProfile`, `AnswerTrajectory.dynamicalProfile`:
  commitment diagnostics and bundled dynamical profile.
- `SuccessMechanism`, `classifySuccess`, `success_mechanisms_exhaustive`,
  `success_mechanisms_pairwise_disjoint`, `FailureMechanism`, `classifyFailure`,
  `failure_mechanisms_exhaustive`, `failure_mechanisms_pairwise_disjoint`: success and failure
  mechanism classifications.
- `modelVariance`, `taskVariance`, `interactionVariance`, `withinVariance`, `totalVariance`,
  `anova_variance_decomposition`: balanced two-way ANOVA variance decomposition.

## Source correspondence

- `main.tex` `\label{sec:target_agnostic}` (Exploration): `effectiveSupport`,
  `one_le_effectiveSupport`, `effectiveSupport_le_card`, `meanEffectiveSupportOn`,
  `meanEffectiveSupport`, `one_le_meanEffectiveSupport`, `meanEffectiveSupport_le_card`.
- `main.tex` `\label{sec:target_agnostic}` (Revision): `switchCount`, `switchCount_le`,
  `returnCount`, `returnCount_le`.
- `main.tex` `\label{sec:target_agnostic}` (Motion): `stepTvDist`, `totalPathLength`,
  `totalPathLength_eq_zero_iff`, `tvDistVec_endpoint_le_totalPathLength`, `participationRatio`,
  `participationRatio_mem_Icc`, `movementDirectness`, `movementDirectness_mem_Icc`.
- `main.tex` `\label{sec:target_agnostic}` (Commitment): `IsCommittedFrom`, `commitStep`,
  `commitTime`, `commitStep_isSome_iff`, `dominantSet_eq_singleton_of_committed`,
  `DynamicalProfile`, `AnswerTrajectory.dynamicalProfile`.
- `main.tex` `\label{sec:success-failure-mechanisms}`: `IsStableSuccess`, `IsRescue`,
  `IsDetourSuccess`, `IsFragileSuccess`, `SuccessMechanism`, `classifySuccess`,
  `success_mechanisms_exhaustive`, `success_mechanisms_pairwise_disjoint`, `IsNeverDiscovered`,
  `IsEscape`, `IsFailedRescue`, `IsStochasticMiss`, `FailureMechanism`, `classifyFailure`,
  `failure_mechanisms_exhaustive`, `failure_mechanisms_pairwise_disjoint`.
- `AppendixB_reproduction_figures_and_tables.tex` `\label{app:visualization_reproduction}`:
  `modelMarginalMean`, `taskMarginalMean`, `grandMean`, `modelVariance`, `taskVariance`,
  `interactionVariance`, `withinVariance`, `totalVariance`, `anova_variance_decomposition`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2609_09030

/-! ### 1. Exploration: effective support $S_k^{\mathrm{eff}}$ and mean effective support -/

section Exploration

variable {𝒜 : Type*} [Fintype 𝒜]

/-- Effective support $S^{\mathrm{eff}}(p) = \exp(H(p))$ (base-$e$ perplexity) of a predictive
answer distribution $p : \mathcal{A} \to \mathbb{R}$. -/
def effectiveSupport (p : 𝒜 → ℝ) : ℝ :=
  Real.exp (finiteShannonEntropy p)

/-- Unfolding formula for `effectiveSupport`. -/
lemma effectiveSupport_def (p : 𝒜 → ℝ) :
    effectiveSupport p = Real.exp (finiteShannonEntropy p) :=
  rfl

/-- For every probability distribution $p$, the effective support satisfies
$1 \le S^{\mathrm{eff}}(p)$. -/
theorem one_le_effectiveSupport {p : 𝒜 → ℝ} (hp : IsProbDist p) :
    1 ≤ effectiveSupport p :=
  Real.one_le_exp (finiteShannonEntropy_nonneg hp)

/-- For every probability distribution $p$ on a finite answer space $\mathcal{A}$, the effective
support is bounded above by the cardinality $|\mathcal{A}|$. -/
theorem effectiveSupport_le_card {p : 𝒜 → ℝ} (hp : IsProbDist p) :
    effectiveSupport p ≤ (Fintype.card 𝒜 : ℝ) := by
  have : Nonempty 𝒜 := hp.nonempty
  have hcard : (0 : ℝ) < (Fintype.card 𝒜 : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc
    effectiveSupport p = Real.exp (finiteShannonEntropy p) := rfl
    _ ≤ Real.exp (Real.log (Fintype.card 𝒜 : ℝ)) :=
      Real.exp_le_exp.mpr (finiteShannonEntropy_le_log_card hp)
    _ = (Fintype.card 𝒜 : ℝ) := Real.exp_log hcard

/-- A Dirac point mass has effective support equal to $1$. -/
@[simp, grind =]
lemma effectiveSupport_pi_single [DecidableEq 𝒜] (a : 𝒜) :
    effectiveSupport (Pi.single a (1 : ℝ)) = 1 := by
  simp [effectiveSupport_def]

/-- Mean effective support $S_{\mathrm{eff}} = \frac{1}{m} \sum_{j=1}^m S_{k_j}^{\mathrm{eff}}$
evaluated over a checkpoint list `checkpoints` (`\label{sec:target_agnostic}`,
`\label{subsec:checkpointed_prefix_evaluation}`). -/
def meanEffectiveSupportOn {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K)
    (checkpoints : List (Fin (K + 1))) : ℝ :=
  (checkpoints.map fun k ↦ effectiveSupport (𝒯.states k)).sum / (checkpoints.length : ℝ)

/-- Mean effective support across all prefix positions $k \in \{0, \dots, K\}$ of a trajectory. -/
def meanEffectiveSupport {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) : ℝ :=
  (∑ k : Fin (K + 1), effectiveSupport (𝒯.states k)) / ((K + 1 : ℕ) : ℝ)

/-- Across all trajectory steps, mean effective support is at least $1$. -/
theorem one_le_meanEffectiveSupport {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    1 ≤ meanEffectiveSupport 𝒯 := by
  have hpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K)
  rw [meanEffectiveSupport, one_le_div hpos]
  calc
    ((K + 1 : ℕ) : ℝ) = ∑ _k : Fin (K + 1), (1 : ℝ) := by simp
    _ ≤ ∑ k : Fin (K + 1), effectiveSupport (𝒯.states k) :=
      Finset.sum_le_sum fun k _ ↦ one_le_effectiveSupport (𝒯.isProbDist k)

/-- Across all trajectory steps, mean effective support is at most $|\mathcal{A}|$. -/
theorem meanEffectiveSupport_le_card {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    meanEffectiveSupport 𝒯 ≤ (Fintype.card 𝒜 : ℝ) := by
  have hpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K)
  rw [meanEffectiveSupport, div_le_iff₀ hpos]
  calc
    ∑ k : Fin (K + 1), effectiveSupport (𝒯.states k)
      ≤ ∑ _k : Fin (K + 1), (Fintype.card 𝒜 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ effectiveSupport_le_card (𝒯.isProbDist k)
    _ = (Fintype.card 𝒜 : ℝ) * ((K + 1 : ℕ) : ℝ) := by simp [mul_comm]

end Exploration

/-! ### 2. Revision: dominance switches $N_{\mathrm{switch}}$ and returns $N_{\mathrm{return}}$ -/

section Revision

variable {𝒜 : Type*} [Fintype 𝒜]

/-- Number of dominance switches
$N_{\mathrm{switch}} = \sum_{k=0}^{K-1} \mathbf{1}[D_{k+1} \neq D_k]$ along an
answer-distribution trajectory of horizon $K$. -/
def switchCount {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) : ℕ :=
  let p : Fin K → Prop := fun k ↦
    dominantSet (𝒯.states k.succ) ≠ dominantSet (𝒯.states k.castSucc)
  have := Classical.decPred p
  ((Finset.univ : Finset (Fin K)).filter p).card

/-- The number of dominance switches is bounded above by the horizon $K$. -/
theorem switchCount_le {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    switchCount 𝒯 ≤ K := by
  let p : Fin K → Prop := fun k ↦
    dominantSet (𝒯.states k.succ) ≠ dominantSet (𝒯.states k.castSucc)
  have := Classical.decPred p
  simpa [switchCount, p] using Finset.card_filter_le (Finset.univ : Finset (Fin K)) p

/-- Recurrence / return count
$N_{\mathrm{return}} = \sum_{a \in \mathcal{A}} \#\{k \in \{1, \dots, K\} : a \in D_k,\;
a \notin D_{k-1},\; \exists j < k,\, a \in D_j\}$. -/
def returnCount {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) : ℕ :=
  ∑ a : 𝒜,
    let p : Fin K → Prop := fun k ↦
      a ∈ dominantSet (𝒯.states k.succ) ∧
      a ∉ dominantSet (𝒯.states k.castSucc) ∧
      ∃ j : Fin (K + 1), j < k.succ ∧ a ∈ dominantSet (𝒯.states j)
    have := Classical.decPred p
    ((Finset.univ : Finset (Fin K)).filter p).card

/-- The recurrence count is bounded above by $|\mathcal{A}| \cdot K$. -/
theorem returnCount_le {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    returnCount 𝒯 ≤ Fintype.card 𝒜 * K := by
  calc
    returnCount 𝒯 ≤ ∑ _a : 𝒜, K :=
      Finset.sum_le_sum fun a _ ↦ by
        let p : Fin K → Prop := fun k ↦
          a ∈ dominantSet (𝒯.states k.succ) ∧
          a ∉ dominantSet (𝒯.states k.castSucc) ∧
          ∃ j : Fin (K + 1), j < k.succ ∧ a ∈ dominantSet (𝒯.states j)
        have := Classical.decPred p
        simpa [p] using Finset.card_filter_le (Finset.univ : Finset (Fin K)) p
    _ = Fintype.card 𝒜 * K := by simp

end Revision

/-! ### 3. Motion: step total variation, path length, participation ratio, and directness -/

section Motion

variable {𝒜 : Type*} [Fintype 𝒜]

/-- Consecutive distributional change $J_k = \mathrm{TV}(p_k, p_{k+1})$ at step
$k \in \{0, \dots, K-1\}$. -/
def stepTvDist {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (k : Fin K) : ℝ :=
  tvDistVec (𝒯.states k.castSucc) (𝒯.states k.succ)

/-- Each step total-variation jump is nonnegative. -/
lemma stepTvDist_nonneg {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (k : Fin K) :
    0 ≤ stepTvDist 𝒯 k :=
  tvDistVec_nonneg _ _

/-- Each step total-variation jump between probability distributions is at most $1$. -/
lemma stepTvDist_le_one {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (k : Fin K) :
    stepTvDist 𝒯 k ≤ 1 :=
  tvDistVec_le_one (𝒯.isProbDist k.castSucc) (𝒯.isProbDist k.succ)

/-- Total path length $V = \sum_{k=0}^{K-1} J_k$ measuring cumulative distributional movement. -/
def totalPathLength {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) : ℝ :=
  ∑ k : Fin K, stepTvDist 𝒯 k

/-- Total path length is always nonnegative. -/
lemma totalPathLength_nonneg {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    0 ≤ totalPathLength 𝒯 :=
  Finset.sum_nonneg fun k _ ↦ stepTvDist_nonneg 𝒯 k

/-- Total path length vanishes if and only if the trajectory is constant across all steps. -/
theorem totalPathLength_eq_zero_iff {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    totalPathLength 𝒯 = 0 ↔ ∀ k : Fin (K + 1), 𝒯.states k = 𝒯.states 0 := by
  rw [totalPathLength, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ stepTvDist_nonneg 𝒯 k]
  refine ⟨fun hzero k ↦ ?_, fun hconst k _ ↦ ?_⟩
  · obtain ⟨m, hm⟩ := k
    induction m with
    | zero => rfl
    | succ m ih =>
      have hk : (⟨m, by omega⟩ : Fin K).succ = ⟨m + 1, hm⟩ := rfl
      have hcast : (⟨m, by omega⟩ : Fin K).castSucc = ⟨m, by omega⟩ := rfl
      have hstep := tvDistVec_eq_zero_iff.mp (hzero ⟨m, by omega⟩ (Finset.mem_univ _))
      rw [← hk, ← hstep, hcast]
      exact ih (by omega)
  · simp [stepTvDist, hconst k.succ, hconst k.castSucc]

/-- Triangle inequality along the trajectory: endpoint total-variation displacement is at most
the cumulative path length $V$. -/
theorem tvDistVec_endpoint_le_totalPathLength {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    tvDistVec (𝒯.states 0) (𝒯.states (Fin.last K)) ≤ totalPathLength 𝒯 := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ K),
      tvDistVec (𝒯.states 0) (𝒯.states ⟨m, Nat.lt_succ_of_le hm⟩) ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.val < m), stepTvDist 𝒯 k := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have htri := tvDistVec_triangle (𝒯.states 0)
        (𝒯.states ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩)
        (𝒯.states ⟨m + 1, Nat.lt_succ_of_le hm⟩)
      have hsplit : Finset.univ.filter (fun k : Fin K ↦ k.val < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter (fun k : Fin K ↦ k.val < m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨m, hm⟩ : Fin K) ∉
          Finset.univ.filter (fun k : Fin K ↦ k.val < m) := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hstep : stepTvDist 𝒯 ⟨m, hm⟩ =
          tvDistVec (𝒯.states ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩)
            (𝒯.states ⟨m + 1, Nat.lt_succ_of_le hm⟩) := rfl
      linarith [ih (Nat.le_of_succ_le hm)]
  have hfull : Finset.univ.filter (fun k : Fin K ↦ k.val < K) = Finset.univ := by
    ext k
    simp
  have h := hprefix K le_rfl
  rw [hfull] at h
  exact h

/-- Participation ratio $\mathrm{PR} = \frac{(\sum_k J_k)^2}{K \sum_k J_k^2}$ measuring temporal
concentration of distributional movement. -/
def participationRatio {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) : ℝ :=
  (totalPathLength 𝒯) ^ 2 / ((K : ℝ) * ∑ k : Fin K, (stepTvDist 𝒯 k) ^ 2)

/-- For any non-constant trajectory ($V > 0$) with $K > 0$, $\mathrm{PR} \in [1/K, 1]$. -/
theorem participationRatio_mem_Icc {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K)
    (hK : 0 < K) (hV : 0 < totalPathLength 𝒯) :
    participationRatio 𝒯 ∈ Set.Icc ((K : ℝ)⁻¹) 1 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsumsq_le : ∑ k : Fin K, (stepTvDist 𝒯 k) ^ 2 ≤ (totalPathLength 𝒯) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ stepTvDist_nonneg 𝒯 k
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin K)) (fun _ : Fin K ↦ (1 : ℝ)) (stepTvDist 𝒯)
  have hsq_le : (totalPathLength 𝒯) ^ 2 ≤ (K : ℝ) * ∑ k : Fin K, (stepTvDist 𝒯 k) ^ 2 := by
    simpa [totalPathLength] using hcs
  have hden_pos : 0 < (K : ℝ) * ∑ k : Fin K, (stepTvDist 𝒯 k) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos hV) hsq_le
  refine ⟨?_, ?_⟩
  · rw [participationRatio, inv_eq_one_div, div_le_div_iff₀ hKpos hden_pos, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hsumsq_le hKpos.le
  · rw [participationRatio, div_le_one hden_pos]
    exact hsq_le

/-- Movement directness $R_{\mathrm{direct}} = \frac{\mathrm{TV}(p_0, p_K)}{V}$ comparing
start-to-end displacement against total path length. -/
def movementDirectness {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) : ℝ :=
  tvDistVec (𝒯.states 0) (𝒯.states (Fin.last K)) / totalPathLength 𝒯

/-- **Range property (`\label{sec:target_agnostic}`)**: For any trajectory with positive total
path length $V > 0$, movement directness satisfies $R_{\mathrm{direct}} \in [0, 1]$. -/
theorem movementDirectness_mem_Icc {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K)
    (hV : 0 < totalPathLength 𝒯) :
    movementDirectness 𝒯 ∈ Set.Icc 0 1 := by
  refine ⟨div_nonneg (tvDistVec_nonneg _ _) hV.le, ?_⟩
  rw [movementDirectness, div_le_one hV]
  exact tvDistVec_endpoint_le_totalPathLength 𝒯

end Motion

/-! ### 4. Commitment: $k_{\mathrm{commit}}(\tau)$, $t_{\mathrm{commit}}(\tau)$, and profile -/

section Commitment

variable {𝒜 : Type*} [Fintype 𝒜]

/-- Predicate holding when some answer $a \in \mathcal{A}$ maintains predictive probability at
least $\tau$ for every step $j \ge k$ through the end of the trajectory. -/
def IsCommittedFrom {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (τ : ℝ) (k : Fin (K + 1)) : Prop :=
  ∃ a : 𝒜, ∀ j : Fin (K + 1), k ≤ j → τ ≤ 𝒯.states j a

/-- Commitment step $k_{\mathrm{commit}}(\tau) = \min \{k : \exists a \in \mathcal{A},\;
\forall j \ge k,\, p_j(a) \ge \tau\}$, returning `none` if no hypothesis remains above $\tau$
through the end of the trajectory (`\label{sec:target_agnostic}`). -/
def commitStep {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (τ : ℝ) : Option (Fin (K + 1)) := by
  classical
  let S := (Finset.univ : Finset (Fin (K + 1))).filter (IsCommittedFrom 𝒯 τ)
  exact if hS : S.Nonempty then some (S.min' hS) else none

/-- Normalized commitment time $t_{\mathrm{commit}}(\tau) = k_{\mathrm{commit}}(\tau) / K$,
returning `none` when commitment is undefined. -/
def commitTime {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (τ : ℝ) : Option ℝ :=
  (commitStep 𝒯 τ).map fun k ↦ (k : ℝ) / (K : ℝ)

/-- Commitment is defined (`isSome`) if and only if some hypothesis remains above $\tau$ from some
step $k$ onward. -/
theorem commitStep_isSome_iff {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (τ : ℝ) :
    (commitStep 𝒯 τ).isSome ↔ ∃ k : Fin (K + 1), IsCommittedFrom 𝒯 τ k := by
  classical
  simp only [commitStep]
  split_ifs with hS
  · obtain ⟨k, hk⟩ := hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨fun _ ↦ ⟨k, hk⟩, fun _ ↦ by simp⟩
  · refine ⟨by simp, fun ⟨k, hk⟩ ↦ False.elim (hS ⟨k, ?_⟩)⟩
    simp [hk]

/-- Characterization of `commitStep 𝒯 τ = some k` as the minimal commitment step. -/
theorem commitStep_eq_some_iff {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (τ : ℝ) (k : Fin (K + 1)) :
    commitStep 𝒯 τ = some k ↔
      IsCommittedFrom 𝒯 τ k ∧ ∀ k' : Fin (K + 1), IsCommittedFrom 𝒯 τ k' → k ≤ k' := by
  classical
  simp only [commitStep]
  split_ifs with hS
  · simp only [Option.some.injEq]
    refine ⟨fun heq ↦ ?_, fun ⟨hk, hmin⟩ ↦ ?_⟩
    · subst heq
      have hmem := Finset.min'_mem _ hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      refine ⟨hmem, fun k' hk' ↦ Finset.min'_le _ k' ?_⟩
      simp [hk']
    · refine le_antisymm (Finset.min'_le _ k (by simp [hk])) ?_
      have hmem := Finset.min'_mem _ hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmin _ hmem
  · refine ⟨by simp, fun ⟨hk, _⟩ ↦ False.elim (hS ⟨k, ?_⟩)⟩
    simp [hk]

/-- **Uniqueness of committed dominance**: For any threshold $\tau > 1/2$, if
`IsCommittedFrom 𝒯 τ k`, then there is a unique answer $a^\star \in \mathcal{A}$ that is the sole
dominant answer at every step $j \ge k$. -/
theorem dominantSet_eq_singleton_of_committed {K : ℕ}
    (𝒯 : AnswerTrajectory 𝒜 K) {τ : ℝ} (hτ : (1 / 2 : ℝ) < τ) {k : Fin (K + 1)}
    (hcomm : IsCommittedFrom 𝒯 τ k) :
    ∃ a : 𝒜, ∀ j : Fin (K + 1), k ≤ j → dominantSet (𝒯.states j) = {a} := by
  classical
  obtain ⟨a, ha⟩ := hcomm
  refine ⟨a, fun j hj ↦ dominantSet_eq_singleton fun b hba ↦ ?_⟩
  have hp := 𝒯.isProbDist j
  have hsum_le : 𝒯.states j a + 𝒯.states j b ≤ 1 := by
    rw [← hp.sum_eq_one]
    have hsub : ({a, b} : Finset 𝒜) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hp.nonneg x
    rwa [Finset.sum_pair hba.symm] at hle
  linarith [ha j hj]

/-- Bundled dynamical reasoning profile along the four dimensions of exploration, revision,
motion, and commitment at threshold $\tau$ (`\label{sec:target_agnostic}`). -/
structure DynamicalProfile where
  /-- Mean effective support $S_{\mathrm{eff}}$ (exploration). -/
  meanEffectiveSupport : ℝ
  /-- Number of dominance switches $N_{\mathrm{switch}}$ (revision). -/
  switchCount : ℕ
  /-- Number of dominance returns $N_{\mathrm{return}}$ (revision). -/
  returnCount : ℕ
  /-- Total path length $V$ (motion). -/
  totalPathLength : ℝ
  /-- Participation ratio $\mathrm{PR}$ (motion). -/
  participationRatio : ℝ
  /-- Movement directness $R_{\mathrm{direct}}$ (motion). -/
  movementDirectness : ℝ
  /-- Normalized commitment time $t_{\mathrm{commit}}(\tau)$ (commitment). -/
  commitTime : Option ℝ

/-- Construct the full `DynamicalProfile` of an answer-distribution trajectory at threshold
$\tau$. -/
def AnswerTrajectory.dynamicalProfile {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (τ : ℝ) :
    DynamicalProfile where
  meanEffectiveSupport := meanEffectiveSupport 𝒯
  switchCount := switchCount 𝒯
  returnCount := returnCount 𝒯
  totalPathLength := totalPathLength 𝒯
  participationRatio := participationRatio 𝒯
  movementDirectness := movementDirectness 𝒯
  commitTime := commitTime 𝒯 τ

end Commitment

/-! ### 5. Mechanisms of success and failure (`\label{sec:success-failure-mechanisms}`) -/

section Mechanisms

variable {𝒜 : Type*} [Fintype 𝒜]

/-- Gold answer $a^\star$ is dominant at step $k$ (`aStar ∈ dominantSet (𝒯.states k)`). -/
def IsGoldDominantAt {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) (k : Fin (K + 1)) : Prop :=
  aStar ∈ dominantSet (𝒯.states k)

/-- **Stable success**: the gold answer remains dominant throughout the observed trajectory. -/
def IsStableSuccess {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : Prop :=
  ∀ k : Fin (K + 1), IsGoldDominantAt 𝒯 aStar k

/-- **Rescue**: the gold answer is not initially dominant ($a^\star \notin D_0$), but is dominant
at the end of the trajectory ($a^\star \in D_K$). -/
def IsRescue {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : Prop :=
  ¬ IsGoldDominantAt 𝒯 aStar 0 ∧ IsGoldDominantAt 𝒯 aStar (Fin.last K)

/-- **Detour success**: the gold answer is dominant initially and at the end of the trajectory,
but temporarily loses dominance at some intermediate step. -/
def IsDetourSuccess {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : Prop :=
  IsGoldDominantAt 𝒯 aStar 0 ∧ IsGoldDominantAt 𝒯 aStar (Fin.last K) ∧
    ∃ k : Fin (K + 1), ¬ IsGoldDominantAt 𝒯 aStar k

/-- **Fragile success**: the realized answer is correct even though the gold answer is not
dominant at the end of the trajectory ($a^\star \notin D_K$). -/
def IsFragileSuccess {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : Prop :=
  ¬ IsGoldDominantAt 𝒯 aStar (Fin.last K)

/-- Enumeration of the four success mechanisms (`\label{sec:success-failure-mechanisms}`). -/
inductive SuccessMechanism
  | stableSuccess
  | rescue
  | detourSuccess
  | fragileSuccess
  deriving DecidableEq, Repr

/-- Classify a correct trajectory into its unique `SuccessMechanism`. -/
def classifySuccess {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : SuccessMechanism := by
  classical
  exact if ¬ IsGoldDominantAt 𝒯 aStar (Fin.last K) then .fragileSuccess
    else if ¬ IsGoldDominantAt 𝒯 aStar 0 then .rescue
    else if ∀ k : Fin (K + 1), IsGoldDominantAt 𝒯 aStar k then .stableSuccess
    else .detourSuccess

/-- The four success mechanisms are exhaustive for every trajectory and gold answer. -/
theorem success_mechanisms_exhaustive {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) :
    IsStableSuccess 𝒯 aStar ∨ IsRescue 𝒯 aStar ∨
      IsDetourSuccess 𝒯 aStar ∨ IsFragileSuccess 𝒯 aStar := by
  by_cases hlast : IsGoldDominantAt 𝒯 aStar (Fin.last K)
  · by_cases hzero : IsGoldDominantAt 𝒯 aStar 0
    · by_cases hall : ∀ k : Fin (K + 1), IsGoldDominantAt 𝒯 aStar k
      · exact Or.inl hall
      · push Not at hall
        exact Or.inr (Or.inr (Or.inl ⟨hzero, hlast, hall⟩))
    · exact Or.inr (Or.inl ⟨hzero, hlast⟩)
  · exact Or.inr (Or.inr (Or.inr hlast))

/-- The four success mechanisms are pairwise mutually exclusive. -/
theorem success_mechanisms_pairwise_disjoint {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) :
    (¬ (IsStableSuccess 𝒯 aStar ∧ IsRescue 𝒯 aStar)) ∧
    (¬ (IsStableSuccess 𝒯 aStar ∧ IsDetourSuccess 𝒯 aStar)) ∧
    (¬ (IsStableSuccess 𝒯 aStar ∧ IsFragileSuccess 𝒯 aStar)) ∧
    (¬ (IsRescue 𝒯 aStar ∧ IsDetourSuccess 𝒯 aStar)) ∧
    (¬ (IsRescue 𝒯 aStar ∧ IsFragileSuccess 𝒯 aStar)) ∧
    (¬ (IsDetourSuccess 𝒯 aStar ∧ IsFragileSuccess 𝒯 aStar)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2, _⟩; exact h2 (h1 0)
  · rintro ⟨h1, _, _, k, hk⟩; exact hk (h1 k)
  · rintro ⟨h1, h2⟩; exact h2 (h1 (Fin.last K))
  · rintro ⟨⟨h1, _⟩, h2, _, _⟩; exact h1 h2
  · rintro ⟨⟨_, h1⟩, h2⟩; exact h2 h1
  · rintro ⟨⟨_, h1, _⟩, h2⟩; exact h2 h1

/-- **Never discovered**: the gold answer is never dominant throughout the observed trajectory. -/
def IsNeverDiscovered {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : Prop :=
  ∀ k : Fin (K + 1), ¬ IsGoldDominantAt 𝒯 aStar k

/-- **Escape**: the gold answer is initially dominant ($a^\star \in D_0$) but is not dominant at
the end of the trajectory ($a^\star \notin D_K$). -/
def IsEscape {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : Prop :=
  IsGoldDominantAt 𝒯 aStar 0 ∧ ¬ IsGoldDominantAt 𝒯 aStar (Fin.last K)

/-- **Failed rescue**: the gold answer is not initially dominant, becomes dominant at some point
during the trajectory, but is not dominant at the end. -/
def IsFailedRescue {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : Prop :=
  ¬ IsGoldDominantAt 𝒯 aStar 0 ∧
    (∃ k : Fin (K + 1), IsGoldDominantAt 𝒯 aStar k) ∧
    ¬ IsGoldDominantAt 𝒯 aStar (Fin.last K)

/-- **Stochastic miss**: the realized answer is incorrect even though the gold answer is dominant
at the end of the trajectory ($a^\star \in D_K$). -/
def IsStochasticMiss {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : Prop :=
  IsGoldDominantAt 𝒯 aStar (Fin.last K)

/-- Enumeration of the four failure mechanisms (`\label{sec:success-failure-mechanisms}`). -/
inductive FailureMechanism
  | neverDiscovered
  | escape
  | failedRescue
  | stochasticMiss
  deriving DecidableEq, Repr

/-- Classify an incorrect trajectory into its unique `FailureMechanism`. -/
def classifyFailure {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : FailureMechanism := by
  classical
  exact if IsGoldDominantAt 𝒯 aStar (Fin.last K) then .stochasticMiss
    else if IsGoldDominantAt 𝒯 aStar 0 then .escape
    else if ∃ k : Fin (K + 1), IsGoldDominantAt 𝒯 aStar k then .failedRescue
    else .neverDiscovered

/-- The four failure mechanisms are exhaustive for every trajectory and gold answer. -/
theorem failure_mechanisms_exhaustive {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) :
    IsNeverDiscovered 𝒯 aStar ∨ IsEscape 𝒯 aStar ∨
      IsFailedRescue 𝒯 aStar ∨ IsStochasticMiss 𝒯 aStar := by
  by_cases hlast : IsGoldDominantAt 𝒯 aStar (Fin.last K)
  · exact Or.inr (Or.inr (Or.inr hlast))
  · by_cases hzero : IsGoldDominantAt 𝒯 aStar 0
    · exact Or.inr (Or.inl ⟨hzero, hlast⟩)
    · by_cases hex : ∃ k : Fin (K + 1), IsGoldDominantAt 𝒯 aStar k
      · exact Or.inr (Or.inr (Or.inl ⟨hzero, hex, hlast⟩))
      · push Not at hex
        exact Or.inl hex

/-- The four failure mechanisms are pairwise mutually exclusive. -/
theorem failure_mechanisms_pairwise_disjoint {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) :
    (¬ (IsNeverDiscovered 𝒯 aStar ∧ IsEscape 𝒯 aStar)) ∧
    (¬ (IsNeverDiscovered 𝒯 aStar ∧ IsFailedRescue 𝒯 aStar)) ∧
    (¬ (IsNeverDiscovered 𝒯 aStar ∧ IsStochasticMiss 𝒯 aStar)) ∧
    (¬ (IsEscape 𝒯 aStar ∧ IsFailedRescue 𝒯 aStar)) ∧
    (¬ (IsEscape 𝒯 aStar ∧ IsStochasticMiss 𝒯 aStar)) ∧
    (¬ (IsFailedRescue 𝒯 aStar ∧ IsStochasticMiss 𝒯 aStar)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2, _⟩; exact h1 0 h2
  · rintro ⟨h1, _, ⟨k, hk⟩, _⟩; exact h1 k hk
  · rintro ⟨h1, h2⟩; exact h1 (Fin.last K) h2
  · rintro ⟨⟨h1, _⟩, h2, _, _⟩; exact h2 h1
  · rintro ⟨⟨_, h1⟩, h2⟩; exact h1 h2
  · rintro ⟨⟨_, _, h1⟩, h2⟩; exact h1 h2

end Mechanisms

/-! ### 6. Balanced two-way ANOVA variance decomposition -/

section VarianceDecomposition

variable {M T : Type*} [Fintype M] [Fintype T]

/-- Model marginal mean $\mu_{m\cdot} = \frac{1}{|T|} \sum_t \mu_{mt}$. -/
def modelMarginalMean (μ : M → T → ℝ) (m : M) : ℝ :=
  (∑ t : T, μ m t) / (Fintype.card T : ℝ)

/-- Task marginal mean $\mu_{\cdot t} = \frac{1}{|M|} \sum_m \mu_{mt}$. -/
def taskMarginalMean (μ : M → T → ℝ) (t : T) : ℝ :=
  (∑ m : M, μ m t) / (Fintype.card M : ℝ)

/-- Grand mean $\mu = \frac{1}{|M||T|} \sum_{m, t} \mu_{mt}$ across all model-task cells. -/
def grandMean (μ : M → T → ℝ) : ℝ :=
  (∑ m : M, ∑ t : T, μ m t) / ((Fintype.card M : ℝ) * (Fintype.card T : ℝ))

/-- Model variance component
$\sigma^2_{\mathrm{model}} = \frac{1}{|M|} \sum_m (\mu_{m\cdot} - \mu)^2$. -/
def modelVariance (μ : M → T → ℝ) : ℝ :=
  (∑ m : M, (modelMarginalMean μ m - grandMean μ) ^ 2) / (Fintype.card M : ℝ)

/-- Task variance component
$\sigma^2_{\mathrm{task}} = \frac{1}{|T|} \sum_t (\mu_{\cdot t} - \mu)^2$. -/
def taskVariance (μ : M → T → ℝ) : ℝ :=
  (∑ t : T, (taskMarginalMean μ t - grandMean μ) ^ 2) / (Fintype.card T : ℝ)

/-- Model-task interaction variance component
$\sigma^2_{\mathrm{interaction}} = \frac{1}{|M||T|} \sum_{m, t}
(\mu_{mt} - \mu_{m\cdot} - \mu_{\cdot t} + \mu)^2$. -/
def interactionVariance (μ : M → T → ℝ) : ℝ :=
  (∑ m : M, ∑ t : T,
    (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) ^ 2) /
    ((Fintype.card M : ℝ) * (Fintype.card T : ℝ))

/-- Within-condition variance component
$\sigma^2_{\mathrm{within}} = \frac{1}{|M||T|} \sum_{m, t} v_{mt}$. -/
def withinVariance (v : M → T → ℝ) : ℝ :=
  (∑ m : M, ∑ t : T, v m t) / ((Fintype.card M : ℝ) * (Fintype.card T : ℝ))

/-- Total variance across equally weighted model-task cells:
$\sigma^2_{\mathrm{total}} = \frac{1}{|M||T|} \sum_{m, t} ((\mu_{mt} - \mu)^2 + v_{mt})$. -/
def totalVariance (μ v : M → T → ℝ) : ℝ :=
  (∑ m : M, ∑ t : T, ((μ m t - grandMean μ) ^ 2 + v m t)) /
    ((Fintype.card M : ℝ) * (Fintype.card T : ℝ))

/-- **Balanced two-way ANOVA identity (`\label{app:visualization_reproduction}`)**:
For any nonempty finite sets of models $M$ and tasks $T$, total variance decomposes orthogonally as
$\sigma^2_{\mathrm{total}} = \sigma^2_{\mathrm{model}} + \sigma^2_{\mathrm{task}} +
\sigma^2_{\mathrm{interaction}} + \sigma^2_{\mathrm{within}}$. -/
theorem anova_variance_decomposition [Nonempty M] [Nonempty T] (μ v : M → T → ℝ) :
    totalVariance μ v =
      modelVariance μ + taskVariance μ + interactionVariance μ + withinVariance v := by
  have hM : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hT : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hMT : (Fintype.card M : ℝ) * (Fintype.card T : ℝ) ≠ 0 := mul_ne_zero hM hT
  have hsum_m : ∀ m : M, ∑ t : T, (μ m t - modelMarginalMean μ m) = 0 := fun m ↦ by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      modelMarginalMean]
    field_simp [hT]
    ring
  have hsum_t : ∀ t : T, ∑ m : M, (μ m t - taskMarginalMean μ t) = 0 := fun t ↦ by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      taskMarginalMean]
    field_simp [hM]
    ring
  have hsum_m_grand : ∑ m : M, (modelMarginalMean μ m - grandMean μ) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      modelMarginalMean, grandMean, ← Finset.sum_div]
    field_simp [hM, hT]
    ring
  have hsum_t_grand : ∑ t : T, (taskMarginalMean μ t - grandMean μ) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      taskMarginalMean, grandMean, ← Finset.sum_div]
    rw [Finset.sum_comm]
    field_simp [hM, hT]
    ring
  have hbetween :
      (∑ m : M, ∑ t : T, (μ m t - grandMean μ) ^ 2) =
        (Fintype.card T : ℝ) * ∑ m : M, (modelMarginalMean μ m - grandMean μ) ^ 2 +
        (Fintype.card M : ℝ) * ∑ t : T, (taskMarginalMean μ t - grandMean μ) ^ 2 +
        ∑ m : M, ∑ t : T,
          (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) ^ 2 := by
    have hexp : ∀ m : M, ∀ t : T,
        (μ m t - grandMean μ) ^ 2 =
          (modelMarginalMean μ m - grandMean μ) ^ 2 +
          (taskMarginalMean μ t - grandMean μ) ^ 2 +
          (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) ^ 2 +
          2 * (modelMarginalMean μ m - grandMean μ) * (taskMarginalMean μ t - grandMean μ) +
          2 * (modelMarginalMean μ m - grandMean μ) *
            (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) +
          2 * (taskMarginalMean μ t - grandMean μ) *
            (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) := fun m t ↦ by
      ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have hc1 :
        ∑ m : M, ∑ t : T,
          2 * (modelMarginalMean μ m - grandMean μ) * (taskMarginalMean μ t - grandMean μ) = 0 := by
      simp_rw [← Finset.mul_sum, hsum_t_grand, mul_zero, Finset.sum_const_zero]
    have hc2 :
        ∑ m : M, ∑ t : T,
          2 * (modelMarginalMean μ m - grandMean μ) *
            (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [← Finset.mul_sum]
      have hinner :
          ∑ t : T, (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) =
            (∑ t : T, (μ m t - modelMarginalMean μ m)) -
              ∑ t : T, (taskMarginalMean μ t - grandMean μ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hinner, hsum_m m, hsum_t_grand, sub_zero, mul_zero]
    have hc3 :
        ∑ m : M, ∑ t : T,
          2 * (taskMarginalMean μ t - grandMean μ) *
            (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [← Finset.mul_sum]
      have hinner :
          ∑ m : M, (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) =
            (∑ m : M, (μ m t - taskMarginalMean μ t)) -
              ∑ m : M, (modelMarginalMean μ m - grandMean μ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hinner, hsum_t t, hsum_m_grand, sub_zero, mul_zero]
    have hs1 :
        ∑ _m : M, ∑ t : T, (taskMarginalMean μ t - grandMean μ) ^ 2 =
          (Fintype.card M : ℝ) * ∑ t : T, (taskMarginalMean μ t - grandMean μ) ^ 2 := by
      simp
    have hs2 :
        ∑ m : M, ∑ _t : T, (modelMarginalMean μ m - grandMean μ) ^ 2 =
          (Fintype.card T : ℝ) * ∑ m : M, (modelMarginalMean μ m - grandMean μ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hc1, hc2, hc3, hs1, hs2]
    ring
  simp only [totalVariance, modelVariance, taskVariance, interactionVariance, withinVariance,
    Finset.sum_add_distrib, hbetween]
  field_simp [hM, hT, hMT]

end VarianceDecomposition

end Papers.arxiv_2609_09030
