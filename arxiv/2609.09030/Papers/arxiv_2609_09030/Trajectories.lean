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

public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Answer-Distribution Trajectories and Strict Refinement over Endpoint and Entropy Summaries

This module formalizes Section 3 (`\label{sec:framework}`) and Appendix A.4
(`\label{subsec:mc_answer_distribution}`) of *Answer-Distribution Trajectories: A
Stochastic-Dynamics View of LLM Reasoning* (`arXiv:2609.09030v2`):

- Autoregressive reasoning models, prefix-conditioned predictive distributions over discrete
  answer labels (`\label{def:modelpredictive}`, `\label{def:prefixpredictive}`), and the
  induced answer-distribution trajectory $\mathcal{T}(q, c) = (p_0, p_1, \ldots, p_K)$.
- Empirical Monte-Carlo prefix-conditioned answer distributions
  (`\label{subsec:mc_answer_distribution}`).
- Endpoint prediction $E(\mathcal{T}) = \arg\max_{a \in \mathcal{A}} p_K(a)$ (both the canonical
  set-valued maximizer `dominantSet` and any tie-breaking selector) and entropy trajectory
  $\mathcal{H}(\mathcal{T}) = (H(p_0), \ldots, H(p_K))$.
- Deterministic projection (`\label{prop:projection}`), non-identifiability of both endpoint
  prediction and entropy trajectories (`\label{prop:nonidentifiability}`, with the binary answer
  witnesses of Appendix C `\label{app:proofs}` and arbitrary finite spaces with
  $|\mathcal{A}| \ge 2$), and strict representation refinement (`\label{cor:finer}`).

## Main declarations

- `AutoregressiveReasoningModel`, `prefixPredictiveDist`, `isProbDist_prefixPredictiveDist`,
  `prefixPredictiveDist_eq_tsum`: prefix-conditioned predictive distribution and continuation
  marginalization.
- `AnswerTrajectory`, `inducedTrajectory`, `empiricalAnswerDist`, `isProbDist_empiricalAnswerDist`:
  answer-distribution trajectories and Monte-Carlo empirical estimators.
- `dominantSet`, `endpointDominantSet`, `IsValidEndpointSelector`, `entropyTrajectory`:
  endpoint prediction and Shannon-entropy trajectory maps.
- `endpointDominantSet_deterministic`, `endpointSelector_deterministic`,
  `entropyTrajectory_deterministic`: deterministic projection (`\label{prop:projection}`).
- `endpointDominantSet_not_injective`, `endpointSelector_not_injective`,
  `entropyTrajectory_not_injective_fin_two`, `entropyTrajectory_not_injective`:
  non-identifiability (`\label{prop:nonidentifiability}`).
- `trajectory_strictly_finer_than_endpoint`, `trajectory_strictly_finer_than_entropy`:
  strict refinement (`\label{cor:finer}`).

## Source correspondence

- `main.tex` `\label{def:modelpredictive}`: `AutoregressiveReasoningModel`,
  `AutoregressiveReasoningModel.reasoningTraceProb`,
  `AutoregressiveReasoningModel.answerSeqProb`.
- `main.tex` `\label{def:prefixpredictive}`: `prefixPredictiveDist`,
  `isProbDist_prefixPredictiveDist`, `prefixPredictiveDist_eq_tsum`.
- `main.tex` Definition 3 (`\label{sec:trajectories}`): `AnswerTrajectory`, `inducedTrajectory`.
- `main.tex` `\label{prop:projection}`: `endpointDominantSet_deterministic`,
  `endpointSelector_deterministic`, `entropyTrajectory_deterministic`.
- `main.tex` `\label{prop:nonidentifiability}` and `AppendixC_proofs.tex` `\label{app:proofs}`:
  `endpointDominantSet_not_injective`, `endpointSelector_not_injective`,
  `entropyTrajectory_not_injective_fin_two`, `entropyTrajectory_not_injective`.
- `main.tex` `\label{cor:finer}`: `trajectory_strictly_finer_than_endpoint`,
  `trajectory_strictly_finer_than_entropy`.
- `AppendixA_experimental_setup.tex` `\label{subsec:mc_answer_distribution}`:
  `empiricalAnswerDist`, `isProbDist_empiricalAnswerDist`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2609_09030

/-! ### 1. Autoregressive reasoning models and prefix-conditioned predictive distributions -/

/-- A generative reasoning model over query type `Q`, token vocabulary `V`, and discrete answer
space `𝒜`, equipped with token-level conditional probabilities, continuation distributions
conditioned on reasoning prefixes, conditional answer sequence distributions, and a deterministic
answer parser `parse`. -/
structure AutoregressiveReasoningModel (Q V 𝒜 : Type*) where
  /-- Next-token probability $p_\theta(c_k \mid q, c_{1:k-1})$ in the reasoning trace. -/
  reasoningTokenProb : Q → List V → V → ℝ
  /-- Next-token probability $p_\theta(a_t \mid q, c_{1:K}, a_{1:t-1})$ in the answer sequence. -/
  answerTokenProb : Q → List V → List V → V → ℝ
  /-- Conditional distribution $p_\theta(C_{>k} \mid q, c_{1:k})$ over future reasoning
  continuations after prefix $c_{1:k}$. -/
  continuationDist : Q → List V → PMF (List V)
  /-- Conditional distribution $p_\theta(A_{1:T} \mid q, c_{1:K})$ over answer token sequences
  given query $q$ and complete reasoning trace $c_{1:K}$. -/
  answerSeqDist : Q → List V → PMF (List V)
  /-- Deterministic parser mapping generated answer token sequences $A_{1:T}$ to discrete answer
  labels $Y \in \mathcal{A}$ (including any designated null category). -/
  parse : List V → 𝒜

namespace AutoregressiveReasoningModel

variable {Q V 𝒜 : Type*} (M : AutoregressiveReasoningModel Q V 𝒜)

/-- Autoregressive product formula $\prod_{k=0}^{K-1} p_\theta(c_{k+1} \mid q, c_{1:k})$ for a
reasoning token sequence $c = [c_1, \dots, c_K]$. -/
def reasoningTraceProb (q : Q) (c : List V) : ℝ :=
  ∏ k : Fin c.length, M.reasoningTokenProb q (c.take k) c[k]

/-- Autoregressive product formula $\prod_{t=0}^{T-1} p_\theta(a_{t+1} \mid q, c, a_{1:t})$ for an
answer token sequence $a = [a_1, \dots, a_T]$ conditioned on reasoning trace $c$. -/
def answerSeqProb (q : Q) (c a : List V) : ℝ :=
  ∏ t : Fin a.length, M.answerTokenProb q c (a.take t) a[t]

/-- Prefix-conditioned predictive probability mass function $p_\theta(Y = \cdot \mid q, u)$ over
discrete answer labels obtained by marginalizing over future reasoning continuations $w$ and
pushing forward through the deterministic parser `M.parse`. -/
def prefixPredictivePMF (q : Q) (u : List V) : PMF 𝒜 :=
  (M.continuationDist q u).bind fun w ↦ (M.answerSeqDist q (u ++ w)).map M.parse

/-- Real-valued prefix-conditioned predictive distribution $p_u(a) = p_\theta(Y = a \mid q, u)$
on a finite discrete answer space $\mathcal{A}$. -/
def prefixPredictiveDist (q : Q) (u : List V) (a : 𝒜) : ℝ :=
  (M.prefixPredictivePMF q u).toProbDist a

/-- For every query $q$ and reasoning prefix $u$, `M.prefixPredictiveDist q u` is a valid
probability distribution on $\mathcal{A}$. -/
theorem isProbDist_prefixPredictiveDist [Fintype 𝒜] (q : Q) (u : List V) :
    IsProbDist (M.prefixPredictiveDist q u) :=
  (M.prefixPredictivePMF q u).isProbDist_toProbDist

/-- Marginalization expansion of the prefix-conditioned predictive distribution over all future
reasoning continuations $w = c_{>k}$ (`\label{def:prefixpredictive}`). -/
theorem prefixPredictiveDist_eq_tsum (q : Q) (u : List V) (a : 𝒜) :
    M.prefixPredictiveDist q u a =
      ∑' w : List V, (M.continuationDist q u w).toReal *
        ((M.answerSeqDist q (u ++ w)).map M.parse a).toReal := by
  have hne : ∀ w : List V,
      M.continuationDist q u w * (M.answerSeqDist q (u ++ w)).map M.parse a ≠ ⊤ := fun w ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [prefixPredictiveDist, PMF.toProbDist_apply, prefixPredictivePMF, PMF.bind_apply,
    ENNReal.tsum_toReal_eq hne]
  exact tsum_congr fun w ↦ ENNReal.toReal_mul

end AutoregressiveReasoningModel

/-! ### 2. Answer-distribution trajectories and Monte-Carlo empirical estimators -/

/-- An answer-distribution trajectory $\mathcal{T} = (p_0, p_1, \dots, p_K)$ of horizon $K$ over
a finite discrete answer space $\mathcal{A}$, consisting of a sequence of $K + 1$ probability
distributions indexed by reasoning prefix length $k \in \{0, \dots, K\}$. -/
@[ext]
structure AnswerTrajectory (𝒜 : Type*) [Fintype 𝒜] (K : ℕ) where
  /-- Predictive answer distribution $p_k : \mathcal{A} \to \mathbb{R}$ after $k$ CoT tokens. -/
  states : Fin (K + 1) → 𝒜 → ℝ
  /-- Each state $p_k$ is a valid probability distribution on $\mathcal{A}$. -/
  isProbDist : ∀ k : Fin (K + 1), IsProbDist (states k)

/-- The answer-distribution trajectory $\mathcal{T}(q, c) = (p_0, p_1, \dots, p_K)$ induced by a
model `M`, query `q`, and realized reasoning trace `c` of length $K = c.\mathrm{length}$
(Definition 3, `\label{sec:trajectories}`). -/
def AutoregressiveReasoningModel.inducedTrajectory {Q V 𝒜 : Type*} [Fintype 𝒜]
    (M : AutoregressiveReasoningModel Q V 𝒜) (q : Q) (c : List V) :
    AnswerTrajectory 𝒜 c.length where
  states k := M.prefixPredictiveDist q (c.take k)
  isProbDist k := M.isProbDist_prefixPredictiveDist q (c.take k)

/-- Empirical Monte-Carlo prefix-conditioned answer distribution
$\widehat{p}_k(a) = \frac{1}{N} \sum_{i=1}^N \mathbf{1}\{Y^{(i)} = a\}$ computed from $N$
independent parsed continuation samples $Y : \mathrm{Fin}\,N \to \mathcal{A}$
(`\label{subsec:mc_answer_distribution}`). -/
def empiricalAnswerDist {𝒜 : Type*} {N : ℕ} [DecidableEq 𝒜] (Y : Fin N → 𝒜) (a : 𝒜) : ℝ :=
  ((Finset.univ.filter fun i : Fin N ↦ Y i = a).card : ℝ) / (N : ℝ)

/-- Unfolding formula for `empiricalAnswerDist`. -/
lemma empiricalAnswerDist_def {𝒜 : Type*} {N : ℕ} [DecidableEq 𝒜] (Y : Fin N → 𝒜) (a : 𝒜) :
    empiricalAnswerDist Y a =
      ((Finset.univ.filter fun i : Fin N ↦ Y i = a).card : ℝ) / (N : ℝ) :=
  rfl

/-- For any positive sample count $N > 0$, the Monte-Carlo empirical distribution
`empiricalAnswerDist Y` is a valid probability distribution on $\mathcal{A}$. -/
theorem isProbDist_empiricalAnswerDist {𝒜 : Type*} {N : ℕ} [Fintype 𝒜] [DecidableEq 𝒜]
    (hN : 0 < N) (Y : Fin N → 𝒜) :
    IsProbDist (empiricalAnswerDist Y) := by
  rw [isProbDist_iff]
  refine ⟨fun a ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  have hsum : (∑ a : 𝒜, (Finset.univ.filter fun i : Fin N ↦ Y i = a).card) = N := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (f := Y) (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset 𝒜))
      (fun i _ ↦ Finset.mem_univ (Y i))
    simpa using hcard.symm
  simp only [empiricalAnswerDist_def, ← Finset.sum_div, ← Nat.cast_sum, hsum]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))

/-! ### 3. Dominant answer sets, endpoint prediction, and entropy trajectories -/

section Summaries

variable {𝒜 : Type*} [Fintype 𝒜]

/-- The set of dominant (probability-maximizing) answers $D(p) = \arg\max_{a \in \mathcal{A}} p(a)$
for a predictive distribution $p : \mathcal{A} \to \mathbb{R}$. -/
def dominantSet (p : 𝒜 → ℝ) : Finset 𝒜 :=
  Finset.univ.filter fun a : 𝒜 ↦ ∀ b : 𝒜, p b ≤ p a

/-- Membership characterization for `dominantSet`. -/
@[simp, grind =]
lemma mem_dominantSet_iff {p : 𝒜 → ℝ} {a : 𝒜} :
    a ∈ dominantSet p ↔ ∀ b : 𝒜, p b ≤ p a := by
  simp [dominantSet]

/-- On any nonempty finite answer space, `dominantSet p` is nonempty. -/
theorem dominantSet_nonempty [Nonempty 𝒜] (p : 𝒜 → ℝ) :
    (dominantSet p).Nonempty := by
  obtain ⟨a, _, hmax⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  exact ⟨a, mem_dominantSet_iff.mpr fun b ↦ hmax b (Finset.mem_univ b)⟩

/-- If $a^\star \in \mathcal{A}$ strictly exceeds every other answer under $p$, then
`dominantSet p = {a^\star}`. -/
theorem dominantSet_eq_singleton {p : 𝒜 → ℝ} {a : 𝒜}
    (hstrict : ∀ b : 𝒜, b ≠ a → p b < p a) :
    dominantSet p = {a} := by
  classical
  ext b
  simp only [mem_dominantSet_iff, Finset.mem_singleton]
  refine ⟨fun hb ↦ ?_, fun hba c ↦ ?_⟩
  · by_contra hba
    linarith [hstrict b hba, hb a]
  · subst hba
    rcases eq_or_ne c b with rfl | hcb
    · exact le_rfl
    · exact (hstrict c hcb).le

/-- Set-valued endpoint prediction $E(\mathcal{T}) = \arg\max_{a \in \mathcal{A}} p_K(a)$ of an
answer-distribution trajectory $\mathcal{T} = (p_0, \dots, p_K)$. -/
def endpointDominantSet {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) : Finset 𝒜 :=
  dominantSet (𝒯.states (Fin.last K))

/-- A single-valued endpoint tie-breaking selector `sel : (𝒜 → ℝ) → 𝒜` is valid if it always
selects a probability-maximizing answer `sel p ∈ dominantSet p`. -/
def IsValidEndpointSelector (sel : (𝒜 → ℝ) → 𝒜) : Prop :=
  ∀ p : 𝒜 → ℝ, IsProbDist p → sel p ∈ dominantSet p

/-- Single-valued endpoint prediction `sel p_K` induced by a valid selector `sel`. -/
def endpointPrediction {K : ℕ} (sel : (𝒜 → ℝ) → 𝒜) (𝒯 : AnswerTrajectory 𝒜 K) : 𝒜 :=
  sel (𝒯.states (Fin.last K))

/-- The Shannon-entropy trajectory $\mathcal{H}(\mathcal{T}) = (H(p_0), H(p_1), \dots, H(p_K))$
of an answer-distribution trajectory $\mathcal{T} = (p_0, \dots, p_K)$. -/
def entropyTrajectory {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (k : Fin (K + 1)) : ℝ :=
  finiteShannonEntropy (𝒯.states k)

/-- Unfolding formula for `entropyTrajectory`. -/
lemma entropyTrajectory_apply {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (k : Fin (K + 1)) :
    entropyTrajectory 𝒯 k = finiteShannonEntropy (𝒯.states k) :=
  rfl

/-! ### 4. Proposition 1: Trajectory determines endpoint and entropy (`\label{prop:projection}`) -/

/-- **Proposition 1 (Endpoint determinism, `\label{prop:projection}`)**: Set-valued endpoint
prediction `endpointDominantSet 𝒯` is a deterministic function of the trajectory `𝒯` (depending
only on its terminal state `𝒯.states (Fin.last K)`). -/
theorem endpointDominantSet_deterministic {K : ℕ} {𝒯₁ 𝒯₂ : AnswerTrajectory 𝒜 K}
    (h : 𝒯₁ = 𝒯₂) :
    endpointDominantSet 𝒯₁ = endpointDominantSet 𝒯₂ :=
  congrArg endpointDominantSet h

/-- **Proposition 1 (Single-valued endpoint determinism, `\label{prop:projection}`)**: Any
single-valued endpoint prediction `endpointPrediction sel 𝒯` is a deterministic function of `𝒯`. -/
theorem endpointPrediction_deterministic {K : ℕ} (sel : (𝒜 → ℝ) → 𝒜)
    {𝒯₁ 𝒯₂ : AnswerTrajectory 𝒜 K} (h : 𝒯₁ = 𝒯₂) :
    endpointPrediction sel 𝒯₁ = endpointPrediction sel 𝒯₂ :=
  congrArg (endpointPrediction sel) h

/-- **Proposition 1 (Entropy trajectory determinism, `\label{prop:projection}`)**: The entropy
trajectory $\mathcal{H}(\mathcal{T}) = (H(p_0), \dots, H(p_K))$ is a deterministic function of
the answer-distribution trajectory `𝒯`. -/
theorem entropyTrajectory_deterministic {K : ℕ} {𝒯₁ 𝒯₂ : AnswerTrajectory 𝒜 K}
    (h : 𝒯₁ = 𝒯₂) :
    entropyTrajectory 𝒯₁ = entropyTrajectory 𝒯₂ :=
  congrArg entropyTrajectory h

end Summaries

/-! ### 5. Proposition 2 & Corollary 1: Non-identifiability and strict refinement -/

section NonIdentifiability

private def witnessTrajStable : AnswerTrajectory (Fin 2) 2 where
  states _ := binaryPrior (0.9 : ℝ)
  isProbDist _ := isProbDist_binaryPrior (by norm_num) (by norm_num)

private def witnessTrajRevision : AnswerTrajectory (Fin 2) 2 where
  states k :=
    if k = 0 then binaryPrior (0.1 : ℝ)
    else if k = 1 then binaryPrior (0.4 : ℝ)
    else binaryPrior (0.9 : ℝ)
  isProbDist k := by
    fin_cases k <;> exact isProbDist_binaryPrior (by norm_num) (by norm_num)

private def witnessTrajFlipped : AnswerTrajectory (Fin 2) 2 where
  states _ := binaryPrior (0.1 : ℝ)
  isProbDist _ := isProbDist_binaryPrior (by norm_num) (by norm_num)

private lemma dominantSet_binaryPrior_nine_tenths :
    dominantSet (binaryPrior (0.9 : ℝ)) = {0} := by
  refine dominantSet_eq_singleton fun b hb ↦ ?_
  fin_cases b
  · exact absurd rfl hb
  · simp only [binaryPrior_zero]
    norm_num

private lemma binaryPrior_one_tenth_eq_comp_swap :
    binaryPrior (0.1 : ℝ) = binaryPrior (0.9 : ℝ) ∘ Equiv.swap (0 : Fin 2) 1 := by
  ext i
  fin_cases i <;> simp <;> norm_num

/-- **Proposition 2(1) (`\label{prop:nonidentifiability}`, `\label{app:proofs}`)**: Set-valued
endpoint prediction is non-injective: on the binary answer space $\mathrm{Fin}\,2$ and horizon
$K = 2$, there exist distinct trajectories $\mathcal{T}_1 \neq \mathcal{T}_2$ with identical
endpoint prediction $E(\mathcal{T}_1) = E(\mathcal{T}_2) = \{0\}$. -/
theorem endpointDominantSet_not_injective :
    ∃ 𝒯₁ 𝒯₂ : AnswerTrajectory (Fin 2) 2,
      𝒯₁ ≠ 𝒯₂ ∧ endpointDominantSet 𝒯₁ = endpointDominantSet 𝒯₂ := by
  refine ⟨witnessTrajStable, witnessTrajRevision, ?_, ?_⟩
  · intro heq
    have h0 := congrFun (congrFun (congrArg AnswerTrajectory.states heq) 0) 0
    simp [witnessTrajStable, witnessTrajRevision] at h0
    norm_num at h0
  · simp [endpointDominantSet, witnessTrajStable, witnessTrajRevision]

/-- **Proposition 2(1) (`\label{prop:nonidentifiability}` — single-valued endpoint)**: For every
valid endpoint selector `sel`, `endpointPrediction sel` is non-injective on
`AnswerTrajectory (Fin 2) 2`. -/
theorem endpointPrediction_not_injective {sel : (Fin 2 → ℝ) → Fin 2}
    (hsel : IsValidEndpointSelector sel) :
    ∃ 𝒯₁ 𝒯₂ : AnswerTrajectory (Fin 2) 2,
      𝒯₁ ≠ 𝒯₂ ∧ endpointPrediction sel 𝒯₁ = endpointPrediction sel 𝒯₂ := by
  refine ⟨witnessTrajStable, witnessTrajRevision, ?_, ?_⟩
  · intro heq
    have h0 := congrFun (congrFun (congrArg AnswerTrajectory.states heq) 0) 0
    simp [witnessTrajStable, witnessTrajRevision] at h0
    norm_num at h0
  · have h1 := hsel _ (witnessTrajStable.isProbDist (Fin.last 2))
    have h2 := hsel _ (witnessTrajRevision.isProbDist (Fin.last 2))
    have hs1 : witnessTrajStable.states (Fin.last 2) = binaryPrior (0.9 : ℝ) := rfl
    have hs2 : witnessTrajRevision.states (Fin.last 2) = binaryPrior (0.9 : ℝ) := rfl
    rw [hs1, dominantSet_binaryPrior_nine_tenths, Finset.mem_singleton] at h1
    rw [hs2, dominantSet_binaryPrior_nine_tenths, Finset.mem_singleton] at h2
    exact h1.trans h2.symm

/-- **Proposition 2(2) (`\label{prop:nonidentifiability}`, `\label{app:proofs}`)**: On the binary
answer space $\mathrm{Fin}\,2$ and horizon $K = 2$, the entropy trajectory map $\mathcal{H}$ is
non-injective: the constant trajectories $(0.9, 0.1)^{\otimes 3}$ and $(0.1, 0.9)^{\otimes 3}$
are distinct yet share the exact same entropy trajectory. -/
theorem entropyTrajectory_not_injective_fin_two :
    ∃ 𝒯₁ 𝒯₂ : AnswerTrajectory (Fin 2) 2,
      𝒯₁ ≠ 𝒯₂ ∧ entropyTrajectory 𝒯₁ = entropyTrajectory 𝒯₂ := by
  refine ⟨witnessTrajStable, witnessTrajFlipped, ?_, ?_⟩
  · intro heq
    have h0 := congrFun (congrFun (congrArg AnswerTrajectory.states heq) 0) 0
    simp [witnessTrajStable, witnessTrajFlipped] at h0
    norm_num at h0
  · ext k
    simp only [entropyTrajectory_apply, witnessTrajStable, witnessTrajFlipped,
      binaryPrior_one_tenth_eq_comp_swap]
    exact (finiteShannonEntropy_comp_equiv (Equiv.swap (0 : Fin 2) 1)
      (binaryPrior (0.9 : ℝ))).symm

/-- **Proposition 2(2) (`\label{prop:nonidentifiability}` — general $|\mathcal{A}| \ge 2$)**:
For every finite answer space $\mathcal{A}$ with $|\mathcal{A}| \ge 2$ and every horizon $K$, the
entropy trajectory map $\mathcal{H}$ is non-injective. -/
theorem entropyTrajectory_not_injective {𝒜 : Type*} [Fintype 𝒜]
    (hcard : 2 ≤ Fintype.card 𝒜) (K : ℕ) :
    ∃ 𝒯₁ 𝒯₂ : AnswerTrajectory 𝒜 K,
      𝒯₁ ≠ 𝒯₂ ∧ entropyTrajectory 𝒯₁ = entropyTrajectory 𝒯₂ := by
  classical
  have hnt : Nontrivial 𝒜 := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne 𝒜
  let p₁ : 𝒜 → ℝ := Pi.single a 1
  let p₂ : 𝒜 → ℝ := Pi.single b 1
  have hp₁ : IsProbDist p₁ := isProbDist_pi_single a
  have hp₂ : IsProbDist p₂ := isProbDist_pi_single b
  let 𝒯₁ : AnswerTrajectory 𝒜 K := ⟨fun _ ↦ p₁, fun _ ↦ hp₁⟩
  let 𝒯₂ : AnswerTrajectory 𝒜 K := ⟨fun _ ↦ p₂, fun _ ↦ hp₂⟩
  refine ⟨𝒯₁, 𝒯₂, ?_, ?_⟩
  · intro heq
    have h0 := congrFun (congrFun (congrArg AnswerTrajectory.states heq) 0) a
    simp [𝒯₁, 𝒯₂, p₁, p₂, hab.symm] at h0
  · ext k
    simp only [entropyTrajectory_apply, 𝒯₁, 𝒯₂, p₁, p₂, finiteShannonEntropy_pi_single]

/-- **Corollary 1 (`\label{cor:finer}` — strict refinement over endpoint prediction)**:
Equality of trajectories strictly refines equality of endpoint predictions, and there exists no
recovery map reconstructing a trajectory from its endpoint prediction alone. -/
theorem trajectory_strictly_finer_than_endpoint :
    (∀ {𝒜 : Type*} [Fintype 𝒜] {K : ℕ} (𝒯₁ 𝒯₂ : AnswerTrajectory 𝒜 K),
      𝒯₁ = 𝒯₂ → endpointDominantSet 𝒯₁ = endpointDominantSet 𝒯₂) ∧
    (¬ ∀ 𝒯₁ 𝒯₂ : AnswerTrajectory (Fin 2) 2,
      endpointDominantSet 𝒯₁ = endpointDominantSet 𝒯₂ → 𝒯₁ = 𝒯₂) ∧
    (¬ ∃ recover : Finset (Fin 2) → AnswerTrajectory (Fin 2) 2,
      ∀ 𝒯 : AnswerTrajectory (Fin 2) 2, recover (endpointDominantSet 𝒯) = 𝒯) := by
  refine ⟨fun _ _ h ↦ endpointDominantSet_deterministic h, ?_, ?_⟩
  · intro hall
    obtain ⟨𝒯₁, 𝒯₂, hne, heq⟩ := endpointDominantSet_not_injective
    exact hne (hall 𝒯₁ 𝒯₂ heq)
  · rintro ⟨recover, hrec⟩
    obtain ⟨𝒯₁, 𝒯₂, hne, heq⟩ := endpointDominantSet_not_injective
    exact hne (by rw [← hrec 𝒯₁, ← hrec 𝒯₂, heq])

/-- **Corollary 1 (`\label{cor:finer}` — strict refinement over entropy trajectories)**:
Equality of trajectories strictly refines equality of entropy trajectories, and for any finite
answer space with $|\mathcal{A}| \ge 2$, there exists no recovery map reconstructing a trajectory
from its entropy trajectory alone. -/
theorem trajectory_strictly_finer_than_entropy :
    (∀ {𝒜 : Type*} [Fintype 𝒜] {K : ℕ} (𝒯₁ 𝒯₂ : AnswerTrajectory 𝒜 K),
      𝒯₁ = 𝒯₂ → entropyTrajectory 𝒯₁ = entropyTrajectory 𝒯₂) ∧
    (∀ {𝒜 : Type*} [Fintype 𝒜], 2 ≤ Fintype.card 𝒜 → ∀ K : ℕ,
      (¬ ∀ 𝒯₁ 𝒯₂ : AnswerTrajectory 𝒜 K,
        entropyTrajectory 𝒯₁ = entropyTrajectory 𝒯₂ → 𝒯₁ = 𝒯₂) ∧
      (¬ ∃ recover : (Fin (K + 1) → ℝ) → AnswerTrajectory 𝒜 K,
        ∀ 𝒯 : AnswerTrajectory 𝒜 K, recover (entropyTrajectory 𝒯) = 𝒯)) := by
  refine ⟨fun _ _ h ↦ entropyTrajectory_deterministic h, fun hcard K ↦ ?_⟩
  obtain ⟨𝒯₁, 𝒯₂, hne, heq⟩ := entropyTrajectory_not_injective hcard K
  refine ⟨fun hall ↦ hne (hall 𝒯₁ 𝒯₂ heq), ?_⟩
  rintro ⟨recover, hrec⟩
  exact hne (by rw [← hrec 𝒯₁, ← hrec 𝒯₂, heq])

end NonIdentifiability

end Papers.arxiv_2609_09030
