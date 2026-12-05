module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenrui Yu, Jaron Skovsted Gundersen,
   Richard Heusdens, Qiongxiu Li, "When Is Distributed Nonlinear Aggregation Private? Optimality
   and Information-Theoretical Bounds", arXiv:2601.13001 (v1), https://arxiv.org/abs/2601.13001.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Information-Theoretic Ideal-World Leakage Bounds for Distributed Nonlinear Aggregation

This module formalizes Section III and Appendices A and B of Yu, Gundersen, Heusdens, and Li
(`arXiv:2601.13001v1`), establishing fundamental information-theoretic lower bounds on individual
privacy leakage for exact distributed maximum consensus and exact distributed median consensus
under a joint passive (honest-but-curious) and global eavesdropping adversary.

## Main declarations

* `Papers.«arxiv-2601.13001».DistributedProtocol`: synchronous $T$-round Borel-measurable
  message-passing protocols on an undirected finite graph `G : SimpleGraph V`.
* `Papers.«arxiv-2601.13001».incomingRound`, `Papers.«arxiv-2601.13001».incomingRound_apply`,
  `Papers.«arxiv-2601.13001».incoming`, `Papers.«arxiv-2601.13001».incoming_apply`,
  `Papers.«arxiv-2601.13001».transcript`, `Papers.«arxiv-2601.13001».transcript_apply`,
  `Papers.«arxiv-2601.13001».finalOutput`, `Papers.«arxiv-2601.13001».finalOutput_def`,
  `Papers.«arxiv-2601.13001».adversaryObs`, `Papers.«arxiv-2601.13001».adversaryObs_def`,
  `Papers.«arxiv-2601.13001».corruptOutput`,
  `Papers.«arxiv-2601.13001».corruptOutput_adversaryObs`: global transcript generation, node
  terminal outputs, and the joint passive-corruption and eavesdropping observation model.
* `Papers.«arxiv-2601.13001».measurable_transcript`,
  `Papers.«arxiv-2601.13001».measurable_finalOutput`,
  `Papers.«arxiv-2601.13001».measurable_adversaryObs`,
  `Papers.«arxiv-2601.13001».measurable_corruptOutput`: Borel measurability of protocol
  executions and adversarial views.
* `Papers.«arxiv-2601.13001».transcript_update_of_consistent`,
  `Papers.«arxiv-2601.13001».finalOutput_update_of_consistent`,
  `Papers.«arxiv-2601.13001».consistent_splicing`: single-node consistency and transcript splicing
  invariance.
* `Papers.«arxiv-2601.13001».nodeMax`, `Papers.«arxiv-2601.13001».nodeMax_def`,
  `Papers.«arxiv-2601.13001».UniqueMaximizer`, `Papers.«arxiv-2601.13001».uniqueMaximizer_def`,
  `Papers.«arxiv-2601.13001».PairwiseDistinct`, `Papers.«arxiv-2601.13001».pairwiseDistinct_def`,
  `Papers.«arxiv-2601.13001».PairwiseDistinct.uniqueMaximizer`,
  `Papers.«arxiv-2601.13001».floodingMaxProtocol`,
  `Papers.«arxiv-2601.13001».finalOutput_floodingMaxProtocol`: exact maximum consensus and
  finite-time flooding instantiation on any connected graph.
* `Papers.«arxiv-2601.13001».isMax_eq_of_adversaryObs_eq`,
  `Papers.«arxiv-2601.13001».exists_measurable_isMax_estimator`,
  `Papers.«arxiv-2601.13001».max_consensus_unavoidable_leakage`: maximizer-indicator invariance,
  Lusin Borel estimator extraction on standard Borel message/randomness spaces, and the
  unavoidable leakage lower bound for maximum consensus.
* `Papers.«arxiv-2601.13001».nodeMedian`, `Papers.«arxiv-2601.13001».nodeMedian_def`,
  `Papers.«arxiv-2601.13001».nodeMedian_comp_equiv`,
  `Papers.«arxiv-2601.13001».floodingMedProtocol`,
  `Papers.«arxiv-2601.13001».finalOutput_floodingMedProtocol`: permutation-invariant central sample
  median and finite-time flooding median consensus on any connected graph.
* `Papers.«arxiv-2601.13001».median_order_eq_of_adversaryObs_eq`,
  `Papers.«arxiv-2601.13001».exists_measurable_median_order_estimator`,
  `Papers.«arxiv-2601.13001».median_consensus_unavoidable_leakage`: above/below/equal median
  order-indicator invariance for both odd and even network sizes, Lusin Borel estimator extraction,
  and the unavoidable leakage lower bound for median consensus.

## Source correspondence

From `main_with_app.tex` (`arXiv:2601.13001v1`):

* `\label{subsec.adv}`, `\label{ss.eval}` (Section II-B/C): `adversaryObs`, `corruptOutput`.
* `\label{subsec.ideal.max}`, `\label{prop:max_leak}`, eq. (7), and `\label{app:proofs_max}`
  (Section III-C & Appendix A): `DistributedProtocol`, `transcript`, `finalOutput`,
  `consistent_splicing`, `isMax_eq_of_adversaryObs_eq`, `exists_measurable_isMax_estimator`,
  `max_consensus_unavoidable_leakage`.
* `\label{subsec.ideal.med}`, `\label{prop:med_leak}`, eq. (8), and `\label{app:proofs_med}`
  (Section III-D & Appendix B): `nodeMedian`, `median_order_eq_of_adversaryObs_eq`,
  `exists_measurable_median_order_estimator`, `median_consensus_unavoidable_leakage`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2601_13001

section ProtocolModel

/-- A synchronous `T`-round distributed message-passing protocol on an undirected graph `G`
with real local inputs, local randomness types `Rand i`, and message space `Msg`. At each round
`t : Fin (T + 1)`, node `i` computes outgoing neighbor messages measurably from its input,
randomness, and incoming neighbor messages from rounds `τ < t`; at termination, node `i`
computes its real-valued output measurably from its input, randomness, and all incoming messages
across rounds `t : Fin (T + 1)`. -/
structure DistributedProtocol (V : Type*) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Msg : Type*) [MeasurableSpace Msg] (Rand : V → Type*)
    [∀ i, MeasurableSpace (Rand i)] (T : ℕ) where
  /-- Outgoing neighbor messages generated by node `i` at round `t`. -/
  sendMsg : (t : Fin (T + 1)) → (i : V) → ℝ → Rand i →
    (∀ _ : Fin t, G.neighborFinset i → Msg) → (G.neighborFinset i → Msg)
  /-- Terminal real-valued output computed by node `i` after all rounds complete. -/
  output : (i : V) → ℝ → Rand i → (∀ _ : Fin (T + 1), G.neighborFinset i → Msg) → ℝ
  /-- Joint Borel measurability of `sendMsg` at every round and node. -/
  measurable_sendMsg : ∀ (t : Fin (T + 1)) (i : V),
    Measurable fun p : ℝ × Rand i × (∀ _ : Fin t, G.neighborFinset i → Msg) ↦
      sendMsg t i p.1 p.2.1 p.2.2
  /-- Joint Borel measurability of `output` at every node. -/
  measurable_output : ∀ (i : V),
    Measurable fun p : ℝ × Rand i × (∀ _ : Fin (T + 1), G.neighborFinset i → Msg) ↦
      output i p.1 p.2.1 p.2.2

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {Msg : Type*} {T : ℕ}

/-- Incoming messages received by node `i` at round `t` from all adjacent nodes in `tr`. -/
@[expose] def incomingRound (tr : Fin (T + 1) → ∀ u : V, G.neighborFinset u → Msg)
    (i : V) (t : Fin (T + 1)) : G.neighborFinset i → Msg :=
  fun j ↦ tr t j.1
    ⟨i, (G.mem_neighborFinset j.1 i).mpr ((G.mem_neighborFinset i j.1).mp j.2).symm⟩

/-- Evaluation of `incomingRound` at neighbor `j`. -/
@[simp] theorem incomingRound_apply (tr : Fin (T + 1) → ∀ u : V, G.neighborFinset u → Msg)
    (i : V) (t : Fin (T + 1)) (j : G.neighborFinset i) :
    incomingRound tr i t j = tr t j.1
      ⟨i, (G.mem_neighborFinset j.1 i).mpr ((G.mem_neighborFinset i j.1).mp j.2).symm⟩ := (rfl)

/-- Incoming messages received by node `i` prior to round `t` from a transcript `tr`. -/
@[expose] def incoming (tr : Fin (T + 1) → ∀ u : V, G.neighborFinset u → Msg)
    (i : V) (t : Fin (T + 1)) : ∀ _ : Fin t, G.neighborFinset i → Msg :=
  fun τ ↦ incomingRound tr i ⟨τ.1, Nat.lt_trans τ.2 t.2⟩

/-- Evaluation of `incoming` at prior round `τ` and neighbor `j`. -/
@[simp] theorem incoming_apply (tr : Fin (T + 1) → ∀ u : V, G.neighborFinset u → Msg)
    (i : V) (t : Fin (T + 1)) (τ : Fin t) (j : G.neighborFinset i) :
    incoming tr i t τ j = incomingRound tr i ⟨τ.1, Nat.lt_trans τ.2 t.2⟩ j := (rfl)

variable [MeasurableSpace Msg] {Rand : V → Type*} [∀ i, MeasurableSpace (Rand i)]

private noncomputable def transcriptAux (P : DistributedProtocol V G Msg Rand T)
    (s : V → ℝ) (r : ∀ i, Rand i) :
    ∀ t : ℕ, t < T + 1 → ∀ i : V, G.neighborFinset i → Msg :=
  WellFounded.fix Nat.lt_wfRel.wf fun k ih hk i ↦
    P.sendMsg ⟨k, hk⟩ i (s i) (r i) fun τ j ↦
      ih τ.1 τ.2 (Nat.lt_trans τ.2 hk) j.1
        ⟨i, (G.mem_neighborFinset j.1 i).mpr ((G.mem_neighborFinset i j.1).mp j.2).symm⟩

private lemma transcriptAux_eq (P : DistributedProtocol V G Msg Rand T)
    (s : V → ℝ) (r : ∀ i, Rand i) (t : ℕ) (ht : t < T + 1) :
    transcriptAux P s r t ht = fun i ↦
      P.sendMsg ⟨t, ht⟩ i (s i) (r i) fun τ j ↦
        transcriptAux P s r τ.1 (Nat.lt_trans τ.2 ht) j.1
          ⟨i, (G.mem_neighborFinset j.1 i).mpr ((G.mem_neighborFinset i j.1).mp j.2).symm⟩ := by
  rw [transcriptAux, WellFounded.fix_eq]

/-- The global message transcript generated by protocol `P` on node inputs `s` and local
randomness `r`. -/
noncomputable def transcript (P : DistributedProtocol V G Msg Rand T)
    (s : V → ℝ) (r : ∀ i, Rand i) (t : Fin (T + 1)) :
    ∀ i : V, G.neighborFinset i → Msg :=
  transcriptAux P s r t.1 t.2

/-- Round-by-round unfolding equation for `transcript`. -/
theorem transcript_apply (P : DistributedProtocol V G Msg Rand T)
    (s : V → ℝ) (r : ∀ i, Rand i) (t : Fin (T + 1)) (i : V) :
    transcript P s r t i =
      P.sendMsg t i (s i) (r i) (incoming (transcript P s r) i t) := by
  change transcriptAux P s r t.1 t.2 i = _
  rw [transcriptAux_eq]; rfl

/-- The terminal real-valued output computed by node `i` under protocol `P` on inputs `s` and
local randomness `r`. -/
noncomputable def finalOutput (P : DistributedProtocol V G Msg Rand T)
    (s : V → ℝ) (r : ∀ i, Rand i) (i : V) : ℝ :=
  P.output i (s i) (r i) (incomingRound (transcript P s r) i)

/-- Definitional unfolding of `finalOutput`. -/
theorem finalOutput_def (P : DistributedProtocol V G Msg Rand T)
    (s : V → ℝ) (r : ∀ i, Rand i) (i : V) :
    finalOutput P s r i = P.output i (s i) (r i) (incomingRound (transcript P s r) i) := (rfl)

/-- The adversary's combined observation under passive corruption of `V_c` and global channel
eavesdropping: corrupted inputs, corrupted randomness, and the full message transcript. -/
noncomputable def adversaryObs (P : DistributedProtocol V G Msg Rand T) (V_c : Finset V)
    (s : V → ℝ) (r : ∀ i, Rand i) :
    (V_c → ℝ) × (∀ i : V_c, Rand i.1) × (Fin (T + 1) → ∀ i : V, G.neighborFinset i → Msg) :=
  (fun j : V_c ↦ s j.1, fun j : V_c ↦ r j.1, transcript P s r)

/-- Definitional unfolding of `adversaryObs`. -/
theorem adversaryObs_def (P : DistributedProtocol V G Msg Rand T) (V_c : Finset V)
    (s : V → ℝ) (r : ∀ i, Rand i) :
    adversaryObs P V_c s r = (fun j : V_c ↦ s j.1, fun j : V_c ↦ r j.1, transcript P s r) := (rfl)

/-- Deterministic reconstruction of the terminal output of a corrupted node `j₀ : V_c` from the
adversary's observation. -/
noncomputable def corruptOutput (P : DistributedProtocol V G Msg Rand T) (V_c : Finset V)
    (j₀ : V_c)
    (obs : (V_c → ℝ) × (∀ i : V_c, Rand i.1) ×
      (Fin (T + 1) → ∀ i : V, G.neighborFinset i → Msg)) : ℝ :=
  P.output j₀.1 (obs.1 j₀) (obs.2.1 j₀) (incomingRound obs.2.2 j₀.1)

/-- Applying `corruptOutput P V_c j₀` to `adversaryObs P V_c s r` recovers `finalOutput P s r j₀.1`.
-/
@[simp]
theorem corruptOutput_adversaryObs (P : DistributedProtocol V G Msg Rand T) (V_c : Finset V)
    (j₀ : V_c) (s : V → ℝ) (r : ∀ i, Rand i) :
    corruptOutput P V_c j₀ (adversaryObs P V_c s r) = finalOutput P s r j₀.1 := (rfl)

private lemma measurable_transcript_step (P : DistributedProtocol V G Msg Rand T) :
    ∀ k : ℕ, ∀ hk : k < T + 1,
      Measurable fun p : (V → ℝ) × (∀ i, Rand i) ↦ transcript P p.1 p.2 ⟨k, hk⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have heq : (fun p : (V → ℝ) × (∀ i, Rand i) ↦ transcript P p.1 p.2 ⟨k, hk⟩ i) =
        fun p : (V → ℝ) × (∀ i, Rand i) ↦
          P.sendMsg ⟨k, hk⟩ i (p.1 i) (p.2 i) (incoming (transcript P p.1 p.2) i ⟨k, hk⟩) :=
      funext fun p ↦ transcript_apply P p.1 p.2 ⟨k, hk⟩ i
    rw [heq]
    have hs : Measurable fun p : (V → ℝ) × (∀ i, Rand i) ↦ p.1 i :=
      (measurable_pi_apply i).comp measurable_fst
    have hr : Measurable fun p : (V → ℝ) × (∀ i, Rand i) ↦ p.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    have hin : Measurable fun p : (V → ℝ) × (∀ i, Rand i) ↦
        incoming (transcript P p.1 p.2) i ⟨k, hk⟩ := by
      refine measurable_pi_iff.mpr fun τ ↦ measurable_pi_iff.mpr fun j ↦ ?_
      have hτ : Measurable fun p : (V → ℝ) × (∀ i, Rand i) ↦
          transcript P p.1 p.2 ⟨τ.1, Nat.lt_trans τ.2 hk⟩ :=
        ih τ.1 τ.2 (Nat.lt_trans τ.2 hk)
      let idx : G.neighborFinset j.1 :=
        ⟨i, (G.mem_neighborFinset j.1 i).mpr ((G.mem_neighborFinset i j.1).mp j.2).symm⟩
      exact (measurable_pi_apply idx).comp ((measurable_pi_apply j.1).comp hτ)
    exact (P.measurable_sendMsg ⟨k, hk⟩ i).comp (hs.prodMk (hr.prodMk hin))

/-- The global transcript of `P` is Borel measurable in the joint input and randomness `(s, r)`. -/
@[fun_prop]
theorem measurable_transcript (P : DistributedProtocol V G Msg Rand T) :
    Measurable fun p : (V → ℝ) × (∀ i, Rand i) ↦ transcript P p.1 p.2 :=
  measurable_pi_iff.mpr fun t ↦ measurable_transcript_step P t.1 t.2

/-- Each node's terminal output under `P` is Borel measurable in `(s, r)`. -/
@[fun_prop]
theorem measurable_finalOutput (P : DistributedProtocol V G Msg Rand T) (i : V) :
    Measurable fun p : (V → ℝ) × (∀ i, Rand i) ↦ finalOutput P p.1 p.2 i := by
  have hs : Measurable fun p : (V → ℝ) × (∀ i, Rand i) ↦ p.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have hr : Measurable fun p : (V → ℝ) × (∀ i, Rand i) ↦ p.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  have hin : Measurable fun p : (V → ℝ) × (∀ i, Rand i) ↦
      incomingRound (transcript P p.1 p.2) i := by
    refine measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ ?_
    let idx : G.neighborFinset j.1 :=
      ⟨i, (G.mem_neighborFinset j.1 i).mpr ((G.mem_neighborFinset i j.1).mp j.2).symm⟩
    exact (measurable_pi_apply idx).comp ((measurable_pi_apply j.1).comp
      ((measurable_pi_apply t).comp (measurable_transcript P)))
  exact (P.measurable_output i).comp (hs.prodMk (hr.prodMk hin))

/-- The adversary's total observation is Borel measurable in `(s, r)`. -/
@[fun_prop]
theorem measurable_adversaryObs (P : DistributedProtocol V G Msg Rand T) (V_c : Finset V) :
    Measurable fun p : (V → ℝ) × (∀ i, Rand i) ↦ adversaryObs P V_c p.1 p.2 := by
  have hs : Measurable fun p : (V → ℝ) × (∀ i, Rand i) ↦ fun j : V_c ↦ p.1 j.1 :=
    measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.1).comp measurable_fst
  have hr : Measurable fun p : (V → ℝ) × (∀ i, Rand i) ↦ fun j : V_c ↦ p.2 j.1 :=
    measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.1).comp measurable_snd
  exact hs.prodMk (hr.prodMk (measurable_transcript P))

/-- The corrupted-node output reconstruction `corruptOutput P V_c j₀` is Borel measurable on the
adversary's observation space. -/
@[fun_prop]
theorem measurable_corruptOutput (P : DistributedProtocol V G Msg Rand T) (V_c : Finset V)
    (j₀ : V_c) :
    Measurable (corruptOutput P V_c j₀) := by
  let Obs := (V_c → ℝ) × (∀ i : V_c, Rand i.1) ×
    (Fin (T + 1) → ∀ i : V, G.neighborFinset i → Msg)
  have hs : Measurable fun obs : Obs ↦ obs.1 j₀ :=
    (measurable_pi_apply j₀).comp measurable_fst
  have hr : Measurable fun obs : Obs ↦ obs.2.1 j₀ :=
    (measurable_pi_apply j₀).comp (measurable_fst.comp measurable_snd)
  have hin : Measurable fun obs : Obs ↦ incomingRound obs.2.2 j₀.1 := by
    refine measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ ?_
    let idx : G.neighborFinset j.1 :=
      ⟨j₀.1, (G.mem_neighborFinset j.1 j₀.1).mpr
        ((G.mem_neighborFinset j₀.1 j.1).mp j.2).symm⟩
    exact (measurable_pi_apply idx).comp ((measurable_pi_apply j.1).comp
      ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)))
  exact (P.measurable_output j₀.1).comp (hs.prodMk (hr.prodMk hin))

private lemma transcript_update_step [DecidableEq V]
    (P : DistributedProtocol V G Msg Rand T)
    {s : V → ℝ} {r : ∀ i, Rand i} {k : V} {s'_k : ℝ} {r'_k : Rand k}
    (hcons : ∀ t : Fin (T + 1),
      P.sendMsg t k s'_k r'_k (incoming (transcript P s r) k t) = transcript P s r t k) :
    ∀ m : ℕ, ∀ hm : m < T + 1,
      transcript P (Function.update s k s'_k) (Function.update r k r'_k) ⟨m, hm⟩ =
        transcript P s r ⟨m, hm⟩ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    funext i
    rw [transcript_apply]
    have hin : incoming (transcript P (Function.update s k s'_k) (Function.update r k r'_k))
        i ⟨m, hm⟩ = incoming (transcript P s r) i ⟨m, hm⟩ := by
      funext τ j
      exact congrFun (congrFun (ih τ.1 τ.2 (Nat.lt_trans τ.2 hm)) j.1) _
    rw [hin]
    by_cases hik : i = k
    · subst hik
      simp only [Function.update_self]
      exact hcons ⟨m, hm⟩
    · simp only [Function.update_of_ne hik]
      rw [← transcript_apply]

/-- **Transcript splicing invariance**: if replacing node `k`'s input and randomness with
`(s'_k, r'_k)` reproduces node `k`'s outgoing messages against the incoming transcript of `(s, r)`,
then the entire global transcript is unchanged. -/
theorem transcript_update_of_consistent [DecidableEq V]
    (P : DistributedProtocol V G Msg Rand T)
    {s : V → ℝ} {r : ∀ i, Rand i} {k : V} {s'_k : ℝ} {r'_k : Rand k}
    (hcons : ∀ t : Fin (T + 1),
      P.sendMsg t k s'_k r'_k (incoming (transcript P s r) k t) = transcript P s r t k) :
    transcript P (Function.update s k s'_k) (Function.update r k r'_k) = transcript P s r := by
  funext t
  exact transcript_update_step P hcons t.1 t.2

/-- **Terminal output invariance under consistent splicing**: under the consistency hypothesis of
`transcript_update_of_consistent`, every node `j ≠ k` produces the exact same terminal output. -/
theorem finalOutput_update_of_consistent [DecidableEq V]
    (P : DistributedProtocol V G Msg Rand T)
    {s : V → ℝ} {r : ∀ i, Rand i} {k : V} {s'_k : ℝ} {r'_k : Rand k}
    (hcons : ∀ t : Fin (T + 1),
      P.sendMsg t k s'_k r'_k (incoming (transcript P s r) k t) = transcript P s r t k)
    {j : V} (hjk : j ≠ k) :
    finalOutput P (Function.update s k s'_k) (Function.update r k r'_k) j =
      finalOutput P s r j := by
  rw [finalOutput_def, finalOutput_def, transcript_update_of_consistent P hcons,
    Function.update_of_ne hjk, Function.update_of_ne hjk]

/-- Combined consistency and splicing theorem for the transcript and all nodes `j ≠ k`. -/
theorem consistent_splicing [DecidableEq V]
    (P : DistributedProtocol V G Msg Rand T)
    {s : V → ℝ} {r : ∀ i, Rand i} {k : V} {s'_k : ℝ} {r'_k : Rand k}
    (hcons : ∀ t : Fin (T + 1),
      P.sendMsg t k s'_k r'_k (incoming (transcript P s r) k t) = transcript P s r t k) :
    transcript P (Function.update s k s'_k) (Function.update r k r'_k) = transcript P s r ∧
      ∀ j : V, j ≠ k →
        finalOutput P (Function.update s k s'_k) (Function.update r k r'_k) j =
          finalOutput P s r j :=
  ⟨transcript_update_of_consistent P hcons,
   fun _ hjk ↦ finalOutput_update_of_consistent P hcons hjk⟩

private lemma eq_or_spliced_agg_eq_of_adversaryObs_eq [DecidableEq V]
    (P : DistributedProtocol V G Msg Rand T) (f : (V → ℝ) → ℝ)
    (hcomp : ∀ (x : V → ℝ) (rx : ∀ i, Rand i) (i : V), finalOutput P x rx i = f x)
    {V_c : Finset V} (hVc : V_c.Nonempty)
    {s s' : V → ℝ} {r r' : ∀ i, Rand i}
    (hobs : adversaryObs P V_c s r = adversaryObs P V_c s' r') (k : V) :
    f s = f s' ∧ (s k = s' k ∨ f (Function.update s k (s' k)) = f s) := by
  obtain ⟨c, hc⟩ := hVc
  have hs_Vc : s c = s' c := congrFun (congrArg Prod.fst hobs) ⟨c, hc⟩
  have hr_Vc : r c = r' c := congrFun (congrArg (fun x ↦ x.2.1) hobs) ⟨c, hc⟩
  have htr : transcript P s r = transcript P s' r' := congrArg (fun x ↦ x.2.2) hobs
  have hagg : f s = f s' := by
    rw [← hcomp s r c, ← hcomp s' r' c, finalOutput_def, finalOutput_def, hs_Vc, hr_Vc, htr]
  refine ⟨hagg, ?_⟩
  by_cases hkc : k ∈ V_c
  · exact Or.inl (congrFun (congrArg Prod.fst hobs) ⟨k, hkc⟩)
  · right
    have hck : c ≠ k := fun h ↦ hkc (h ▸ hc)
    have hcons : ∀ t : Fin (T + 1),
        P.sendMsg t k (s' k) (r' k) (incoming (transcript P s r) k t) = transcript P s r t k := by
      intro t
      rw [htr, ← transcript_apply P s' r' t k]
    have hout := finalOutput_update_of_consistent P hcons hck
    rwa [hcomp, hcomp] at hout

private lemma unavoidable_leakage_of_estimator
    (P : DistributedProtocol V G Msg Rand T)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (agg : (V → ℝ) → α) (side : (V → ℝ) → β) (Good : (V → ℝ) → Prop)
    (V_c : Finset V)
    (hagg_obs : ∃ g_agg : (V_c → ℝ) × (∀ i : V_c, Rand i.1) ×
        (Fin (T + 1) → ∀ i : V, G.neighborFinset i → Msg) → α,
      Measurable g_agg ∧ ∀ (s : V → ℝ) (r : ∀ i, Rand i),
        g_agg (adversaryObs P V_c s r) = agg s)
    (hside_obs : ∃ g_side : (V_c → ℝ) × (∀ i : V_c, Rand i.1) ×
        (Fin (T + 1) → ∀ i : V, G.neighborFinset i → Msg) → β,
      Measurable g_side ∧ ∀ (s : V → ℝ) (r : ∀ i, Rand i),
        Good s → g_side (adversaryObs P V_c s r) = side s)
    {Ω : Type*} [MeasurableSpace Ω] (P_prob : Measure Ω) [IsProbabilityMeasure P_prob]
    {S : Ω → V → ℝ} (hS : Measurable S) {R : Ω → ∀ i, Rand i} (hR : Measurable R)
    (hae : ∀ᵐ ω ∂P_prob, Good (S ω)) (i : V) :
    mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ (agg (S ω), (fun j : V_c ↦ S ω j.1), side (S ω))) P_prob ≤
      mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ adversaryObs P V_c (S ω) (R ω)) P_prob := by
  obtain ⟨g_agg, hg_agg_meas, hg_agg_eq⟩ := hagg_obs
  obtain ⟨g_side, hg_side_meas, hg_side_eq⟩ := hside_obs
  let Obs := (V_c → ℝ) × (∀ i : V_c, Rand i.1) ×
    (Fin (T + 1) → ∀ i : V, G.neighborFinset i → Msg)
  let g : Obs → α × (V_c → ℝ) × β := fun obs ↦ (g_agg obs, obs.1, g_side obs)
  have hg : Measurable g := hg_agg_meas.prodMk (measurable_fst.prodMk hg_side_meas)
  have hX : Measurable fun ω ↦ S ω i := (measurable_pi_apply i).comp hS
  have hY : Measurable fun ω ↦ adversaryObs P V_c (S ω) (R ω) :=
    (measurable_adversaryObs P V_c).comp (hS.prodMk hR)
  have hae_eq : (fun ω ↦ ((id ∘ fun ω ↦ S ω i) ω,
      (g ∘ fun ω ↦ adversaryObs P V_c (S ω) (R ω)) ω)) =ᵐ[P_prob]
      fun ω ↦ (S ω i, (agg (S ω), (fun j : V_c ↦ S ω j.1), side (S ω))) := by
    filter_upwards [hae] with ω hω
    dsimp only [Function.comp_apply, id_eq, g]
    rw [hg_agg_eq, hg_side_eq _ _ hω]
    rfl
  have hmap : P_prob.map (fun ω ↦ (S ω i, (agg (S ω), (fun j : V_c ↦ S ω j.1), side (S ω)))) =
      P_prob.map (fun ω ↦ ((id ∘ fun ω ↦ S ω i) ω,
        (g ∘ fun ω ↦ adversaryObs P V_c (S ω) (R ω)) ω)) :=
    (Measure.map_congr hae_eq).symm
  rw [mutualInfoRV_def, hmap, ← mutualInfoRV_def]
  exact mutualInfoRV_comp_le hX.aemeasurable hY.aemeasurable measurable_id hg

end ProtocolModel

section GraphHelpers

private lemma dist_lt_card_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (u v : V) :
    G.dist u v < Fintype.card V := by
  classical
  obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist u v
  rw [← hlen]
  have hcard : p.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hp.support_nodup, p.length_support] at hcard
  omega

private lemma exists_adj_closer_of_dist_le {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {v i : V} {k : ℕ} (hvi : v ≠ i) (hdist : G.dist v i ≤ k + 1) :
    ∃ w : V, G.Adj i w ∧ G.dist v w ≤ k := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v i
  generalize hq_def : p.reverse = q
  have hq_len : q.length ≤ k + 1 := by
    rw [← hq_def, SimpleGraph.Walk.length_reverse, hp]
    exact hdist
  cases q with
  | nil => exact absurd rfl hvi
  | @cons _ w _ hadj q' =>
    rw [SimpleGraph.Walk.length_cons] at hq_len
    refine ⟨w, hadj, ?_⟩
    rw [SimpleGraph.dist_comm]
    exact le_trans (SimpleGraph.dist_le q') (by omega)

private lemma exists_adj_with_dist_le_card {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) (v j : V) :
    ∃ w : V, G.Adj j w ∧ G.dist v w ≤ Fintype.card V := by
  obtain ⟨u, huj⟩ := exists_ne j
  obtain ⟨w, hw⟩ := (hconn j u).nonempty_neighborSet_left huj.symm
  exact ⟨w, hw, le_of_lt (dist_lt_card_of_connected hconn v w)⟩

end GraphHelpers

section MaximumConsensus

/-- The property that an input vector `s : V → ℝ` has pairwise distinct coordinates. -/
@[expose] def PairwiseDistinct {V : Type*} (s : V → ℝ) : Prop := Function.Injective s

/-- Definitional unfolding of `PairwiseDistinct`. -/
theorem pairwiseDistinct_def {V : Type*} (s : V → ℝ) :
    PairwiseDistinct s ↔ Function.Injective s := Iff.rfl

/-- The global maximum `s_{\max} = \max_{j \in V} s_j` of a finite nonempty real input vector. -/
noncomputable def nodeMax {V : Type*} [Fintype V] [Nonempty V] (s : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty s

/-- Definitional unfolding of `nodeMax`. -/
theorem nodeMax_def {V : Type*} [Fintype V] [Nonempty V] (s : V → ℝ) :
    nodeMax s = Finset.univ.sup' Finset.univ_nonempty s := (rfl)

/-- Predicate asserting that `s : V → ℝ` attains its global maximum at a unique node. -/
@[expose] def UniqueMaximizer {V : Type*} [Fintype V] [Nonempty V] (s : V → ℝ) : Prop :=
  ∃! j : V, s j = nodeMax s

/-- Definitional unfolding of `UniqueMaximizer`. -/
theorem uniqueMaximizer_def {V : Type*} [Fintype V] [Nonempty V] (s : V → ℝ) :
    UniqueMaximizer s ↔ ∃! j : V, s j = nodeMax s := Iff.rfl

/-- Any pairwise distinct input vector on a finite nonempty vertex set has a unique maximizer. -/
theorem PairwiseDistinct.uniqueMaximizer {V : Type*} [Fintype V] [Nonempty V] {s : V → ℝ}
    (hs : PairwiseDistinct s) : UniqueMaximizer s :=
  let ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty s
  ⟨j, hj.symm, fun _ hj' ↦ hs (hj'.trans hj)⟩

private lemma measurable_nodeMax {V : Type*} [Fintype V] [Nonempty V] :
    Measurable (nodeMax : (V → ℝ) → ℝ) := by
  have heq : (nodeMax : (V → ℝ) → ℝ) =
      Finset.sup' (Finset.univ : Finset V) Finset.univ_nonempty fun i (s : V → ℝ) ↦ s i := by
    funext s
    rw [nodeMax_def, Finset.sup'_apply]
  rw [heq]
  exact Finset.measurable_sup' (s := (Finset.univ : Finset V)) Finset.univ_nonempty
    (f := fun i (s : V → ℝ) ↦ s i) fun i _ ↦ measurable_pi_apply i

section FloodingMax

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def floodingMaxVal {t : ℕ} (i : V) (s_i : ℝ)
    (hist : ∀ _ : Fin t, G.neighborFinset i → ℝ) :
    Option (Fin t × G.neighborFinset i) → ℝ
  | none => s_i
  | some p => hist p.1 p.2

private noncomputable def floodingMaxState {t : ℕ} (i : V) (s_i : ℝ)
    (hist : ∀ _ : Fin t, G.neighborFinset i → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (floodingMaxVal G i s_i hist)

private lemma le_floodingMaxState {t : ℕ} (i : V) (s_i : ℝ)
    (hist : ∀ _ : Fin t, G.neighborFinset i → ℝ) (o : Option (Fin t × G.neighborFinset i)) :
    floodingMaxVal G i s_i hist o ≤ floodingMaxState G i s_i hist :=
  Finset.le_sup' (floodingMaxVal G i s_i hist) (Finset.mem_univ o)

private lemma measurable_floodingMaxState (t : ℕ) (i : V) :
    Measurable fun p : ℝ × (∀ _ : Fin t, G.neighborFinset i → ℝ) ↦
      floodingMaxState G i p.1 p.2 := by
  let s₀ : Finset (Option (Fin t × G.neighborFinset i)) := Finset.univ
  have heq : (fun p : ℝ × (∀ _ : Fin t, G.neighborFinset i → ℝ) ↦
        floodingMaxState G i p.1 p.2) =
      Finset.sup' s₀ Finset.univ_nonempty fun o p ↦ floodingMaxVal G i p.1 p.2 o := by
    funext p
    rw [floodingMaxState, Finset.sup'_apply]
  rw [heq]
  refine Finset.measurable_sup' (s := s₀) Finset.univ_nonempty
    (f := fun o (p : ℝ × (∀ _ : Fin t, G.neighborFinset i → ℝ)) ↦ floodingMaxVal G i p.1 p.2 o)
    fun o _ ↦ ?_
  cases o with
  | none => exact measurable_fst
  | some idx =>
    exact (measurable_pi_apply idx.2).comp ((measurable_pi_apply idx.1).comp measurable_snd)

/-- Finite-time flooding maximum consensus protocol in `Fintype.card V` rounds: at each round,
every node updates its running maximum with all neighbor messages received so far and broadcasts
that value to all neighbors. -/
noncomputable def floodingMaxProtocol :
    DistributedProtocol V G ℝ (fun _ : V ↦ Unit) (Fintype.card V) where
  sendMsg t i s_i _ hist _ := floodingMaxState G i s_i hist
  output i s_i _ fullHist := floodingMaxState G i s_i fullHist
  measurable_sendMsg t i := by
    refine measurable_pi_iff.mpr fun _ ↦ ?_
    exact (measurable_floodingMaxState G t.1 i).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  measurable_output i :=
    (measurable_floodingMaxState G (Fintype.card V + 1) i).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

private lemma floodingMaxProtocol_sendMsg {t : Fin (Fintype.card V + 1)} {i : V} {s_i : ℝ}
    {r_i : Unit} {hist : ∀ _ : Fin t, G.neighborFinset i → ℝ} {j : G.neighborFinset i} :
    (floodingMaxProtocol G).sendMsg t i s_i r_i hist j = floodingMaxState G i s_i hist := (rfl)

private lemma floodingMaxProtocol_output {i : V} {s_i : ℝ} {r_i : Unit}
    {fullHist : ∀ _ : Fin (Fintype.card V + 1), G.neighborFinset i → ℝ} :
    (floodingMaxProtocol G).output i s_i r_i fullHist = floodingMaxState G i s_i fullHist := (rfl)

private lemma floodingMax_le_nodeMax [Nonempty V] (s : V → ℝ) (r : ∀ _ : V, Unit) :
    ∀ k : ℕ, ∀ hk : k < Fintype.card V + 1, ∀ (i : V) (j : G.neighborFinset i),
      transcript (floodingMaxProtocol G) s r ⟨k, hk⟩ i j ≤ nodeMax s := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk i j
    rw [transcript_apply, floodingMaxProtocol_sendMsg]
    refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun o _ ↦ ?_
    cases o with
    | none => exact Finset.le_sup' s (Finset.mem_univ i)
    | some idx => exact ih idx.1.1 idx.1.2 (Nat.lt_trans idx.1.2 hk) idx.2.1 _

private lemma le_floodingMax_of_dist_le (hconn : G.Connected) (s : V → ℝ) (r : ∀ _ : V, Unit) :
    ∀ k : ℕ, ∀ hk : k < Fintype.card V + 1, ∀ (v i : V) (j : G.neighborFinset i),
      G.dist v i ≤ k → s v ≤ transcript (floodingMaxProtocol G) s r ⟨k, hk⟩ i j := by
  intro k
  induction k with
  | zero =>
    intro hk v i j hdist
    have hvi : v = i := (hconn v i).dist_eq_zero_iff.mp (Nat.le_zero.mp hdist)
    subst hvi
    rw [transcript_apply, floodingMaxProtocol_sendMsg]
    have hnone : s v = floodingMaxVal G v (s v)
        (incoming (transcript (floodingMaxProtocol G) s r) v ⟨0, hk⟩) none := (rfl)
    exact hnone.trans_le (le_floodingMaxState G v (s v) _ none)
  | succ k ih =>
    intro hk v i j hdist
    rw [transcript_apply, floodingMaxProtocol_sendMsg]
    by_cases hvi : v = i
    · subst hvi
      have hnone : s v = floodingMaxVal G v (s v)
          (incoming (transcript (floodingMaxProtocol G) s r) v ⟨k + 1, hk⟩) none := (rfl)
      exact hnone.trans_le (le_floodingMaxState G v (s v) _ none)
    · obtain ⟨w, hadj, hvw⟩ := exists_adj_closer_of_dist_le hconn hvi hdist
      have hw_mem : w ∈ G.neighborFinset i := (G.mem_neighborFinset i w).mpr hadj
      have hi_mem : i ∈ G.neighborFinset w := (G.mem_neighborFinset w i).mpr hadj.symm
      have hstep := ih (Nat.lt_of_succ_lt hk) v w ⟨i, hi_mem⟩ hvw
      have hsome : transcript (floodingMaxProtocol G) s r ⟨k, Nat.lt_of_succ_lt hk⟩ w ⟨i, hi_mem⟩ =
          floodingMaxVal G i (s i)
            (incoming (transcript (floodingMaxProtocol G) s r) i ⟨k + 1, hk⟩)
            (some ⟨⟨k, Nat.lt_succ_self k⟩, ⟨w, hw_mem⟩⟩) := (rfl)
      exact le_trans hstep (hsome.trans_le (le_floodingMaxState G i (s i) _ _))

/-- On any finite nonempty connected graph `G`, `floodingMaxProtocol G` computes the exact global
maximum `nodeMax s` at every node in `Fintype.card V` rounds. -/
theorem finalOutput_floodingMaxProtocol [Nonempty V] (hconn : G.Connected) (s : V → ℝ)
    (r : ∀ _ : V, Unit) (j : V) :
    finalOutput (floodingMaxProtocol G) s r j = nodeMax s := by
  refine le_antisymm ?_ ?_
  · rw [finalOutput_def, floodingMaxProtocol_output]
    refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun o _ ↦ ?_
    cases o with
    | none => exact Finset.le_sup' s (Finset.mem_univ j)
    | some idx => exact floodingMax_le_nodeMax G s r idx.1.1 idx.1.2 idx.2.1 _
  · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty s
    rw [nodeMax_def, hv, finalOutput_def, floodingMaxProtocol_output]
    rcases subsingleton_or_nontrivial V with hsub | hnontriv
    · have hvj : v = j := Subsingleton.elim v j
      subst hvj
      have hnone : s v = floodingMaxVal G v (s v)
          (incomingRound (transcript (floodingMaxProtocol G) s r) v) none := (rfl)
      exact hnone.trans_le (le_floodingMaxState G v (s v) _ none)
    · obtain ⟨w, hadj, hdist⟩ := exists_adj_with_dist_le_card hconn v j
      have hw_mem : w ∈ G.neighborFinset j := (G.mem_neighborFinset j w).mpr hadj
      have hj_mem : j ∈ G.neighborFinset w := (G.mem_neighborFinset w j).mpr hadj.symm
      have hstep := le_floodingMax_of_dist_le G hconn s r (Fintype.card V) (Nat.lt_succ_self _)
        v w ⟨j, hj_mem⟩ hdist
      have hsome : transcript (floodingMaxProtocol G) s r (Fin.last (Fintype.card V)) w
          ⟨j, hj_mem⟩ = floodingMaxVal G j (s j)
            (incomingRound (transcript (floodingMaxProtocol G) s r) j)
            (some ⟨Fin.last (Fintype.card V), ⟨w, hw_mem⟩⟩) := (rfl)
      exact le_trans hstep (hsome.trans_le (le_floodingMaxState G j (s j) _ _))

end FloodingMax

section EstimatorBase

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Msg : Type*} [MeasurableSpace Msg] {Rand : V → Type*} [∀ i, MeasurableSpace (Rand i)]
  {T : ℕ}

private lemma exists_measurable_bool_estimator
    (P : DistributedProtocol V G Msg Rand T) (V_c : Finset V)
    [StandardBorelSpace Msg] [∀ i, StandardBorelSpace (Rand i)]
    {Good Q : (V → ℝ) → Prop}
    (hGood : MeasurableSet {s : V → ℝ | Good s})
    (hQ : MeasurableSet {s : V → ℝ | Q s})
    (hinv : ∀ (s : V → ℝ) (r : ∀ i, Rand i) (s' : V → ℝ) (r' : ∀ i, Rand i),
      Good s → Good s' → adversaryObs P V_c s r = adversaryObs P V_c s' r' → (Q s ↔ Q s')) :
    ∃ f : (V_c → ℝ) × (∀ i : V_c, Rand i.1) ×
        (Fin (T + 1) → ∀ i : V, G.neighborFinset i → Msg) → Bool,
      Measurable f ∧ ∀ (s : V → ℝ) (r : ∀ i, Rand i), Good s →
        f (adversaryObs P V_c s r) = @decide (Q s) (Classical.propDecidable _) := by
  classical
  obtain ⟨τMsg, hBorelMsg, hPolishMsg⟩ := StandardBorelSpace.polish (α := Msg)
  choose τRand hBorelRand hPolishRand using fun i : V ↦ StandardBorelSpace.polish (α := Rand i)
  let instTopMsg : TopologicalSpace Msg := τMsg
  have instBorelMsg : BorelSpace Msg := hBorelMsg
  have instPolishMsg : PolishSpace Msg := hPolishMsg
  let instTopRand : ∀ i : V, TopologicalSpace (Rand i) := τRand
  have instBorelRand : ∀ i : V, BorelSpace (Rand i) := hBorelRand
  have instPolishRand : ∀ i : V, PolishSpace (Rand i) := hPolishRand
  let X := (V → ℝ) × (∀ i : V, Rand i)
  let Y := (V_c → ℝ) × (∀ i : V_c, Rand i.1) ×
    (Fin (T + 1) → ∀ i : V, G.neighborFinset i → Msg)
  let obs : X → Y := fun p ↦ adversaryObs P V_c p.1 p.2
  have hobs : Measurable obs := measurable_adversaryObs P V_c
  let A : Set X := {p : X | Good p.1 ∧ Q p.1}
  let B : Set X := {p : X | Good p.1 ∧ ¬ Q p.1}
  have hA : MeasurableSet A :=
    (hGood.preimage measurable_fst).inter (hQ.preimage measurable_fst)
  have hB : MeasurableSet B :=
    (hGood.preimage measurable_fst).inter (hQ.compl.preimage measurable_fst)
  have hdisj : Disjoint (obs '' A) (obs '' B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
    exact hq.2 ((hinv p.1 p.2 q.1 q.2 hp.1 hq.1 heq.symm).mp hp.2)
  obtain ⟨U, hAU, hBU, hU⟩ :=
    (hA.analyticSet_image hobs).measurablySeparable (hB.analyticSet_image hobs) hdisj
  refine ⟨fun y ↦ decide (y ∈ U), ?_, ?_⟩
  · have hfun : (fun y : Y ↦ decide (y ∈ U)) = fun y : Y ↦ if y ∈ U then true else false := by
      funext y
      by_cases hy : y ∈ U <;> simp [hy]
    rw [hfun]
    exact Measurable.ite hU measurable_const measurable_const
  · intro s r hgood
    by_cases hq : Q s
    · have hmem : obs (s, r) ∈ U := hAU ⟨(s, r), ⟨hgood, hq⟩, rfl⟩
      simp [obs, hmem, hq]
    · have hnot : obs (s, r) ∉ U :=
        Set.disjoint_left.mp hBU ⟨(s, r), ⟨hgood, hq⟩, rfl⟩
      simp [obs, hnot, hq]

end EstimatorBase

section Prop1

variable {V : Type*} [Fintype V] [Nonempty V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {Msg : Type*} [MeasurableSpace Msg] {Rand : V → Type*} [∀ i, MeasurableSpace (Rand i)]
  {T : ℕ}

private lemma isMax_imp_of_adversaryObs_eq
    (P : DistributedProtocol V G Msg Rand T)
    (hcomp : ∀ (x : V → ℝ) (rx : ∀ i, Rand i) (i : V), finalOutput P x rx i = nodeMax x)
    {V_c : Finset V} (hVc : V_c.Nonempty)
    {s s' : V → ℝ} {r r' : ∀ i, Rand i}
    (huniq : UniqueMaximizer s)
    (hobs : adversaryObs P V_c s r = adversaryObs P V_c s' r')
    {j : V} (hj : s j = nodeMax s) :
    s' j = nodeMax s' := by
  classical
  obtain ⟨hmax_eq, hsj | hout⟩ :=
    eq_or_spliced_agg_eq_of_adversaryObs_eq P nodeMax hcomp hVc hobs j
  · rw [← hsj, hj, hmax_eq]
  · by_contra hne
    have hlt : s' j < nodeMax s := by
      rw [hmax_eq]
      exact lt_of_le_of_ne (Finset.le_sup' s' (Finset.mem_univ j)) hne
    have hlt_all : ∀ u : V, Function.update s j (s' j) u < nodeMax s := by
      intro u
      by_cases huj : u = j
      · subst huj
        simpa using hlt
      · rw [Function.update_of_ne huj]
        refine lt_of_le_of_ne (Finset.le_sup' s (Finset.mem_univ u)) fun hu ↦ ?_
        exact huj (huniq.unique hu hj)
    have hsup_lt : nodeMax (Function.update s j (s' j)) < nodeMax s :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun u _ ↦ hlt_all u
    exact ne_of_lt hsup_lt hout

/-- **Maximizer-indicator splicing invariance**: if `P` computes `nodeMax` everywhere, `V_c` is
nonempty, `s` and `s'` each have a unique maximizer, and `adversaryObs P V_c s r` equals
`adversaryObs P V_c s' r'`, then `s` and `s'` attain their maximum at the exact same node. -/
theorem isMax_eq_of_adversaryObs_eq
    (P : DistributedProtocol V G Msg Rand T)
    (hcomp : ∀ (x : V → ℝ) (rx : ∀ i, Rand i) (i : V), finalOutput P x rx i = nodeMax x)
    {V_c : Finset V} (hVc : V_c.Nonempty)
    {s s' : V → ℝ} {r r' : ∀ i, Rand i}
    (huniq : UniqueMaximizer s) (huniq' : UniqueMaximizer s')
    (hobs : adversaryObs P V_c s r = adversaryObs P V_c s' r') (j : V) :
    s j = nodeMax s ↔ s' j = nodeMax s' :=
  ⟨isMax_imp_of_adversaryObs_eq P hcomp hVc huniq hobs,
   isMax_imp_of_adversaryObs_eq P hcomp hVc huniq' hobs.symm⟩

/-- **Borel estimator for maximizer membership**: when message and randomness spaces are standard
Borel and `P` computes `nodeMax` on all inputs, there exists a Borel-measurable function `est` of
`adversaryObs P V_c s r` that recovers `fun j : V ↦ decide (s j = nodeMax s)` for every `(s, r)`
with a unique maximizer. -/
theorem exists_measurable_isMax_estimator
    (P : DistributedProtocol V G Msg Rand T)
    (hcomp : ∀ (s : V → ℝ) (r : ∀ i, Rand i) (j : V), finalOutput P s r j = nodeMax s)
    (V_c : Finset V) (hVc : V_c.Nonempty)
    [StandardBorelSpace Msg] [∀ i, StandardBorelSpace (Rand i)] :
    ∃ est : (V_c → ℝ) × (∀ i : V_c, Rand i.1) ×
        (Fin (T + 1) → ∀ i : V, G.neighborFinset i → Msg) → (V → Bool),
      Measurable est ∧
        ∀ (s : V → ℝ) (r : ∀ i, Rand i), UniqueMaximizer s →
          est (adversaryObs P V_c s r) =
            fun j : V ↦ @decide (s j = nodeMax s) (Classical.propDecidable _) := by
  classical
  have hGood : MeasurableSet {s : V → ℝ | UniqueMaximizer s} := by
    have heq : {s : V → ℝ | UniqueMaximizer s} =
        ⋃ k : V, ({s : V → ℝ | s k = nodeMax s} ∩
          ⋂ k' : V, ⋂ (_ : k' ≠ k), {s : V → ℝ | s k' ≠ nodeMax s}) := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        UniqueMaximizer, ExistsUnique]
      constructor
      · rintro ⟨k, hk, huniq⟩; exact ⟨k, hk, fun k' hne heq' ↦ hne (huniq k' heq')⟩
      · rintro ⟨k, hk, hne⟩; exact ⟨k, hk, fun k' heq' ↦ by_contra fun hkk' ↦ hne k' hkk' heq'⟩
    rw [heq]
    refine MeasurableSet.iUnion fun k ↦
      (measurableSet_eq_fun (measurable_pi_apply k) measurable_nodeMax).inter
        (MeasurableSet.iInter fun k' ↦ MeasurableSet.iInter fun _ ↦
          (measurableSet_eq_fun (measurable_pi_apply k') measurable_nodeMax).compl)
  have hnode : ∀ j : V,
      ∃ fj : (V_c → ℝ) × (∀ i : V_c, Rand i.1) ×
          (Fin (T + 1) → ∀ i : V, G.neighborFinset i → Msg) → Bool,
        Measurable fj ∧ ∀ (s : V → ℝ) (r : ∀ i, Rand i), UniqueMaximizer s →
          fj (adversaryObs P V_c s r) =
            @decide (s j = nodeMax s) (Classical.propDecidable _) := fun j ↦
    exists_measurable_bool_estimator P V_c hGood
      (measurableSet_eq_fun (measurable_pi_apply j) measurable_nodeMax)
      fun s r s' r' hs hs' hobs ↦ isMax_eq_of_adversaryObs_eq P hcomp hVc hs hs' hobs j
  choose fj hfj_meas hfj_eq using hnode
  exact ⟨fun obs j ↦ fj j obs, measurable_pi_iff.mpr hfj_meas,
    fun s r hs ↦ funext fun j ↦ hfj_eq j s r hs⟩

/-- **Proposition 1 (Unavoidable leakage for maximum consensus)**: if a protocol `P` on standard
Borel message and randomness spaces computes `nodeMax` everywhere, `V_c` is nonempty, and
`S : Ω → V → ℝ` almost surely has a unique maximizer under probability measure `P_prob`, then
for every node `i : V` (in particular every honest node `i ∉ V_c`), the adversary's mutual
information leakage is at least the ideal-world benchmark including `nodeMax S`, `{S_j}_{j ∈ V_c}`,
and the maximizer membership indicators `{decide (S_j = nodeMax S)}_{j ∈ V}`. -/
theorem max_consensus_unavoidable_leakage
    (P : DistributedProtocol V G Msg Rand T)
    (hcomp : ∀ (s : V → ℝ) (r : ∀ i, Rand i) (j : V), finalOutput P s r j = nodeMax s)
    (V_c : Finset V) (hVc : V_c.Nonempty)
    [StandardBorelSpace Msg] [∀ i, StandardBorelSpace (Rand i)]
    {Ω : Type*} [MeasurableSpace Ω] (P_prob : Measure Ω) [IsProbabilityMeasure P_prob]
    {S : Ω → V → ℝ} (hS : Measurable S) {R : Ω → ∀ i, Rand i} (hR : Measurable R)
    (hae : ∀ᵐ ω ∂P_prob, UniqueMaximizer (S ω)) (i : V) :
    mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ (nodeMax (S ω), (fun j : V_c ↦ S ω j.1),
          (fun j : V ↦ @decide (S ω j = nodeMax (S ω)) (Classical.propDecidable _)))) P_prob ≤
      mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ adversaryObs P V_c (S ω) (R ω)) P_prob := by
  let c₀ : V_c := ⟨hVc.choose, hVc.choose_spec⟩
  exact unavoidable_leakage_of_estimator P nodeMax
    (fun s j ↦ @decide (s j = nodeMax s) (Classical.propDecidable _))
    UniqueMaximizer V_c
    ⟨corruptOutput P V_c c₀, measurable_corruptOutput P V_c c₀, fun s r ↦ hcomp s r c₀.1⟩
    (exists_measurable_isMax_estimator P hcomp V_c hVc)
    P_prob hS hR hae i

end Prop1

end MaximumConsensus

section MedianConsensus

/-- The central sample median `s_{\mathrm{med}} = \mathrm{med}_{j \in V} s_j` of a finite nonempty
real input vector. -/
noncomputable def nodeMedian {V : Type*} [Fintype V] [Nonempty V] (s : V → ℝ) : ℝ :=
  @ProbabilityTheory.centralSampleMedian (Fintype.card V) ⟨Fintype.card_ne_zero⟩
    (s ∘ (Fintype.equivFin V).symm)

/-- Definitional unfolding of `nodeMedian`. -/
theorem nodeMedian_def {V : Type*} [Fintype V] [Nonempty V] (s : V → ℝ) :
    nodeMedian s =
      @ProbabilityTheory.centralSampleMedian (Fintype.card V) ⟨Fintype.card_ne_zero⟩
        (s ∘ (Fintype.equivFin V).symm) :=
  (rfl)

/-- `nodeMedian` is independent of the choice of enumeration `Fin (Fintype.card V) ≃ V`. -/
theorem nodeMedian_comp_equiv {V : Type*} [Fintype V] [Nonempty V]
    (e : Fin (Fintype.card V) ≃ V) (s : V → ℝ) :
    @ProbabilityTheory.centralSampleMedian (Fintype.card V) ⟨Fintype.card_ne_zero⟩ (s ∘ e) =
      nodeMedian s := by
  let _ : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  let σ : Equiv.Perm (Fin (Fintype.card V)) := e.trans (Fintype.equivFin V)
  have hcomp : (s ∘ e) = (s ∘ (Fintype.equivFin V).symm) ∘ σ := funext fun k ↦ by simp [σ]
  rw [hcomp, ProbabilityTheory.centralSampleMedian_comp_perm, nodeMedian_def]

private lemma measurable_nodeMedian {V : Type*} [Fintype V] [Nonempty V] :
    Measurable (nodeMedian : (V → ℝ) → ℝ) := by
  let _ : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  exact ProbabilityTheory.measurable_centralSampleMedian.comp
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply ((Fintype.equivFin V).symm k))

private lemma centralSampleMedian_congr {K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂]
    (hK : K₁ = K₂) (x : Fin K₁ → ℝ) (y : Fin K₂ → ℝ)
    (hxy : ∀ i : Fin K₁, x i = y (finCongr hK i)) :
    ProbabilityTheory.centralSampleMedian x = ProbabilityTheory.centralSampleMedian y := by
  subst hK; have heq : x = y := funext fun i ↦ hxy i; subst heq; rfl

section FloodingMed

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def mergeEntry (a b : ℝ × Bool) : ℝ × Bool :=
  if a.2 then a else b

private lemma measurable_mergeEntry :
    Measurable fun p : (ℝ × Bool) × (ℝ × Bool) ↦ mergeEntry p.1 p.2 := by
  have hset : MeasurableSet {p : (ℝ × Bool) × (ℝ × Bool) | p.1.2 = true} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const
  exact Measurable.ite hset measurable_fst measurable_snd

private def foldMerge {ι α : Type*} :
    List ι → (α → ℝ × Bool) → (ι → α → ℝ × Bool) → α → ℝ × Bool
  | [], base, _, a => base a
  | idx :: rest, base, f, a => foldMerge rest (fun x ↦ mergeEntry (base x) (f idx x)) f a

private lemma measurable_foldMerge {ι α : Type*} [MeasurableSpace α] :
    ∀ (l : List ι) {base : α → ℝ × Bool} {f : ι → α → ℝ × Bool},
      Measurable base → (∀ idx, Measurable (f idx)) → Measurable (foldMerge l base f)
  | [], _, _, hbase, _ => hbase
  | idx :: rest, _, _, hbase, hf =>
    measurable_foldMerge rest
      (measurable_mergeEntry.comp (hbase.prodMk (hf idx))) hf

private lemma foldMerge_snd_eq_true {ι α : Type*} :
    ∀ (l : List ι) (base : α → ℝ × Bool) (f : ι → α → ℝ × Bool) (a : α),
      (foldMerge l base f a).2 = true ↔ (base a).2 = true ∨ ∃ idx ∈ l, (f idx a).2 = true
  | [], base, _, a => by simp [foldMerge]
  | idx :: rest, base, f, a => by
    rw [foldMerge, foldMerge_snd_eq_true]
    simp only [mergeEntry, List.mem_cons, exists_eq_or_imp]
    by_cases h : (base a).2 = true <;> simp [h]

private lemma foldMerge_fst_eq {ι α : Type*} (c : ℝ) :
    ∀ (l : List ι) (base : α → ℝ × Bool) (f : ι → α → ℝ × Bool) (a : α),
      ((base a).2 = true → (base a).1 = c) →
      (∀ idx ∈ l, (f idx a).2 = true → (f idx a).1 = c) →
      (foldMerge l base f a).2 = true → (foldMerge l base f a).1 = c
  | [], _, _, _, hbase, _, htrue => hbase htrue
  | idx :: rest, base, f, a, hbase, hf, htrue => by
    rw [foldMerge] at htrue ⊢
    refine foldMerge_fst_eq c rest _ f a ?_ (fun j hj ↦ hf j (List.mem_cons_of_mem idx hj)) htrue
    intro hstep
    simp only [mergeEntry] at hstep ⊢
    by_cases hb : (base a).2 = true
    · simp only [hb, ↓reduceIte]
      exact hbase hb
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      exact hf idx (List.mem_cons_self ..) hstep

private noncomputable def floodingMedTable {t : ℕ} (i : V) (s_i : ℝ)
    (hist : ∀ _ : Fin t, G.neighborFinset i → (V → ℝ × Bool)) (v : V) : ℝ × Bool :=
  foldMerge (Finset.univ : Finset (Fin t × G.neighborFinset i)).toList
    (fun p : ℝ × (∀ _ : Fin t, G.neighborFinset i → (V → ℝ × Bool)) ↦
      @ite (ℝ × Bool) (v = i) (Classical.propDecidable _) (p.1, true) (0, false))
    (fun idx p ↦ p.2 idx.1 idx.2 v) (s_i, hist)

private lemma measurable_floodingMedTable (t : ℕ) (i : V) :
    Measurable fun p : ℝ × (∀ _ : Fin t, G.neighborFinset i → (V → ℝ × Bool)) ↦
      floodingMedTable G i p.1 p.2 := by
  classical
  refine measurable_pi_iff.mpr fun v ↦ ?_
  let l := (Finset.univ : Finset (Fin t × G.neighborFinset i)).toList
  have hbase : Measurable fun p : ℝ × (∀ _ : Fin t, G.neighborFinset i → (V → ℝ × Bool)) ↦
      @ite (ℝ × Bool) (v = i) (Classical.propDecidable _) (p.1, true) (0, false) := by
    by_cases hvi : v = i
    · simp only [hvi, ↓reduceIte]
      exact measurable_fst.prodMk measurable_const
    · simp only [hvi, ↓reduceIte]
      exact measurable_const
  have hf : ∀ idx : Fin t × G.neighborFinset i,
      Measurable fun p : ℝ × (∀ _ : Fin t, G.neighborFinset i → (V → ℝ × Bool)) ↦
        p.2 idx.1 idx.2 v := fun idx ↦
    (measurable_pi_apply v).comp ((measurable_pi_apply idx.2).comp
      ((measurable_pi_apply idx.1).comp measurable_snd))
  exact measurable_foldMerge l hbase hf

/-- Finite-time flooding median consensus protocol in `Fintype.card V` rounds: each node maintains
a table of known `(node, value)` entries, merges all received tables at every round, and outputs
`nodeMedian` of the recovered vector at termination. -/
noncomputable def floodingMedProtocol [Nonempty V] :
    DistributedProtocol V G (V → ℝ × Bool) (fun _ : V ↦ Unit) (Fintype.card V) where
  sendMsg t i s_i _ hist _ := floodingMedTable G i s_i hist
  output i s_i _ fullHist := nodeMedian fun v ↦ (floodingMedTable G i s_i fullHist v).1
  measurable_sendMsg t i := by
    refine measurable_pi_iff.mpr fun _ ↦ ?_
    exact (measurable_floodingMedTable G t.1 i).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  measurable_output i := by
    have hvec : Measurable fun p : ℝ × Unit ×
        (∀ _ : Fin (Fintype.card V + 1), G.neighborFinset i → (V → ℝ × Bool)) ↦
        fun v : V ↦ (floodingMedTable G i p.1 p.2.2 v).1 :=
      measurable_pi_iff.mpr fun v ↦
        measurable_fst.comp ((measurable_pi_apply v).comp
          ((measurable_floodingMedTable G (Fintype.card V + 1) i).comp
            (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
    exact measurable_nodeMedian.comp hvec

private lemma floodingMedProtocol_sendMsg [Nonempty V] {t : Fin (Fintype.card V + 1)} {i : V}
    {s_i : ℝ} {r_i : Unit} {hist : ∀ _ : Fin t, G.neighborFinset i → (V → ℝ × Bool)}
    {j : G.neighborFinset i} :
    (floodingMedProtocol G).sendMsg t i s_i r_i hist j = floodingMedTable G i s_i hist :=
  (rfl)

private lemma floodingMedProtocol_output [Nonempty V] {i : V} {s_i : ℝ} {r_i : Unit}
    {fullHist : ∀ _ : Fin (Fintype.card V + 1), G.neighborFinset i → (V → ℝ × Bool)} :
    (floodingMedProtocol G).output i s_i r_i fullHist =
      nodeMedian fun v ↦ (floodingMedTable G i s_i fullHist v).1 :=
  (rfl)

private lemma floodingMed_sound [Nonempty V] (s : V → ℝ) (r : ∀ _ : V, Unit) :
    ∀ k : ℕ, ∀ hk : k < Fintype.card V + 1, ∀ (i : V) (j : G.neighborFinset i) (v : V),
      (transcript (floodingMedProtocol G) s r ⟨k, hk⟩ i j v).2 = true →
        (transcript (floodingMedProtocol G) s r ⟨k, hk⟩ i j v).1 = s v := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk i j v htrue
    rw [transcript_apply, floodingMedProtocol_sendMsg] at htrue ⊢
    refine foldMerge_fst_eq (s v) _ _ _ _ ?_ ?_ htrue
    · intro hb
      by_cases hvi : v = i
      · subst hvi
        simp
      · simp [hvi] at hb
    · intro idx _ hidx
      exact ih idx.1.1 idx.1.2 (Nat.lt_trans idx.1.2 hk) idx.2.1 _ v hidx

private lemma floodingMed_complete_of_dist_le [Nonempty V] (hconn : G.Connected) (s : V → ℝ)
    (r : ∀ _ : V, Unit) :
    ∀ k : ℕ, ∀ hk : k < Fintype.card V + 1, ∀ (v i : V) (j : G.neighborFinset i),
      G.dist v i ≤ k → (transcript (floodingMedProtocol G) s r ⟨k, hk⟩ i j v).2 = true := by
  classical
  intro k
  induction k with
  | zero =>
    intro hk v i j hdist
    have hvi : v = i := (hconn v i).dist_eq_zero_iff.mp (Nat.le_zero.mp hdist)
    subst hvi
    rw [transcript_apply, floodingMedProtocol_sendMsg, floodingMedTable, foldMerge_snd_eq_true]
    left
    simp
  | succ k ih =>
    intro hk v i j hdist
    rw [transcript_apply, floodingMedProtocol_sendMsg, floodingMedTable, foldMerge_snd_eq_true]
    by_cases hvi : v = i
    · left
      simp [hvi]
    · right
      obtain ⟨w, hadj, hvw⟩ := exists_adj_closer_of_dist_le hconn hvi hdist
      have hw_mem : w ∈ G.neighborFinset i := (G.mem_neighborFinset i w).mpr hadj
      have hi_mem : i ∈ G.neighborFinset w := (G.mem_neighborFinset w i).mpr hadj.symm
      refine ⟨⟨⟨k, Nat.lt_succ_self k⟩, ⟨w, hw_mem⟩⟩, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
      exact ih (Nat.lt_of_succ_lt hk) v w ⟨i, hi_mem⟩ hvw

/-- On any finite nonempty connected graph `G`, `floodingMedProtocol G` computes the exact sample
median `nodeMedian s` at every node in `Fintype.card V` rounds. -/
theorem finalOutput_floodingMedProtocol [Nonempty V] (hconn : G.Connected) (s : V → ℝ)
    (r : ∀ _ : V, Unit) (j : V) :
    finalOutput (floodingMedProtocol G) s r j = nodeMedian s := by
  classical
  rw [finalOutput_def, floodingMedProtocol_output]
  congr 1
  funext v
  refine foldMerge_fst_eq (s v) _ _ _ _ ?_ ?_ ?_
  · intro hb
    by_cases hvj : v = j
    · subst hvj
      simp
    · simp [hvj] at hb
  · intro idx _ hidx
    exact floodingMed_sound G s r idx.1.1 idx.1.2 idx.2.1 _ v hidx
  · rw [foldMerge_snd_eq_true]
    rcases subsingleton_or_nontrivial V with hsub | hnontriv
    · left
      have hvj : v = j := Subsingleton.elim v j
      simp [hvj]
    · right
      obtain ⟨w, hadj, hdist⟩ := exists_adj_with_dist_le_card hconn v j
      have hw_mem : w ∈ G.neighborFinset j := (G.mem_neighborFinset j w).mpr hadj
      have hj_mem : j ∈ G.neighborFinset w := (G.mem_neighborFinset w j).mpr hadj.symm
      refine ⟨⟨Fin.last (Fintype.card V), ⟨w, hw_mem⟩⟩,
        Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
      exact floodingMed_complete_of_dist_le G hconn s r (Fintype.card V) (Nat.lt_succ_self _)
        v w ⟨j, hj_mem⟩ hdist

end FloodingMed

section CardHelpers

private lemma card_filter_eq_card_fin {V : Type*} [Fintype V] {n : ℕ}
    (e : Fin n ≃ V) (s : V → ℝ) (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun u : V ↦ P (s u)).card =
      (Finset.univ.filter fun i : Fin n ↦ P ((s ∘ e) i)).card := by
  refine Finset.card_bij (fun u _ ↦ e.symm u) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] at hu ⊢
    exact hu
  · intro u₁ _ u₂ _ h
    exact e.symm.injective h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi
    exact ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, e.symm_apply_apply i⟩

private lemma card_le_eq_card_lt_add_one_of_injective {V : Type*} [Fintype V]
    {s : V → ℝ} (hs : PairwiseDistinct s) {u₀ : V} {t : ℝ} (hu₀ : s u₀ = t) :
    (Finset.univ.filter fun u : V ↦ s u ≤ t).card =
      (Finset.univ.filter fun u : V ↦ s u < t).card + 1 := by
  classical
  have hins : (Finset.univ.filter fun u : V ↦ s u ≤ t) =
      insert u₀ (Finset.univ.filter fun u : V ↦ s u < t) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (hs (heq.trans hu₀.symm))
    · rintro (rfl | hlt)
      · exact le_of_eq hu₀
      · exact le_of_lt hlt
  have hnot : u₀ ∉ Finset.univ.filter fun u : V ↦ s u < t := by
    simp [hu₀]
  rw [hins, Finset.card_insert_of_notMem hnot]

private lemma card_filter_update_of_mem {α : Type*} [Fintype α] [DecidableEq α]
    (s : α → ℝ) (k : α) (v : ℝ) (P : ℝ → Prop) [DecidablePred P]
    (hk_old : P (s k)) (hk_new : ¬ P v) :
    (Finset.univ.filter fun u : α ↦ P (Function.update s k v u)).card + 1 =
      (Finset.univ.filter fun u : α ↦ P (s u)).card := by
  have herase : (Finset.univ.filter fun u : α ↦ P (Function.update s k v u)) =
      (Finset.univ.filter fun u : α ↦ P (s u)).erase k := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases huk : u = k
    · subst huk
      simp [hk_new]
    · simp [huk]
  rw [herase]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_old⟩)

private lemma card_filter_update_of_notMem {α : Type*} [Fintype α] [DecidableEq α]
    (s : α → ℝ) (k : α) (v : ℝ) (P : ℝ → Prop) [DecidablePred P]
    (hk_old : ¬ P (s k)) (hk_new : P v) :
    (Finset.univ.filter fun u : α ↦ P (Function.update s k v u)).card =
      (Finset.univ.filter fun u : α ↦ P (s u)).card + 1 := by
  have hins : (Finset.univ.filter fun u : α ↦ P (Function.update s k v u)) =
      insert k (Finset.univ.filter fun u : α ↦ P (s u)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases huk : u = k
    · subst huk
      simp [hk_new]
    · simp [huk]
  have hnot : k ∉ Finset.univ.filter fun u : α ↦ P (s u) := by
    simp [hk_old]
  rw [hins, Finset.card_insert_of_notMem hnot]

end CardHelpers

section Prop2

variable {V : Type*} [Fintype V] [Nonempty V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {Msg : Type*} [MeasurableSpace Msg] {Rand : V → Type*} [∀ i, MeasurableSpace (Rand i)]
  {T : ℕ}

private lemma odd_median_counts {m : ℕ} (hm : Fintype.card V = 2 * m + 1)
    {s : V → ℝ} (hs : PairwiseDistinct s) :
    (Finset.univ.filter fun u : V ↦ s u < nodeMedian s).card = m ∧
      (Finset.univ.filter fun u : V ↦ s u ≤ nodeMedian s).card = m + 1 := by
  classical
  let _ : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  let e : Fin (2 * m + 1) ≃ V := (finCongr hm.symm).trans (Fintype.equivFin V).symm
  have hmed_eq : nodeMedian s = ProbabilityTheory.centralSampleMedian (s ∘ e) :=
    (nodeMedian_comp_equiv ((finCongr hm).trans e) s).symm.trans
      (centralSampleMedian_congr hm _ (s ∘ e) fun _ ↦ rfl)
  have hmed_os : nodeMedian s = TauCeti.orderStatistic ⟨m, by omega⟩ (s ∘ e) :=
    hmed_eq.trans (ProbabilityTheory.centralSampleMedian_two_mul_add_one m (s ∘ e))
  have hle_m : m < (Finset.univ.filter fun i : Fin (2 * m + 1) ↦
      (s ∘ e) i ≤ nodeMedian s).card := by
    rw [← TauCeti.orderStatistic_le_iff ⟨m, by omega⟩ (s ∘ e) (nodeMedian s), ← hmed_os]
  have hlt_m : ¬ m < (Finset.univ.filter fun i : Fin (2 * m + 1) ↦
      (s ∘ e) i < nodeMedian s).card := by
    rw [← TauCeti.orderStatistic_lt_iff ⟨m, by omega⟩ (s ∘ e) (nodeMedian s), ← hmed_os]
    exact lt_irrefl _
  let u₀ : V := e (Tuple.sort (s ∘ e) ⟨m, by omega⟩)
  have hu₀ : s u₀ = nodeMedian s :=
    (TauCeti.orderStatistic_def ⟨m, by omega⟩ (s ∘ e)).symm.trans hmed_os.symm
  have hadd := card_le_eq_card_lt_add_one_of_injective hs hu₀
  rw [card_filter_eq_card_fin e s (· ≤ nodeMedian s),
    card_filter_eq_card_fin e s (· < nodeMedian s)] at hadd
  rw [card_filter_eq_card_fin e s (· < nodeMedian s),
    card_filter_eq_card_fin e s (· ≤ nodeMedian s)]
  omega

private lemma odd_median_spliced_bounds {m : ℕ} (hm : Fintype.card V = 2 * m + 1)
    {s_tilde : V → ℝ} {M : ℝ} (hmed : nodeMedian s_tilde = M) :
    m < (Finset.univ.filter fun u : V ↦ s_tilde u ≤ M).card ∧
      (Finset.univ.filter fun u : V ↦ s_tilde u < M).card ≤ m := by
  classical
  let _ : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  let e : Fin (2 * m + 1) ≃ V := (finCongr hm.symm).trans (Fintype.equivFin V).symm
  have hmed_os : M = TauCeti.orderStatistic ⟨m, by omega⟩ (s_tilde ∘ e) := by
    rw [← hmed, ← nodeMedian_comp_equiv ((finCongr hm).trans e) s_tilde,
      ← ProbabilityTheory.centralSampleMedian_two_mul_add_one m (s_tilde ∘ e)]
    exact centralSampleMedian_congr hm _ (s_tilde ∘ e) fun _ ↦ rfl
  have hle_m : m < (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ (s_tilde ∘ e) i ≤ M).card := by
    rw [← TauCeti.orderStatistic_le_iff ⟨m, by omega⟩ (s_tilde ∘ e) M, ← hmed_os]
  have hlt_m : ¬ m < (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ (s_tilde ∘ e) i < M).card := by
    rw [← TauCeti.orderStatistic_lt_iff ⟨m, by omega⟩ (s_tilde ∘ e) M, ← hmed_os]
    exact lt_irrefl _
  rw [card_filter_eq_card_fin e s_tilde (· ≤ M), card_filter_eq_card_fin e s_tilde (· < M)]
  omega

private lemma even_median_counts {m : ℕ} [NeZero m] (hm : Fintype.card V = 2 * m)
    {s : V → ℝ} (hs : PairwiseDistinct s) :
    (Finset.univ.filter fun u : V ↦ s u < nodeMedian s).card = m ∧
      (Finset.univ.filter fun u : V ↦ s u ≤ nodeMedian s).card = m ∧
      ∀ u : V, s u ≠ nodeMedian s := by
  classical
  let _ : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  have hm_pos : 0 < m := NeZero.pos m
  let e : Fin (2 * m) ≃ V := (finCongr hm.symm).trans (Fintype.equivFin V).symm
  have hx_inj : Function.Injective (s ∘ e) := hs.comp e.injective
  let a : ℝ := TauCeti.orderStatistic ⟨m - 1, by omega⟩ (s ∘ e)
  let b : ℝ := TauCeti.orderStatistic ⟨m, by omega⟩ (s ∘ e)
  have hmed_eq : nodeMedian s = (a + b) / 2 :=
    (nodeMedian_comp_equiv ((finCongr hm).trans e) s).symm.trans
      ((centralSampleMedian_congr hm _ (s ∘ e) fun _ ↦ rfl).trans
        (ProbabilityTheory.centralSampleMedian_two_mul m (s ∘ e)))
  have hab_lt : a < b := by
    have hle : a ≤ b := by
      dsimp only [a, b]; rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
      exact Tuple.monotone_sort (s ∘ e) (Fin.mk_le_mk.mpr (by omega))
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    dsimp only [a, b] at heq; rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def] at heq
    have hval := congrArg Fin.val ((Tuple.sort (s ∘ e)).injective (hx_inj heq))
    dsimp at hval; omega
  have ha_le : m - 1 < (Finset.univ.filter fun i : Fin (2 * m) ↦ (s ∘ e) i ≤ a).card :=
    (TauCeti.orderStatistic_le_iff ⟨m - 1, by omega⟩ (s ∘ e) a).mp le_rfl
  have ha_lt : ¬ (m - 1 < (Finset.univ.filter fun i : Fin (2 * m) ↦ (s ∘ e) i < a).card) := by
    rw [← TauCeti.orderStatistic_lt_iff ⟨m - 1, by omega⟩ (s ∘ e) a]; exact lt_irrefl _
  have ha_add := card_le_eq_card_lt_add_one_of_injective hs (t := a)
    (u₀ := e (Tuple.sort (s ∘ e) ⟨m - 1, by omega⟩))
    (TauCeti.orderStatistic_def ⟨m - 1, by omega⟩ (s ∘ e)).symm
  rw [card_filter_eq_card_fin e s (· ≤ a), card_filter_eq_card_fin e s (· < a)] at ha_add
  have ha_card : (Finset.univ.filter fun u : V ↦ s u ≤ a).card = m := by
    rw [card_filter_eq_card_fin e s (· ≤ a)]; omega
  have hb_le : m < (Finset.univ.filter fun i : Fin (2 * m) ↦ (s ∘ e) i ≤ b).card :=
    (TauCeti.orderStatistic_le_iff ⟨m, by omega⟩ (s ∘ e) b).mp le_rfl
  have hb_lt : ¬ (m < (Finset.univ.filter fun i : Fin (2 * m) ↦ (s ∘ e) i < b).card) := by
    rw [← TauCeti.orderStatistic_lt_iff ⟨m, by omega⟩ (s ∘ e) b]; exact lt_irrefl _
  have hb_add := card_le_eq_card_lt_add_one_of_injective hs (t := b)
    (u₀ := e (Tuple.sort (s ∘ e) ⟨m, by omega⟩))
    (TauCeti.orderStatistic_def ⟨m, by omega⟩ (s ∘ e)).symm
  rw [card_filter_eq_card_fin e s (· ≤ b), card_filter_eq_card_fin e s (· < b)] at hb_add
  have hb_card : (Finset.univ.filter fun u : V ↦ s u < b).card = m := by
    rw [card_filter_eq_card_fin e s (· < b)]; omega
  have heq_sets : (Finset.univ.filter fun u : V ↦ s u ≤ a) =
      Finset.univ.filter fun u : V ↦ s u < b :=
    Finset.eq_of_subset_of_card_le
      (fun u hu ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, lt_of_le_of_lt (Finset.mem_filter.mp hu).2 hab_lt⟩)
      (by rw [ha_card, hb_card])
  have hle_med : (Finset.univ.filter fun u : V ↦ s u ≤ nodeMedian s) =
      Finset.univ.filter fun u : V ↦ s u ≤ a := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmed_eq]
    refine ⟨fun hle ↦ by_contra fun hnot ↦ ?_, fun hle ↦ by linarith⟩
    have hge_b : b ≤ s u := not_lt.mp fun hltb ↦ by
      have hmem : u ∈ Finset.univ.filter fun w : V ↦ s w < b :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hltb⟩
      rw [← heq_sets] at hmem; exact hnot (Finset.mem_filter.mp hmem).2
    linarith
  have hlt_med : (Finset.univ.filter fun u : V ↦ s u < nodeMedian s) =
      Finset.univ.filter fun u : V ↦ s u ≤ a := by
    ext u
    refine ⟨fun hu ↦ hle_med ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, le_of_lt (Finset.mem_filter.mp hu).2⟩,
      fun hu ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, by have := (Finset.mem_filter.mp hu).2; linarith [hmed_eq]⟩⟩
  refine ⟨by rw [hlt_med, ha_card], by rw [hle_med, ha_card], fun u heq ↦ ?_⟩
  have hmem : u ∈ Finset.univ.filter fun w : V ↦ s w ≤ nodeMedian s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_of_eq heq⟩
  rw [hle_med] at hmem; have hle_a : s u ≤ a := (Finset.mem_filter.mp hmem).2; linarith [hmed_eq]

private lemma even_median_spliced_bounds {m : ℕ} [NeZero m] (hm : Fintype.card V = 2 * m)
    {s_tilde : V → ℝ} {M : ℝ} (hmed : nodeMedian s_tilde = M) :
    m ≤ (Finset.univ.filter fun u : V ↦ s_tilde u ≤ M).card ∧
      (Finset.univ.filter fun u : V ↦ s_tilde u < M).card ≤ m := by
  classical
  let _ : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  have hm_pos : 0 < m := NeZero.pos m
  let e : Fin (2 * m) ≃ V := (finCongr hm.symm).trans (Fintype.equivFin V).symm
  let a : ℝ := TauCeti.orderStatistic ⟨m - 1, by omega⟩ (s_tilde ∘ e)
  let b : ℝ := TauCeti.orderStatistic ⟨m, by omega⟩ (s_tilde ∘ e)
  have hmed_eq : M = (a + b) / 2 :=
    hmed.symm.trans ((nodeMedian_comp_equiv ((finCongr hm).trans e) s_tilde).symm.trans
      ((centralSampleMedian_congr hm _ (s_tilde ∘ e) fun _ ↦ rfl).trans
        (ProbabilityTheory.centralSampleMedian_two_mul m (s_tilde ∘ e))))
  have hab_le : a ≤ b := by
    dsimp only [a, b]; rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort (s_tilde ∘ e) (Fin.mk_le_mk.mpr (by omega))
  have ha_le_M : a ≤ M := by linarith
  have hM_le_b : M ≤ b := by linarith
  have h1 : m - 1 < (Finset.univ.filter fun i : Fin (2 * m) ↦ (s_tilde ∘ e) i ≤ M).card :=
    (TauCeti.orderStatistic_le_iff ⟨m - 1, by omega⟩ (s_tilde ∘ e) M).mp ha_le_M
  have h2 : ¬ (m < (Finset.univ.filter fun i : Fin (2 * m) ↦ (s_tilde ∘ e) i < M).card) := by
    rw [← TauCeti.orderStatistic_lt_iff ⟨m, by omega⟩ (s_tilde ∘ e) M]; exact not_lt.mpr hM_le_b
  rw [card_filter_eq_card_fin e s_tilde (· ≤ M), card_filter_eq_card_fin e s_tilde (· < M)]; omega

private lemma odd_median_eq_imp_of_adversaryObs_eq
    (P : DistributedProtocol V G Msg Rand T)
    (hcomp : ∀ (x : V → ℝ) (rx : ∀ i, Rand i) (i : V), finalOutput P x rx i = nodeMedian x)
    {V_c : Finset V} (hVc : V_c.Nonempty)
    {m : ℕ} (hm : Fintype.card V = 2 * m + 1)
    {s s' : V → ℝ} {r r' : ∀ i, Rand i}
    (hs : PairwiseDistinct s)
    (hobs : adversaryObs P V_c s r = adversaryObs P V_c s' r')
    {k : V} (hk : s k = nodeMedian s) :
    s' k = nodeMedian s' := by
  classical
  obtain ⟨hmed_eq, hsk | hout⟩ :=
    eq_or_spliced_agg_eq_of_adversaryObs_eq P nodeMedian hcomp hVc hobs k
  · rw [← hsk, hk, hmed_eq]
  · obtain ⟨hlt_cnt, hle_cnt⟩ := odd_median_counts hm hs
    obtain ⟨hspl_le, hspl_lt⟩ := odd_median_spliced_bounds hm hout
    rcases lt_trichotomy (s' k) (nodeMedian s') with hlt | heq | hgt
    · have hupd := card_filter_update_of_notMem s k (s' k) (· < nodeMedian s)
        (by rw [hk]; exact lt_irrefl _) (hmed_eq ▸ hlt); omega
    · exact heq
    · have hupd := card_filter_update_of_mem s k (s' k) (· ≤ nodeMedian s)
        (le_of_eq hk) (not_le.mpr (hmed_eq ▸ hgt)); omega

private lemma median_le_imp_of_adversaryObs_eq
    (P : DistributedProtocol V G Msg Rand T)
    (hcomp : ∀ (x : V → ℝ) (rx : ∀ i, Rand i) (i : V), finalOutput P x rx i = nodeMedian x)
    {V_c : Finset V} (hVc : V_c.Nonempty)
    {s s' : V → ℝ} {r r' : ∀ i, Rand i}
    (hs : PairwiseDistinct s)
    (hobs : adversaryObs P V_c s r = adversaryObs P V_c s' r')
    {k : V} (hk : s k ≤ nodeMedian s) :
    s' k ≤ nodeMedian s' := by
  classical
  obtain ⟨hmed_eq, hsk | hout⟩ :=
    eq_or_spliced_agg_eq_of_adversaryObs_eq P nodeMedian hcomp hVc hobs k
  · rw [← hsk, ← hmed_eq]; exact hk
  · rcases Nat.even_or_odd (Fintype.card V) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm2 : Fintype.card V = 2 * m := by omega
      have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
      let _ : NeZero m := ⟨by omega⟩
      by_contra hnot
      obtain ⟨_, hle_cnt, _⟩ := even_median_counts hm2 hs
      obtain ⟨hspl_le, _⟩ := even_median_spliced_bounds hm2 hout
      have hupd := card_filter_update_of_mem s k (s' k) (· ≤ nodeMedian s)
        hk (not_le.mpr (hmed_eq ▸ not_le.mp hnot)); omega
    · rcases lt_or_eq_of_le hk with _ | heq
      · by_contra hnot
        obtain ⟨_, hle_cnt⟩ := odd_median_counts hm hs
        obtain ⟨hspl_le, _⟩ := odd_median_spliced_bounds hm hout
        have hupd := card_filter_update_of_mem s k (s' k) (· ≤ nodeMedian s)
          hk (not_le.mpr (hmed_eq ▸ not_le.mp hnot)); omega
      · exact le_of_eq (odd_median_eq_imp_of_adversaryObs_eq P hcomp hVc hm hs hobs heq)

private lemma median_ge_imp_of_adversaryObs_eq
    (P : DistributedProtocol V G Msg Rand T)
    (hcomp : ∀ (x : V → ℝ) (rx : ∀ i, Rand i) (i : V), finalOutput P x rx i = nodeMedian x)
    {V_c : Finset V} (hVc : V_c.Nonempty)
    {s s' : V → ℝ} {r r' : ∀ i, Rand i}
    (hs : PairwiseDistinct s)
    (hobs : adversaryObs P V_c s r = adversaryObs P V_c s' r')
    {k : V} (hk : nodeMedian s ≤ s k) :
    nodeMedian s' ≤ s' k := by
  classical
  obtain ⟨hmed_eq, hsk | hout⟩ :=
    eq_or_spliced_agg_eq_of_adversaryObs_eq P nodeMedian hcomp hVc hobs k
  · rw [← hsk, ← hmed_eq]; exact hk
  · rcases Nat.even_or_odd (Fintype.card V) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm2 : Fintype.card V = 2 * m := by omega
      have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
      let _ : NeZero m := ⟨by omega⟩
      by_contra hnot
      obtain ⟨hlt_cnt, _, _⟩ := even_median_counts hm2 hs
      obtain ⟨_, hspl_lt⟩ := even_median_spliced_bounds hm2 hout
      have hupd := card_filter_update_of_notMem s k (s' k) (· < nodeMedian s)
        (not_lt.mpr hk) (hmed_eq ▸ not_le.mp hnot); omega
    · rcases lt_or_eq_of_le hk with _ | heq
      · by_contra hnot
        obtain ⟨hlt_cnt, _⟩ := odd_median_counts hm hs
        obtain ⟨_, hspl_lt⟩ := odd_median_spliced_bounds hm hout
        have hupd := card_filter_update_of_notMem s k (s' k) (· < nodeMedian s)
          (not_lt.mpr hk) (hmed_eq ▸ not_le.mp hnot); omega
      · exact ge_of_eq (odd_median_eq_imp_of_adversaryObs_eq P hcomp hVc hm hs hobs heq.symm)

/-- **Median order-indicator splicing invariance**: for any finite nonempty network size (both
odd and even), if `P` computes `nodeMedian` everywhere, `V_c` is nonempty, `s` and `s'` are
pairwise distinct, and `adversaryObs P V_c s r = adversaryObs P V_c s' r'`, then every node `j`
has the same order relation (`<`, `=`, `>`) to the global median under `s` and `s'`. -/
theorem median_order_eq_of_adversaryObs_eq
    (P : DistributedProtocol V G Msg Rand T)
    (hcomp : ∀ (x : V → ℝ) (rx : ∀ i, Rand i) (i : V), finalOutput P x rx i = nodeMedian x)
    {V_c : Finset V} (hVc : V_c.Nonempty)
    {s s' : V → ℝ} {r r' : ∀ i, Rand i}
    (hs : PairwiseDistinct s) (hs' : PairwiseDistinct s')
    (hobs : adversaryObs P V_c s r = adversaryObs P V_c s' r') (j : V) :
    (s j ≤ nodeMedian s ↔ s' j ≤ nodeMedian s') ∧
      (nodeMedian s ≤ s j ↔ nodeMedian s' ≤ s' j) :=
  ⟨⟨median_le_imp_of_adversaryObs_eq P hcomp hVc hs hobs,
    median_le_imp_of_adversaryObs_eq P hcomp hVc hs' hobs.symm⟩,
   ⟨median_ge_imp_of_adversaryObs_eq P hcomp hVc hs hobs,
    median_ge_imp_of_adversaryObs_eq P hcomp hVc hs' hobs.symm⟩⟩

/-- **Borel estimator for median order indicators**: when message and randomness spaces are
standard Borel and `P` computes `nodeMedian` on all inputs, there exists a Borel-measurable
function `est` of `adversaryObs P V_c s r` that recovers
`fun j : V ↦ (decide (s j ≤ nodeMedian s), decide (nodeMedian s ≤ s j))` for every `(s, r)` with
pairwise distinct inputs. -/
theorem exists_measurable_median_order_estimator
    (P : DistributedProtocol V G Msg Rand T)
    (hcomp : ∀ (s : V → ℝ) (r : ∀ i, Rand i) (j : V), finalOutput P s r j = nodeMedian s)
    (V_c : Finset V) (hVc : V_c.Nonempty)
    [StandardBorelSpace Msg] [∀ i, StandardBorelSpace (Rand i)] :
    ∃ est : (V_c → ℝ) × (∀ i : V_c, Rand i.1) ×
        (Fin (T + 1) → ∀ i : V, G.neighborFinset i → Msg) → (V → Bool × Bool),
      Measurable est ∧
        ∀ (s : V → ℝ) (r : ∀ i, Rand i), PairwiseDistinct s →
          est (adversaryObs P V_c s r) =
            fun j : V ↦ (@decide (s j ≤ nodeMedian s) (Classical.propDecidable _),
              @decide (nodeMedian s ≤ s j) (Classical.propDecidable _)) := by
  classical
  have hGood : MeasurableSet {s : V → ℝ | PairwiseDistinct s} := by
    have heq : {s : V → ℝ | PairwiseDistinct s} =
        ⋂ u : V, ⋂ v : V, ⋂ (_ : u ≠ v), {s : V → ℝ | s u ≠ s v} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, PairwiseDistinct, Function.Injective]
      exact ⟨fun hinj u v hne heq' ↦ hne (hinj heq'),
        fun h u v heq' ↦ by_contra fun hne ↦ h u v hne heq'⟩
    rw [heq]
    refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact (measurableSet_eq_fun (measurable_pi_apply u) (measurable_pi_apply v)).compl
  have hle_est : ∀ j : V,
      ∃ fj : (V_c → ℝ) × (∀ i : V_c, Rand i.1) ×
          (Fin (T + 1) → ∀ i : V, G.neighborFinset i → Msg) → Bool,
        Measurable fj ∧ ∀ (s : V → ℝ) (r : ∀ i, Rand i), PairwiseDistinct s →
          fj (adversaryObs P V_c s r) =
            @decide (s j ≤ nodeMedian s) (Classical.propDecidable _) := by
    intro j
    exact exists_measurable_bool_estimator P V_c hGood
      (measurableSet_le (measurable_pi_apply j) measurable_nodeMedian)
      fun s r s' r' hs hs' hobs ↦ (median_order_eq_of_adversaryObs_eq P hcomp hVc hs hs' hobs j).1
  have hge_est : ∀ j : V,
      ∃ gj : (V_c → ℝ) × (∀ i : V_c, Rand i.1) ×
          (Fin (T + 1) → ∀ i : V, G.neighborFinset i → Msg) → Bool,
        Measurable gj ∧ ∀ (s : V → ℝ) (r : ∀ i, Rand i), PairwiseDistinct s →
          gj (adversaryObs P V_c s r) =
            @decide (nodeMedian s ≤ s j) (Classical.propDecidable _) := by
    intro j
    exact exists_measurable_bool_estimator P V_c hGood
      (measurableSet_le measurable_nodeMedian (measurable_pi_apply j))
      fun s r s' r' hs hs' hobs ↦ (median_order_eq_of_adversaryObs_eq P hcomp hVc hs hs' hobs j).2
  choose fj hfj_meas hfj_eq using hle_est
  choose gj hgj_meas hgj_eq using hge_est
  refine ⟨fun obs j ↦ (fj j obs, gj j obs),
    measurable_pi_iff.mpr fun j ↦ (hfj_meas j).prodMk (hgj_meas j),
    fun s r hs ↦ ?_⟩
  funext j
  exact Prod.ext (hfj_eq j s r hs) (hgj_eq j s r hs)

/-- **Proposition 2 (Unavoidable leakage for median consensus)**: if a protocol `P` on standard
Borel message and randomness spaces computes `nodeMedian` everywhere, `V_c` is nonempty, and
`S : Ω → V → ℝ` almost surely has pairwise distinct entries under probability measure `P_prob`,
then for every node `i : V` (in particular every honest node `i ∉ V_c`), the adversary's mutual
information leakage is at least the ideal-world benchmark including `nodeMedian S`,
`{S_j}_{j ∈ V_c}`, and the median order-comparison indicators
`{(decide (S_j ≤ nodeMedian S), decide (nodeMedian S ≤ S_j))}_{j ∈ V}`. -/
theorem median_consensus_unavoidable_leakage
    (P : DistributedProtocol V G Msg Rand T)
    (hcomp : ∀ (s : V → ℝ) (r : ∀ i, Rand i) (j : V), finalOutput P s r j = nodeMedian s)
    (V_c : Finset V) (hVc : V_c.Nonempty)
    [StandardBorelSpace Msg] [∀ i, StandardBorelSpace (Rand i)]
    {Ω : Type*} [MeasurableSpace Ω] (P_prob : Measure Ω) [IsProbabilityMeasure P_prob]
    {S : Ω → V → ℝ} (hS : Measurable S) {R : Ω → ∀ i, Rand i} (hR : Measurable R)
    (hae : ∀ᵐ ω ∂P_prob, PairwiseDistinct (S ω)) (i : V) :
    mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ (nodeMedian (S ω), (fun j : V_c ↦ S ω j.1),
          (fun j : V ↦ (@decide (S ω j ≤ nodeMedian (S ω)) (Classical.propDecidable _),
            @decide (nodeMedian (S ω) ≤ S ω j) (Classical.propDecidable _))))) P_prob ≤
      mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ adversaryObs P V_c (S ω) (R ω)) P_prob := by
  let c₀ : V_c := ⟨hVc.choose, hVc.choose_spec⟩
  exact unavoidable_leakage_of_estimator P nodeMedian
    (fun s j ↦ (@decide (s j ≤ nodeMedian s) (Classical.propDecidable _),
      @decide (nodeMedian s ≤ s j) (Classical.propDecidable _)))
    PairwiseDistinct V_c
    ⟨corruptOutput P V_c c₀, measurable_corruptOutput P V_c c₀, fun s r ↦ hcomp s r c₀.1⟩
    (exists_measurable_median_order_estimator P hcomp V_c hVc)
    P_prob hS hR hae i

end Prop2

end MedianConsensus

end Papers.arxiv_2601_13001
