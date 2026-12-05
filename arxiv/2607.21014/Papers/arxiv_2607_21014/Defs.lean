module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shodasakshari Vidya, Chandan Anand, Prasad
   Krishnan, "Weak Private Information Retrieval for Graph-based Storage", arXiv:2607.21014
   (v1), https://arxiv.org/abs/2607.21014. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.Renyi.MaximalLeakageExt
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2607_21014.GraphPartition

/-!
# Graph-Based Weak Private Information Retrieval Model, Metrics, and Correctness

This module formalizes the probabilistic storage and query-response model, leakage metrics,
download cost, rate, and deterministic and information-theoretic correctness for the
unit-subpacketization graph-based weak private information retrieval (G-WPIR) protocol over an
arbitrary finite simple graph $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ (`arXiv:2607.21014v1`).
All results in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_21014.binEntropyBits`: binary Shannon entropy in bits (`Real.binEntropy p /
  Real.log 2`) and its boundary, symmetry, base-2 logarithmic, and nonnegativity properties.
* `Papers.arxiv_2607_21014.ProtocolOutcome`,
  `Papers.arxiv_2607_21014.protocolPMF`,
  `Papers.arxiv_2607_21014.protocolMeasure`: finite discrete sample space
  $\Omega = \mathcal{E} \times \mathbb{F}_2^{\mathcal{E}} \times \mathbb{F}_2^{\mathcal{V}}$ and
  joint probability measure of the uniform target file index $\theta$, uniform independent stored
  file bits $W$, and independent biased client coins $C_v \sim \mathrm{Bern}(1 - p)$
  ($P(C_v = 0) = p$).
* `Papers.arxiv_2607_21014.queryDown`,
  `Papers.arxiv_2607_21014.queryUp`,
  `Papers.arxiv_2607_21014.query`,
  `Papers.arxiv_2607_21014.queryDecompEquiv`,
  `Papers.arxiv_2607_21014.response`,
  `Papers.arxiv_2607_21014.desiredFileBit`: downstream and upstream query subvectors, full
  per-server query vector, downstream/upstream decomposition equivalence, server XOR response, and
  target file bit.
* `Papers.arxiv_2607_21014.sum_response_eq_desiredFileBit`,
  `Papers.arxiv_2607_21014.condEntropyBits_desiredFileBit_eq_zero`: deterministic recovery
  $\bigoplus_{n \in \mathcal{V}} A_n = W_\theta$ and vanishing conditional Shannon entropy
  $H(W_\theta \mid Q_{[\mathcal{V}]}, A_{[\mathcal{V}]}) = 0$.
* `Papers.arxiv_2607_21014.miLeakage`,
  `Papers.arxiv_2607_21014.IsMIPrivate`,
  `Papers.arxiv_2607_21014.maxLeakage`,
  `Papers.arxiv_2607_21014.IsMaxPrivate`,
  `Papers.arxiv_2607_21014.IsStrictlyPrivate`,
  `Papers.arxiv_2607_21014.expectedDownload`,
  `Papers.arxiv_2607_21014.rate`: per-server mutual information leakage, per-server maximal
  leakage, $\varepsilon$-privacy and strict privacy predicates, expected total download, and rate.

## Source correspondence

* Section II-A (`subsec:system_model`, `subsec:pir_protocol`, equations `eq:server_response`,
  `eq:correctness`, `eq:rate`) of `main.tex`: storage model, server
  responses, correctness criterion, expected download, and PIR rate.
* Section II-B (`subsec:privacy`, equation `eq:strict_privacy`, Definitions 1 `def:mi_leakage` and
  2 `def:max_leakage`) of `main.tex`: strict privacy, mutual
  information leakage, and maximal leakage.
* Section II-C1 (`subsec:preliminaryindepsetsandquerynotation`, equation `eq:query_decomp`) and
  Section III-A (`subsec:scheme`, equations `eq:step1`, `eq:downstream`, `eq:upstream`,
  Proposition 1 `prop:correctness`) of `main.tex`: biased query
  generation, query decomposition, and protocol correctness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_21014

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory PaperLib

/-! ### Base-2 binary Shannon entropy -/

/-- Binary Shannon entropy $H_b(p)$ measured in bits (`Real.binEntropy p / Real.log 2`). -/
noncomputable def binEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

theorem binEntropyBits_def (p : ℝ) :
    binEntropyBits p = Real.binEntropy p / Real.log 2 := by
  rfl

@[simp]
theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by
  simp [binEntropyBits_def]

@[simp]
theorem binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits_def]

@[simp]
theorem binEntropyBits_two_inv : binEntropyBits 2⁻¹ = 1 := by
  rw [binEntropyBits_def, Real.binEntropy_two_inv, div_self (Real.log_pos one_lt_two).ne']

theorem binEntropyBits_half : binEntropyBits (1 / 2) = 1 := by
  simp

theorem binEntropyBits_one_sub (p : ℝ) :
    binEntropyBits (1 - p) = binEntropyBits p := by
  rw [binEntropyBits_def, binEntropyBits_def, Real.binEntropy_one_sub]

theorem binEntropyBits_eq_neg_mul_logb (p : ℝ) :
    binEntropyBits p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  rw [binEntropyBits_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog, Real.logb, Real.logb]
  ring

theorem binEntropyBits_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    0 ≤ binEntropyBits p :=
  div_nonneg (Real.binEntropy_nonneg hp.1 hp.2) (Real.log_pos one_lt_two).le

/-! ### Finite discrete sample space and protocol probability measure -/

/-- Sample-space outcome $\omega = (\theta, W, C)$ of the unit-subpacketization G-WPIR protocol on
a finite simple graph `G`, consisting of the desired file edge $\theta \in \mathcal{E}$, the stored
file bits $W : \mathcal{E} \to \mathbb{F}_2$, and the private client coins
$C : \mathcal{V} \to \mathbb{F}_2$. -/
@[ext]
structure ProtocolOutcome {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] where
  /-- Target file index $\theta \in \mathcal{E}$ requested by the client. -/
  desiredEdge : ↥G.edgeFinset
  /-- Independent uniformly distributed stored file bits $W \in \mathbb{F}_2^{\mathcal{E}}$. -/
  storedFile : ↥G.edgeFinset → ZMod 2
  /-- Independent biased client coins $C \in \mathbb{F}_2^{\mathcal{V}}$. -/
  clientCoin : V → ZMod 2

section OutcomeEquiv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical equivalence between `ProtocolOutcome G` and the product of its three coordinates. -/
def protocolOutcomeEquiv (G : SimpleGraph V) [DecidableRel G.Adj] :
    ProtocolOutcome G ≃ ↥G.edgeFinset × (↥G.edgeFinset → ZMod 2) × (V → ZMod 2) where
  toFun ω := (ω.desiredEdge, ω.storedFile, ω.clientCoin)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv ω := by cases ω; rfl
  right_inv t := by rcases t with ⟨_, _, _⟩; rfl

end OutcomeEquiv

section SampleSpaceHelpers

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Finite type instance on `ProtocolOutcome G`. -/
instance instFintypeProtocolOutcome : Fintype (ProtocolOutcome G) :=
  Fintype.ofEquiv _ (protocolOutcomeEquiv G).symm

/-- Decidable equality instance on `ProtocolOutcome G`. -/
instance instDecidableEqProtocolOutcome : DecidableEq (ProtocolOutcome G) :=
  Equiv.decidableEq (protocolOutcomeEquiv G)

/-- Discrete measurable space instance on `ProtocolOutcome G`. -/
instance instMeasurableSpaceProtocolOutcome : MeasurableSpace (ProtocolOutcome G) := ⊤

/-- Discrete measurable singletons instance on `ProtocolOutcome G`. -/
instance instDiscreteMeasurableSpaceProtocolOutcome :
    DiscreteMeasurableSpace (ProtocolOutcome G) :=
  ⟨fun _ ↦ trivial⟩

/-- Decomposition of a sum over `ProtocolOutcome G` into iterated sums over $(\theta, W, C)$. -/
theorem sum_protocolOutcome {M : Type*} [AddCommMonoid M] (f : ProtocolOutcome G → M) :
    (∑ ω : ProtocolOutcome G, f ω) =
      ∑ e : ↥G.edgeFinset, ∑ W : ↥G.edgeFinset → ZMod 2, ∑ c : V → ZMod 2, f ⟨e, W, c⟩ := by
  rw [← (protocolOutcomeEquiv G).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ b : ZMod 2, f b) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma card_storedFile :
    Fintype.card (↥G.edgeFinset → ZMod 2) = 2 ^ G.edgeFinset.card := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]

private lemma sum_prod_coin_ennreal {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (∑ c : V → ZMod 2, ∏ v : V,
        (if c v = 0 then ENNReal.ofReal p else ENNReal.ofReal (1 - p))) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : V) (b : ZMod 2) ↦
    if b = 0 then ENNReal.ofReal p else ENNReal.ofReal (1 - p))]
  refine Finset.prod_eq_one fun v _ ↦ ?_
  rw [sum_zmod2]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [↓reduceIte, h10, ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2),
    add_sub_cancel, ENNReal.ofReal_one]

end SampleSpaceHelpers

section ProtocolLaw

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hasSum_protocolPMFWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    HasSum (fun ω : ProtocolOutcome G ↦
      (G.edgeFinset.card : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ G.edgeFinset.card)⁻¹ *
        ∏ v : V, (if ω.clientCoin v = 0 then ENNReal.ofReal p else ENNReal.ofReal (1 - p))) 1 := by
  suffices hsum :
      (∑ ω : ProtocolOutcome G,
        (G.edgeFinset.card : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ G.edgeFinset.card)⁻¹ *
          ∏ v : V,
            (if ω.clientCoin v = 0 then ENNReal.ofReal p else ENNReal.ofReal (1 - p))) = 1 by
    rw [← hsum]
    exact hasSum_fintype _
  rw [sum_protocolOutcome]
  simp only [Finset.sum_const, Finset.card_univ, card_storedFile, Fintype.card_coe, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum, sum_prod_coin_ennreal hp, mul_one]
  have hK0 : (G.edgeFinset.card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne'
  have hKtop : (G.edgeFinset.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h20 : (2 : ℝ≥0∞) ^ G.edgeFinset.card ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2top : (2 : ℝ≥0∞) ^ G.edgeFinset.card ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [← mul_assoc, ← mul_assoc, mul_assoc (G.edgeFinset.card : ℝ≥0∞)
      ((2 : ℝ≥0∞) ^ G.edgeFinset.card) _,
    mul_comm ((2 : ℝ≥0∞) ^ G.edgeFinset.card) (G.edgeFinset.card : ℝ≥0∞)⁻¹,
    ← mul_assoc (G.edgeFinset.card : ℝ≥0∞) (G.edgeFinset.card : ℝ≥0∞)⁻¹,
    ENNReal.mul_inv_cancel hK0 hKtop, one_mul, ENNReal.mul_inv_cancel h20 h2top]

/-- Joint probability mass function of $(\theta, W, C)$ on `ProtocolOutcome G` for a graph with at
least one edge and coin parameter $p \in [0, 1]$. -/
noncomputable def protocolPMF (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (p : ℝ) (hp : p ∈ Set.Icc 0 1) : PMF (ProtocolOutcome G) :=
  ⟨fun ω ↦ (G.edgeFinset.card : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ G.edgeFinset.card)⁻¹ *
      ∏ v : V, (if ω.clientCoin v = 0 then ENNReal.ofReal p else ENNReal.ofReal (1 - p)),
    hasSum_protocolPMFWeight G hE hp⟩

@[simp]
theorem protocolPMF_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (p : ℝ) (hp : p ∈ Set.Icc 0 1) (ω : ProtocolOutcome G) :
    protocolPMF G hE p hp ω =
      (G.edgeFinset.card : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ G.edgeFinset.card)⁻¹ *
        ∏ v : V, (if ω.clientCoin v = 0 then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) := by
  rfl

theorem toReal_protocolPMF_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (ω : ProtocolOutcome G) :
    (protocolPMF G hE p hp ω).toReal =
      (G.edgeFinset.card : ℝ)⁻¹ * ((2 : ℝ) ^ G.edgeFinset.card)⁻¹ *
        ∏ v : V, (if ω.clientCoin v = 0 then p else 1 - p) := by
  rw [protocolPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_ofReal hp.1
  · exact ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)

/-- Joint measure on `ProtocolOutcome G` induced by `protocolPMF` when `G.edgeFinset.Nonempty` and
`p ∈ Set.Icc 0 1` (and the zero measure outside this domain). -/
noncomputable def protocolMeasure (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    Measure (ProtocolOutcome G) := by
  classical
  exact if h : G.edgeFinset.Nonempty ∧ p ∈ Set.Icc 0 1 then
    (protocolPMF G h.1 p h.2).toMeasure
  else 0

end ProtocolLaw

section SampleSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem protocolMeasure_eq_toMeasure (hE : G.edgeFinset.Nonempty) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) :
    protocolMeasure G p = (protocolPMF G hE p hp).toMeasure := by
  classical
  simp [protocolMeasure, hE, hp]

theorem isProbabilityMeasure_protocolMeasure (hE : G.edgeFinset.Nonempty) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (protocolMeasure G p) := by
  rw [protocolMeasure_eq_toMeasure hE hp]
  infer_instance

theorem protocolMeasure_real_singleton (hE : G.edgeFinset.Nonempty) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (ω : ProtocolOutcome G) :
    (protocolMeasure G p).real {ω} =
      (G.edgeFinset.card : ℝ)⁻¹ * ((2 : ℝ) ^ G.edgeFinset.card)⁻¹ *
        ∏ v : V, (if ω.clientCoin v = 0 then p else 1 - p) := by
  rw [protocolMeasure_eq_toMeasure hE hp, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
    toReal_protocolPMF_apply G hE hp ω]

/-- Expansion of `(protocolMeasure G p).real S` as a finite sum over `ProtocolOutcome G`. -/
theorem protocolMeasure_real_eq_sum (hE : G.edgeFinset.Nonempty) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (S : Set (ProtocolOutcome G)) [DecidablePred (· ∈ S)] :
    (protocolMeasure G p).real S =
      ∑ ω : ProtocolOutcome G, if ω ∈ S then (protocolMeasure G p).real {ω} else 0 := by
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  conv_lhs =>
    rw [show S = ((Finset.univ.filter (· ∈ S) : Finset (ProtocolOutcome G)) :
      Set (ProtocolOutcome G)) by ext ω; simp]
  rw [Measure.real, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top (protocolMeasure G p) _, Finset.sum_filter]
  rfl

/-! ### Queries, decomposition equivalence, and server responses -/

/-- Downstream query subvector $Q_n^{\downarrow} \in \mathbb{F}_2^{d_n^{\downarrow}}$ sent to
server `n`, repeating the client coin `ω.clientCoin n` across all downstream edges of `n`. -/
noncomputable def queryDown (P : SeqIndepPartition G) (n : V) (ω : ProtocolOutcome G) :
    ↥(P.downstreamNeighbors n) → ZMod 2 :=
  fun _ ↦ ω.clientCoin n

theorem queryDown_def (P : SeqIndepPartition G) (n : V) (ω : ProtocolOutcome G) :
    queryDown P n ω = fun _ ↦ ω.clientCoin n := by
  rfl

@[simp]
theorem queryDown_apply (P : SeqIndepPartition G) (n : V) (ω : ProtocolOutcome G)
    (m : ↥(P.downstreamNeighbors n)) :
    queryDown P n ω m = ω.clientCoin n := by
  rfl

/-- Upstream query subvector $Q_n^{\uparrow} \in \mathbb{F}_2^{U_n}$ sent to server `n`, setting
the bit on each upstream neighbor `m` to $C_m \oplus \mathbf{1}[\theta = \{m, n\}]$. -/
noncomputable def queryUp (P : SeqIndepPartition G) (n : V) (ω : ProtocolOutcome G) :
    ↥(P.upstreamNeighbors n) → ZMod 2 :=
  fun m ↦ ω.clientCoin m.1 + if (ω.desiredEdge : Sym2 V) = s(m.1, n) then 1 else 0

theorem queryUp_def (P : SeqIndepPartition G) (n : V) (ω : ProtocolOutcome G) :
    queryUp P n ω =
      fun m ↦ ω.clientCoin m.1 + if (ω.desiredEdge : Sym2 V) = s(m.1, n) then 1 else 0 := by
  rfl

@[simp]
theorem queryUp_apply (P : SeqIndepPartition G) (n : V) (ω : ProtocolOutcome G)
    (m : ↥(P.upstreamNeighbors n)) :
    queryUp P n ω m =
      ω.clientCoin m.1 + if (ω.desiredEdge : Sym2 V) = s(m.1, n) then 1 else 0 := by
  rfl

/-- Complete query vector $Q_n \in \mathbb{F}_2^{d_n}$ transmitted to server `n`. -/
noncomputable def query (P : SeqIndepPartition G) (n : V) (ω : ProtocolOutcome G) :
    ↥(G.neighborFinset n) → ZMod 2 :=
  fun m ↦
    if P.partIdx n < P.partIdx m.1 then
      ω.clientCoin n
    else
      ω.clientCoin m.1 + if (ω.desiredEdge : Sym2 V) = s(m.1, n) then 1 else 0

theorem query_def (P : SeqIndepPartition G) (n : V) (ω : ProtocolOutcome G) :
    query P n ω =
      fun m ↦
        if P.partIdx n < P.partIdx m.1 then
          ω.clientCoin n
        else
          ω.clientCoin m.1 + if (ω.desiredEdge : Sym2 V) = s(m.1, n) then 1 else 0 := by
  rfl

@[simp]
theorem query_apply (P : SeqIndepPartition G) (n : V) (ω : ProtocolOutcome G)
    (m : ↥(G.neighborFinset n)) :
    query P n ω m =
      if P.partIdx n < P.partIdx m.1 then
        ω.clientCoin n
      else
        ω.clientCoin m.1 + if (ω.desiredEdge : Sym2 V) = s(m.1, n) then 1 else 0 := by
  rfl

/-- Canonical equivalence decomposing a query vector at server `n` into its downstream and upstream
subvectors. -/
noncomputable def queryDecompEquiv (P : SeqIndepPartition G) (n : V) :
    (↥(G.neighborFinset n) → ZMod 2) ≃
      (↥(P.downstreamNeighbors n) → ZMod 2) × (↥(P.upstreamNeighbors n) → ZMod 2) where
  toFun q :=
    (fun m ↦ q ⟨m.1, (G.mem_neighborFinset n m.1).mpr (P.mem_downstreamNeighbors_iff.mp m.2).1⟩,
     fun m ↦ q ⟨m.1, (G.mem_neighborFinset n m.1).mpr (P.mem_upstreamNeighbors_iff.mp m.2).1⟩)
  invFun p m :=
    if h : P.partIdx n < P.partIdx m.1 then
      p.1 ⟨m.1, P.mem_downstreamNeighbors_iff.mpr ⟨(G.mem_neighborFinset n m.1).mp m.2, h⟩⟩
    else
      p.2 ⟨m.1, P.mem_upstreamNeighbors_iff.mpr
        ⟨(G.mem_neighborFinset n m.1).mp m.2,
          lt_of_le_of_ne (not_lt.mp h)
            (P.partIdx_ne_of_adj ((G.mem_neighborFinset n m.1).mp m.2).symm)⟩⟩
  left_inv q := by
    funext m
    dsimp only
    split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨qd, qu⟩
    ext m
    · have hm : P.partIdx n < P.partIdx m.1 := (P.mem_downstreamNeighbors_iff.mp m.2).2
      dsimp only
      simp [hm]
    · have hm : ¬ P.partIdx n < P.partIdx m.1 :=
        not_lt_of_gt (P.mem_upstreamNeighbors_iff.mp m.2).2
      dsimp only
      simp [hm]

@[simp]
theorem queryDecompEquiv_zero (P : SeqIndepPartition G) (n : V) :
    queryDecompEquiv P n 0 = (0, 0) := by
  rfl

@[simp]
theorem queryDecompEquiv_query (P : SeqIndepPartition G) (n : V) (ω : ProtocolOutcome G) :
    queryDecompEquiv P n (query P n ω) = (queryDown P n ω, queryUp P n ω) := by
  ext m
  · have hm : P.partIdx n < P.partIdx m.1 := (P.mem_downstreamNeighbors_iff.mp m.2).2
    simp [queryDecompEquiv, hm]
  · have hm : ¬ P.partIdx n < P.partIdx m.1 :=
      not_lt_of_gt (P.mem_upstreamNeighbors_iff.mp m.2).2
    simp [queryDecompEquiv, hm]

theorem query_eq_iff_queryDown_eq_and_queryUp_eq (P : SeqIndepPartition G) (n : V)
    (ω : ProtocolOutcome G) (q : ↥(G.neighborFinset n) → ZMod 2) :
    query P n ω = q ↔
      queryDown P n ω = (queryDecompEquiv P n q).1 ∧
        queryUp P n ω = (queryDecompEquiv P n q).2 := by
  rw [← (queryDecompEquiv P n).injective.eq_iff, queryDecompEquiv_query, Prod.ext_iff]

theorem query_eq_zero_iff (P : SeqIndepPartition G) (n : V) (ω : ProtocolOutcome G) :
    query P n ω = 0 ↔ queryDown P n ω = 0 ∧ queryUp P n ω = 0 := by
  simpa using query_eq_iff_queryDown_eq_and_queryUp_eq P n ω 0

/-- Linear XOR response $A_n = \bigoplus_{m \in N(n)} Q_n(m)\, W_{\{n, m\}}$ computed by server
`n` from its incident stored files. -/
noncomputable def response (P : SeqIndepPartition G) (n : V) (ω : ProtocolOutcome G) : ZMod 2 :=
  ∑ m : ↥(G.neighborFinset n),
    query P n ω m *
      ω.storedFile ⟨s(n, m.1), G.mem_edgeFinset.mpr ((G.mem_neighborFinset n m.1).mp m.2)⟩

theorem response_def (P : SeqIndepPartition G) (n : V) (ω : ProtocolOutcome G) :
    response P n ω =
      ∑ m : ↥(G.neighborFinset n),
        query P n ω m *
          ω.storedFile ⟨s(n, m.1), G.mem_edgeFinset.mpr ((G.mem_neighborFinset n m.1).mp m.2)⟩ := by
  rfl

@[simp]
theorem response_of_query_eq_zero {P : SeqIndepPartition G} {n : V} {ω : ProtocolOutcome G}
    (hq : query P n ω = 0) :
    response P n ω = 0 := by
  rw [response_def, hq]
  simp

/-- The desired file bit $W_\theta$ requested by the client. -/
def desiredFileBit (ω : ProtocolOutcome G) : ZMod 2 :=
  ω.storedFile ω.desiredEdge

theorem desiredFileBit_def :
    (desiredFileBit : ProtocolOutcome G → ZMod 2) = fun ω ↦ ω.storedFile ω.desiredEdge := by
  rfl

@[simp]
theorem desiredFileBit_apply (ω : ProtocolOutcome G) :
    desiredFileBit ω = ω.storedFile ω.desiredEdge := by
  rfl

/-! ### Deterministic and information-theoretic protocol correctness -/

private lemma sum_subtype_finset {M : Type*} [AddCommMonoid M] (s : Finset V)
    (g : ∀ x ∈ s, M) :
    (∑ x : ↥s, g x.1 x.2) = ∑ x : V, if hx : x ∈ s then g x hx else 0 := by
  let F : V → M := fun x ↦ if hx : x ∈ s then g x hx else 0
  have hsub : (∑ x : V, F x) = ∑ x ∈ s, F x :=
    (Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ by simp [F, hx]).symm
  rw [hsub, ← Finset.sum_attach s F]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only [F]
  split_ifs with hx
  · rfl
  · exact absurd x.2 hx

/-- Deterministic protocol correctness: the XOR sum of all server responses recovers the client's
desired file bit $W_\theta$. -/
theorem sum_response_eq_desiredFileBit (P : SeqIndepPartition G) (ω : ProtocolOutcome G) :
    (∑ n : V, response P n ω) = desiredFileBit ω := by
  let D : V → V → ZMod 2 := fun u v ↦
    if h : G.Adj u v ∧ P.partIdx u < P.partIdx v then
      ω.clientCoin u * ω.storedFile ⟨s(u, v), G.mem_edgeFinset.mpr h.1⟩
    else 0
  let U : V → V → ZMod 2 := fun n m ↦
    if h : G.Adj n m ∧ P.partIdx m < P.partIdx n then
      (ω.clientCoin m + if (ω.desiredEdge : Sym2 V) = s(m, n) then 1 else 0) *
        ω.storedFile ⟨s(m, n), G.mem_edgeFinset.mpr h.1.symm⟩
    else 0
  have hresp : ∀ n : V, response P n ω = ∑ m : V, (D n m + U n m) := by
    intro n
    rw [response_def, sum_subtype_finset (G.neighborFinset n)
      (fun m hm ↦ query P n ω ⟨m, hm⟩ *
        ω.storedFile ⟨s(n, m), G.mem_edgeFinset.mpr ((G.mem_neighborFinset n m).mp hm)⟩)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hadj : G.Adj n m
    · have hmem : m ∈ G.neighborFinset n := (G.mem_neighborFinset n m).mpr hadj
      by_cases hlt : P.partIdx n < P.partIdx m
      · have hnot : ¬ P.partIdx m < P.partIdx n := not_lt_of_gt hlt
        simp [D, U, hmem, hadj, hlt, hnot]
      · have hgt : P.partIdx m < P.partIdx n :=
          lt_of_le_of_ne (not_lt.mp hlt) (P.partIdx_ne_of_adj hadj.symm)
        have hswap : (⟨s(n, m), G.mem_edgeFinset.mpr hadj⟩ : ↥G.edgeFinset) =
            ⟨s(m, n), G.mem_edgeFinset.mpr hadj.symm⟩ := Subtype.ext Sym2.eq_swap
        simp [D, U, hmem, hadj, hlt, hgt, hswap]
    · have hmem : m ∉ G.neighborFinset n := mt (G.mem_neighborFinset n m).mp hadj
      simp [D, U, hmem, hadj]
  have hpair : ∀ u v : V,
      D u v + U v u =
        if (G.Adj u v ∧ P.partIdx u < P.partIdx v) ∧ (ω.desiredEdge : Sym2 V) = s(u, v) then
          desiredFileBit ω
        else 0 := by
    intro u v
    by_cases h : G.Adj u v ∧ P.partIdx u < P.partIdx v
    · have hvu : G.Adj v u ∧ P.partIdx u < P.partIdx v := ⟨h.1.symm, h.2⟩
      dsimp only [D, U]
      rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true hvu), ← add_mul,
        ← add_assoc, zmod2_add_self, zero_add]
      by_cases heq : (ω.desiredEdge : Sym2 V) = s(u, v)
      · have hsub : (⟨s(u, v), G.mem_edgeFinset.mpr h.1⟩ : ↥G.edgeFinset) = ω.desiredEdge :=
          Subtype.ext heq.symm
        simp [h, heq, hsub]
      · simp [h, heq]
    · have hvu : ¬ (G.Adj v u ∧ P.partIdx u < P.partIdx v) := fun h' ↦ h ⟨h'.1.symm, h'.2⟩
      simp [D, U, h, hvu]
  calc
    (∑ n : V, response P n ω)
        = ∑ n : V, ∑ m : V, (D n m + U n m) := Finset.sum_congr rfl fun n _ ↦ hresp n
    _ = (∑ u : V, ∑ v : V, D u v) + ∑ n : V, ∑ m : V, U n m := by
          simp_rw [Finset.sum_add_distrib]
    _ = (∑ u : V, ∑ v : V, D u v) + ∑ u : V, ∑ v : V, U v u := by
          rw [Finset.sum_comm (f := fun n m ↦ U n m)]
    _ = ∑ u : V, ∑ v : V, (D u v + U v u) := by
          simp_rw [← Finset.sum_add_distrib]
    _ = ∑ x : V × V,
          if (G.Adj x.1 x.2 ∧ P.partIdx x.1 < P.partIdx x.2) ∧
              (ω.desiredEdge : Sym2 V) = s(x.1, x.2) then
            desiredFileBit ω
          else 0 := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hpair u v
    _ = desiredFileBit ω := by
          obtain ⟨e₀, he₀, hdes⟩ : ∃ e₀, ∃ he₀ : e₀ ∈ G.edgeFinset,
              ω.desiredEdge = ⟨e₀, he₀⟩ := ⟨ω.desiredEdge.1, ω.desiredEdge.2, rfl⟩
          rw [desiredFileBit_apply, hdes]
          induction e₀ using Sym2.ind with
          | _ a b =>
            have hadj : G.Adj a b := G.mem_edgeFinset.mp he₀
            have eval_single : ∀ u₀ v₀ : V,
                G.Adj u₀ v₀ → P.partIdx u₀ < P.partIdx v₀ → s(a, b) = s(u₀, v₀) →
                (∑ x : V × V,
                  if (G.Adj x.1 x.2 ∧ P.partIdx x.1 < P.partIdx x.2) ∧
                      s(a, b) = s(x.1, x.2) then
                    ω.storedFile ⟨s(a, b), he₀⟩
                  else 0) = ω.storedFile ⟨s(a, b), he₀⟩ := by
              intro u₀ v₀ hadj₀ hlt₀ hs₀
              rw [Finset.sum_eq_single (u₀, v₀)]
              · simp [hadj₀, hlt₀, hs₀]
              · rintro ⟨u, v⟩ _ hne
                refine ite_eq_right_iff.mpr fun hcond ↦ absurd ?_ hne
                have hsym : s(u₀, v₀) = s(u, v) := hs₀.symm.trans hcond.2
                rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rfl
                · exact absurd hcond.1.2 (not_lt_of_gt hlt₀)
              · intro hmem
                exact absurd (Finset.mem_univ _) hmem
            rcases lt_or_gt_of_ne (P.partIdx_ne_of_adj hadj) with hlt | hgt
            · exact eval_single a b hadj hlt rfl
            · exact eval_single b a hadj.symm hgt Sym2.eq_swap

/-- Information-theoretic protocol correctness: conditioned on all transmitted queries and received
responses, the conditional Shannon entropy (in bits) of the desired file bit vanishes. -/
theorem condEntropyBits_desiredFileBit_eq_zero (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    InformationTheory.condEntropyRVReal desiredFileBit
      (fun ω ↦ (fun n ↦ query P n ω, fun n ↦ response P n ω))
      (protocolMeasure G p) / Real.log 2 = 0 := by
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  let obs : ProtocolOutcome G → (∀ n : V, ↥(G.neighborFinset n) → ZMod 2) × (V → ZMod 2) :=
    fun ω ↦ (fun n ↦ query P n ω, fun n ↦ response P n ω)
  let dec : (∀ n : V, ↥(G.neighborFinset n) → ZMod 2) × (V → ZMod 2) → ZMod 2 :=
    fun z ↦ ∑ n : V, z.2 n
  have hrec : (desiredFileBit : ProtocolOutcome G → ZMod 2) = dec ∘ obs := by
    funext ω
    exact (sum_response_eq_desiredFileBit P ω).symm
  have hdec : Measurable dec := Measurable.of_discrete
  have hobs : AEMeasurable obs (protocolMeasure G p) := Measurable.of_discrete.aemeasurable
  rw [hrec, InformationTheory.condEntropyRVReal_comp_self hdec hobs, zero_div]

/-! ### Per-server leakage metrics, privacy predicates, download, and rate -/

/-- Per-server mutual information leakage $\varepsilon_n^{\mathrm{MI}} = I(\theta; Q_n, A_n)$ at
server `n`, measured in bits. -/
noncomputable def miLeakage (P : SeqIndepPartition G) (p : ℝ) (n : V) : ℝ :=
  (@InformationTheory.mutualInfoRV ↥G.edgeFinset
    ((↥(G.neighborFinset n) → ZMod 2) × ZMod 2) (ProtocolOutcome G)
    ⊤ inferInstance inferInstance ProtocolOutcome.desiredEdge
    (fun ω ↦ (query P n ω, response P n ω)) (protocolMeasure G p)).toReal / Real.log 2

theorem miLeakage_def (P : SeqIndepPartition G) (p : ℝ) (n : V) :
    miLeakage P p n =
      (@InformationTheory.mutualInfoRV ↥G.edgeFinset
        ((↥(G.neighborFinset n) → ZMod 2) × ZMod 2) (ProtocolOutcome G)
        ⊤ inferInstance inferInstance ProtocolOutcome.desiredEdge
        (fun ω ↦ (query P n ω, response P n ω)) (protocolMeasure G p)).toReal / Real.log 2 := by
  rfl

/-- Predicate asserting that the protocol is $\varepsilon$-MI-private across all servers. -/
def IsMIPrivate (P : SeqIndepPartition G) (p ε : ℝ) : Prop :=
  ∀ n : V, miLeakage P p n ≤ ε

theorem isMIPrivate_def (P : SeqIndepPartition G) (p ε : ℝ) :
    IsMIPrivate P p ε = ∀ n : V, miLeakage P p n ≤ ε := by
  rfl

@[simp]
theorem isMIPrivate_iff (P : SeqIndepPartition G) (p ε : ℝ) :
    IsMIPrivate P p ε ↔ ∀ n : V, miLeakage P p n ≤ ε := by
  rfl

/-- Per-server maximal leakage $\varepsilon_n^{\mathrm{max}} = \mathcal{L}(\theta \to Q_n)$ at
server `n`, measured in bits. -/
noncomputable def maxLeakage (P : SeqIndepPartition G) (p : ℝ) (n : V) : ℝ :=
  InformationTheory.maximalLeakageRV ProtocolOutcome.desiredEdge (query P n)
    (protocolMeasure G p) / Real.log 2

theorem maxLeakage_def (P : SeqIndepPartition G) (p : ℝ) (n : V) :
    maxLeakage P p n =
      InformationTheory.maximalLeakageRV ProtocolOutcome.desiredEdge (query P n)
        (protocolMeasure G p) / Real.log 2 := by
  rfl

/-- Predicate asserting that the protocol is $\varepsilon$-maximally-private across all servers. -/
def IsMaxPrivate (P : SeqIndepPartition G) (p ε : ℝ) : Prop :=
  ∀ n : V, maxLeakage P p n ≤ ε

theorem isMaxPrivate_def (P : SeqIndepPartition G) (p ε : ℝ) :
    IsMaxPrivate P p ε = ∀ n : V, maxLeakage P p n ≤ ε := by
  rfl

@[simp]
theorem isMaxPrivate_iff (P : SeqIndepPartition G) (p ε : ℝ) :
    IsMaxPrivate P p ε ↔ ∀ n : V, maxLeakage P p n ≤ ε := by
  rfl

/-- Strict (perfect information-theoretic) privacy predicate requiring zero MI leakage at every
server. -/
def IsStrictlyPrivate (P : SeqIndepPartition G) (p : ℝ) : Prop :=
  ∀ n : V, miLeakage P p n = 0

theorem isStrictlyPrivate_def (P : SeqIndepPartition G) (p : ℝ) :
    IsStrictlyPrivate P p = ∀ n : V, miLeakage P p n = 0 := by
  rfl

@[simp]
theorem isStrictlyPrivate_iff (P : SeqIndepPartition G) (p : ℝ) :
    IsStrictlyPrivate P p ↔ ∀ n : V, miLeakage P p n = 0 := by
  rfl

/-- Expected total download $\mathbb{E}[D] = \sum_{n \in \mathcal{V}} H(A_n \mid Q_n)$ across all
servers, measured in bits. -/
noncomputable def expectedDownload (P : SeqIndepPartition G) (p : ℝ) : ℝ :=
  ∑ n : V,
    InformationTheory.condEntropyRVReal (response P n) (query P n)
      (protocolMeasure G p) / Real.log 2

theorem expectedDownload_def (P : SeqIndepPartition G) (p : ℝ) :
    expectedDownload P p =
      ∑ n : V,
        InformationTheory.condEntropyRVReal (response P n) (query P n)
          (protocolMeasure G p) / Real.log 2 := by
  rfl

/-- Unit-subpacketization retrieval rate $R = 1 / \mathbb{E}[D]$ of the G-WPIR protocol. -/
noncomputable def rate (P : SeqIndepPartition G) (p : ℝ) : ℝ :=
  1 / expectedDownload P p

theorem rate_def (P : SeqIndepPartition G) (p : ℝ) :
    rate P p = 1 / expectedDownload P p := by
  rfl

end SampleSpace

end Papers.arxiv_2607_21014
