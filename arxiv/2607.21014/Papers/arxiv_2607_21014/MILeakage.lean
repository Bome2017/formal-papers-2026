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

public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2607_21014.Protocol

/-!
# Mutual Information Leakage Reduction and Exact Formula

This module formalizes the mutual information (MI) leakage analysis of the biased
unit-subpacketization G-WPIR protocol (`arXiv:2607.21014v1`), reducing $I(\theta; Q_n, A_n)$ to
$I(\theta; Q_n)$ and $I(\theta; Q_n^{\uparrow})$, deriving the Hamming-weight marginal formula
(`upWeightProb`) and conditional entropy $H(Q_n^{\uparrow} \mid \theta) = U_n H_b(p)$, and proving
the MI leakage half of Theorem 1. Boundary regimes ($p = 1/2$, $p = 1$) and bias monotonicity are
proved in `Papers.arxiv_2607_21014.MIMonotonicity`. All results in this module rely solely on
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_21014.miLeakage_eq_mutualInfo_query`,
  `Papers.arxiv_2607_21014.miLeakage_eq_mutualInfo_queryUp`,
  `Papers.arxiv_2607_21014.miLeakage_nonneg`: reduction of per-server MI leakage from
  $(Q_n, A_n)$ to $Q_n$ and $Q_n^{\uparrow}$ via conditional independence and chain rule.
* `Papers.arxiv_2607_21014.miLeakage_eq_zero_of_mem_firstPart`: zero MI leakage at servers in
  the first independent set $\mathcal{I}_1$.
* `Papers.arxiv_2607_21014.noHitUpProb`,
  `Papers.arxiv_2607_21014.hitUpProb`,
  `Papers.arxiv_2607_21014.hammingNorm_add_single_one`,
  `Papers.arxiv_2607_21014.marginalUpProb`,
  `Papers.arxiv_2607_21014.prob_queryUp_eq_marginalUpProb`,
  `Papers.arxiv_2607_21014.queryUpEntropyBits`,
  `Papers.arxiv_2607_21014.queryUpEntropyBits_eq_sum_neg_mul_logb`,
  `Papers.arxiv_2607_21014.condEntropyBits_queryUp_eq`: Hamming-weight marginal distribution of
  $Q_n^{\uparrow}$ and conditional entropy $H(Q_n^{\uparrow} \mid \theta) = U_n H_b(p)$.
* `Papers.arxiv_2607_21014.miLeakage_eq_queryUpEntropyBits_sub`,
  `Papers.arxiv_2607_21014.miLeakage_eq_piecewise`,
  `Papers.arxiv_2607_21014.miLeakage_eq_of_mem_lastPart`,
  `Papers.arxiv_2607_21014.upWeightProb`,
  `Papers.arxiv_2607_21014.queryUpEntropyBits_eq_sum_choose`,
  `Papers.arxiv_2607_21014.miLeakage_eq_of_upstreamDeg_eq`: Theorem 1 per-server MI leakage
  formula and binomial-grouped equality depending only on `(K, U_n, p)`.

## Source correspondence

* Section II-C1 (`subsec:preliminaryindepsetsandquerynotation`), Theorem 1 (`thm:mi_rate`,
  equations `eq:mi_leakage`, `eq:H_up`), and Section IV-B (`subsec:mi_leakage`, equations
  `eq:chain_rule`, `eq:cond_entropy`, `eq:P0`, `eq:Pk`, `eq:hw_flip`, `eq:marginal`) of
  `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_21014

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

section MutualInfoReduction

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ b : ZMod 2, f b) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma zmod2_eq_zero_or_eq_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma measureReal_map_singleton {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure Ω) {f : Ω → α} (hf : AEMeasurable f μ) (a : α) :
    (μ.map f).real {a} = μ.real {ω | f ω = a} := by
  rw [Measure.real, Measure.map_apply_of_aemeasurable hf (measurableSet_singleton a),
    Measure.real]
  rfl

private lemma prob_queryDown_eq (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V)
    (qd : ↥(P.downstreamNeighbors n) → ZMod 2) :
    (protocolMeasure G p).real {ω | queryDown P n ω = qd} = downQueryProb P p n qd := by
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  have hpart : {ω : ProtocolOutcome G | queryDown P n ω = qd} =
      ⋃ qu : ↥(P.upstreamNeighbors n) → ZMod 2,
        {ω | queryDown P n ω = qd ∧ queryUp P n ω = qu} := by
    ext ω
    simp
  have hdisj : Pairwise fun qu₁ qu₂ : ↥(P.upstreamNeighbors n) → ZMod 2 ↦
      Disjoint {ω : ProtocolOutcome G | queryDown P n ω = qd ∧ queryUp P n ω = qu₁}
        {ω | queryDown P n ω = qd ∧ queryUp P n ω = qu₂} := by
    intro qu₁ qu₂ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  rw [hpart, Measure.real, measure_iUnion hdisj fun _ ↦ .of_discrete, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  change (∑ qu : ↥(P.upstreamNeighbors n) → ZMod 2,
    (protocolMeasure G p).real {ω | queryDown P n ω = qd ∧ queryUp P n ω = qu}) = _
  simp_rw [prob_queryDown_queryUp P hE hp n qd]
  rw [← Finset.mul_sum]
  have hsum : (∑ qu : ↥(P.upstreamNeighbors n) → ZMod 2,
      ∑ e : ↥G.edgeFinset, (G.edgeFinset.card : ℝ)⁻¹ * upQueryCondProb P p n e qu) = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_upQueryCondProb_eq_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    have hK0 : (G.edgeFinset.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne'
    exact inv_mul_cancel₀ hK0
  rw [hsum, mul_one]

private lemma prob_queryUp_eq_sum (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V)
    (qu : ↥(P.upstreamNeighbors n) → ZMod 2) :
    (protocolMeasure G p).real {ω | queryUp P n ω = qu} =
      ∑ e : ↥G.edgeFinset, (G.edgeFinset.card : ℝ)⁻¹ * upQueryCondProb P p n e qu := by
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  have hpart : {ω : ProtocolOutcome G | queryUp P n ω = qu} =
      ⋃ e : ↥G.edgeFinset, {ω | ω.desiredEdge = e ∧ queryUp P n ω = qu} := by
    ext ω
    simp
  have hdisj : Pairwise fun e₁ e₂ : ↥G.edgeFinset ↦
      Disjoint {ω : ProtocolOutcome G | ω.desiredEdge = e₁ ∧ queryUp P n ω = qu}
        {ω | ω.desiredEdge = e₂ ∧ queryUp P n ω = qu} := by
    intro e₁ e₂ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  rw [hpart, Measure.real, measure_iUnion hdisj fun _ ↦ .of_discrete, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  change (∑ e : ↥G.edgeFinset,
    (protocolMeasure G p).real {ω | ω.desiredEdge = e ∧ queryUp P n ω = qu}) = _
  exact Finset.sum_congr rfl fun e _ ↦ prob_desiredEdge_queryUp P hE hp n e qu

private lemma indepFun_of_prob_eq_mul {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [Finite β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hprod : ∀ a b, μ.real {ω | X ω = a ∧ Y ω = b} =
      μ.real {ω | X ω = a} * μ.real {ω | Y ω = b}) :
    X ⟂ᵢ[μ] Y := by
  refine (indepFun_iff_map_prod_eq_prod_map_map hX hY).mpr ?_
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  have hreal : (μ.map fun ω ↦ (X ω, Y ω)).real {(a, b)} =
      ((μ.map X).prod (μ.map Y)).real {(a, b)} := by
    have hprod_meas : ((μ.map X).prod (μ.map Y)).real {(a, b)} =
        (μ.map X).real {a} * (μ.map Y).real {b} := by
      rw [← Set.singleton_prod_singleton, Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
        ← Measure.real, ← Measure.real]
    rw [measureReal_map_singleton μ (hX.prodMk hY) (a, b), hprod_meas,
      measureReal_map_singleton μ hX a, measureReal_map_singleton μ hY b]
    simp_rw [Prod.ext_iff]
    exact hprod a b
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-- Reduction of per-server mutual information leakage from `(Q_n, A_n)` to the query vector
`Q_n`, using conditional independence of the response $A_n$ from $\theta$ given $Q_n$. -/
theorem miLeakage_eq_mutualInfo_query (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    miLeakage P p n =
      (@InformationTheory.mutualInfoRV ↥G.edgeFinset
        (↥(G.neighborFinset n) → ZMod 2) (ProtocolOutcome G)
        ⊤ inferInstance inferInstance ProtocolOutcome.desiredEdge
        (query P n) (protocolMeasure G p)).toReal / Real.log 2 := by
  let _ : MeasurableSpace ↥G.edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥G.edgeFinset := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  let θ : ProtocolOutcome G → ↥G.edgeFinset := ProtocolOutcome.desiredEdge
  let Q : ProtocolOutcome G → (↥(G.neighborFinset n) → ZMod 2) := query P n
  let A : ProtocolOutcome G → ZMod 2 := response P n
  let μ : Measure (ProtocolOutcome G) := protocolMeasure G p
  have hθ : AEMeasurable θ μ := Measurable.of_discrete.aemeasurable
  have hQ : AEMeasurable Q μ := Measurable.of_discrete.aemeasurable
  have hA : AEMeasurable A μ := Measurable.of_discrete.aemeasurable
  have hcmi : InformationTheory.condMutualInfoRVReal θ A Q μ = 0 := by
    rw [InformationTheory.condMutualInfoRVReal_eq_zero_iff hθ hA hQ]
    intro e a q
    have hs₁ : θ ⁻¹' {e} ∩ (A ⁻¹' {a} ∩ Q ⁻¹' {q}) =
        {ω | ω.desiredEdge = e ∧ query P n ω = q ∧ response P n ω = a} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        θ, A, Q]
      tauto
    have hs₃ : θ ⁻¹' {e} ∩ Q ⁻¹' {q} = {ω | ω.desiredEdge = e ∧ query P n ω = q} := rfl
    have hs₄ : A ⁻¹' {a} ∩ Q ⁻¹' {q} = {ω | query P n ω = q ∧ response P n ω = a} := by
      ext ω
      simp [A, Q, and_comm]
    have hs₂ : Q ⁻¹' {q} = {ω | query P n ω = q} := rfl
    rw [hs₁, hs₃, hs₄, hs₂, prob_desiredEdge_query_response P hE hp n e q a,
      prob_query_response P hE hp n q a]
    ring
  have hcmi_sym : InformationTheory.condMutualInfoRVReal A θ Q μ = 0 := by
    rw [InformationTheory.condMutualInfoRVReal_comm hA hθ hQ, hcmi]
  have hcond_eq : InformationTheory.condEntropyRVReal A (fun ω ↦ (θ ω, Q ω)) μ =
      InformationTheory.condEntropyRVReal A Q μ := by
    have hdrop := InformationTheory.condMutualInfoRVReal_eq_cond_sub hA hθ hQ
    linarith
  have hcond_swap : InformationTheory.condEntropyRVReal A (fun ω ↦ (Q ω, θ ω)) μ =
      InformationTheory.condEntropyRVReal A Q μ := by
    have heqv : InformationTheory.condEntropyRVReal A (fun ω ↦ (Q ω, θ ω)) μ =
        InformationTheory.condEntropyRVReal A (fun ω ↦ (θ ω, Q ω)) μ := by
      change InformationTheory.condEntropyRVReal A
        (MeasurableEquiv.prodComm ∘ fun ω ↦ (θ ω, Q ω)) μ = _
      exact InformationTheory.condEntropyRVReal_comp_equiv_right
        MeasurableEquiv.prodComm hA (hθ.prodMk hQ)
    exact heqv.trans hcond_eq
  have hjoint_ent : InformationTheory.shannonEntropyRVReal (fun ω ↦ (Q ω, A ω)) μ =
      InformationTheory.shannonEntropyRVReal Q μ + InformationTheory.condEntropyRVReal A Q μ :=
    InformationTheory.shannonEntropyRVReal_prod_eq_left hQ hA
  have hcond_joint : InformationTheory.condEntropyRVReal (fun ω ↦ (Q ω, A ω)) θ μ =
      InformationTheory.condEntropyRVReal Q θ μ + InformationTheory.condEntropyRVReal A Q μ := by
    have heqv : InformationTheory.condEntropyRVReal (fun ω ↦ (Q ω, A ω)) θ μ =
        InformationTheory.condEntropyRVReal (fun ω ↦ (A ω, Q ω)) θ μ := by
      change InformationTheory.condEntropyRVReal
        (MeasurableEquiv.prodComm ∘ fun ω ↦ (A ω, Q ω)) θ μ = _
      exact InformationTheory.condEntropyRVReal_comp_equiv_left
        MeasurableEquiv.prodComm (hA.prodMk hQ) hθ
    rw [heqv, InformationTheory.condEntropyRVReal_prod_left hA hQ hθ, hcond_swap]
  have hmi_eq : (InformationTheory.mutualInfoRV θ (fun ω ↦ (Q ω, A ω)) μ).toReal =
      (InformationTheory.mutualInfoRV θ Q μ).toReal := by
    rw [InformationTheory.mutualInfoRV_comm hθ (hQ.prodMk hA),
      InformationTheory.mutualInfoRV_comm hθ hQ,
      InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hQ.prodMk hA) hθ,
      InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hQ hθ,
      hjoint_ent, hcond_joint]
    ring
  rw [miLeakage_def]
  exact congrArg (· / Real.log 2) hmi_eq

/-- Chain-rule reduction of per-server MI leakage from the full query vector $Q_n$ to the
upstream query subvector $Q_n^{\uparrow}$, using independence of $Q_n^{\downarrow}$ from
$(\theta, Q_n^{\uparrow})$. -/
theorem miLeakage_eq_mutualInfo_queryUp (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    miLeakage P p n =
      (@InformationTheory.mutualInfoRV ↥G.edgeFinset
        (↥(P.upstreamNeighbors n) → ZMod 2) (ProtocolOutcome G)
        ⊤ inferInstance inferInstance ProtocolOutcome.desiredEdge
        (queryUp P n) (protocolMeasure G p)).toReal / Real.log 2 := by
  rw [miLeakage_eq_mutualInfo_query P hE hp n]
  let _ : MeasurableSpace ↥G.edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥G.edgeFinset := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  let θ : ProtocolOutcome G → ↥G.edgeFinset := ProtocolOutcome.desiredEdge
  let Q : ProtocolOutcome G → (↥(G.neighborFinset n) → ZMod 2) := query P n
  let Qd : ProtocolOutcome G → (↥(P.downstreamNeighbors n) → ZMod 2) := queryDown P n
  let Qu : ProtocolOutcome G → (↥(P.upstreamNeighbors n) → ZMod 2) := queryUp P n
  let μ : Measure (ProtocolOutcome G) := protocolMeasure G p
  have hθ : AEMeasurable θ μ := Measurable.of_discrete.aemeasurable
  have hQ : AEMeasurable Q μ := Measurable.of_discrete.aemeasurable
  have hQd : AEMeasurable Qd μ := Measurable.of_discrete.aemeasurable
  have hQu : AEMeasurable Qu μ := Measurable.of_discrete.aemeasurable
  let eQ : (↥(G.neighborFinset n) → ZMod 2) ≃ᵐ
      (↥(P.downstreamNeighbors n) → ZMod 2) × (↥(P.upstreamNeighbors n) → ZMod 2) :=
    ⟨queryDecompEquiv P n, measurable_of_finite _, measurable_of_finite _⟩
  have heQ_comp : (eQ ∘ Q) = fun ω ↦ (Qd ω, Qu ω) := by
    funext ω
    exact queryDecompEquiv_query P n ω
  have hQd_indep_pair : Qd ⟂ᵢ[μ] fun ω ↦ (Qu ω, θ ω) := by
    refine indepFun_of_prob_eq_mul hQd (hQu.prodMk hθ) fun qd ⟨qu, e⟩ ↦ ?_
    have hs₁ : {ω | Qd ω = qd ∧ (Qu ω, θ ω) = (qu, e)} =
        {ω | ω.desiredEdge = e ∧ queryDown P n ω = qd ∧ queryUp P n ω = qu} := by
      ext ω
      simp [Qd, Qu, θ, Prod.ext_iff, and_comm, and_left_comm]
    have hs₂ : {ω | (Qu ω, θ ω) = (qu, e)} = {ω | ω.desiredEdge = e ∧ queryUp P n ω = qu} := by
      ext ω
      simp [Qu, θ, Prod.ext_iff, and_comm]
    rw [hs₁, hs₂, prob_desiredEdge_queryDown_queryUp P hE hp n e qd qu,
      prob_queryDown_eq P hE hp n qd, prob_desiredEdge_queryUp P hE hp n e qu]
    ring
  have hQd_indep_Qu : Qd ⟂ᵢ[μ] Qu :=
    hQd_indep_pair.comp measurable_id measurable_fst
  have hcond_Qu : InformationTheory.condEntropyRVReal Qd Qu μ =
      InformationTheory.shannonEntropyRVReal Qd μ :=
    (InformationTheory.condEntropyRVReal_eq_shannonEntropyRVReal_iff hQd hQu).mpr hQd_indep_Qu
  have hcond_pair : InformationTheory.condEntropyRVReal Qd (fun ω ↦ (Qu ω, θ ω)) μ =
      InformationTheory.shannonEntropyRVReal Qd μ :=
    (InformationTheory.condEntropyRVReal_eq_shannonEntropyRVReal_iff
      hQd (hQu.prodMk hθ)).mpr hQd_indep_pair
  have hmi_eq : (InformationTheory.mutualInfoRV θ Q μ).toReal =
      (InformationTheory.mutualInfoRV θ Qu μ).toReal := by
    rw [InformationTheory.mutualInfoRV_comm hθ hQ,
      InformationTheory.mutualInfoRV_comm hθ hQu,
      InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hQ hθ,
      InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hQu hθ,
      ← InformationTheory.shannonEntropyRVReal_comp_equiv eQ hQ,
      ← InformationTheory.condEntropyRVReal_comp_equiv_left eQ hQ hθ,
      heQ_comp,
      InformationTheory.shannonEntropyRVReal_prod_eq_right hQd hQu,
      InformationTheory.condEntropyRVReal_prod_left hQd hQu hθ,
      hcond_Qu, hcond_pair]
    ring
  exact congrArg (· / Real.log 2) hmi_eq

/-- Per-server mutual information leakage is nonnegative. -/
theorem miLeakage_nonneg (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    0 ≤ miLeakage P p n := by
  rw [miLeakage_eq_mutualInfo_query P hE hp n]
  exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos one_lt_two).le

/-- Every server in the first independent set $\mathcal{I}_1$ has zero mutual information
leakage. -/
theorem miLeakage_eq_zero_of_mem_firstPart (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) {n : V}
    (hn : n ∈ P.firstPart) :
    miLeakage P p n = 0 := by
  rw [miLeakage_eq_mutualInfo_queryUp P hE hp n]
  let _ : MeasurableSpace ↥G.edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥G.edgeFinset := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  have hemp : P.upstreamNeighbors n = ∅ := P.upstreamNeighbors_eq_empty_of_mem_firstPart hn
  have his : IsEmpty ↥(P.upstreamNeighbors n) := by
    rw [hemp]
    infer_instance
  have hconst : queryUp P n = fun _ ↦ (0 : ↥(P.upstreamNeighbors n) → ZMod 2) := by
    funext ω m
    exact isEmptyElim m
  have hθ : AEMeasurable (ProtocolOutcome.desiredEdge : ProtocolOutcome G → ↥G.edgeFinset)
      (protocolMeasure G p) := Measurable.of_discrete.aemeasurable
  have hQu : AEMeasurable (queryUp P n) (protocolMeasure G p) :=
    Measurable.of_discrete.aemeasurable
  rw [InformationTheory.mutualInfoRV_comm hθ hQu,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hQu hθ,
    hconst, InformationTheory.shannonEntropyRVReal_const,
    InformationTheory.condEntropyRVReal_const_left _ hθ, sub_zero, zero_div]

end MutualInfoReduction

section MarginalAndConditionalEntropy

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Conditional probability $P_0(q) = P(Q_n^{\uparrow} = q \mid \theta \notin \mathcal{U}_n)$
of an upstream query vector $q$ when the desired edge is not upstream of server `n`. -/
noncomputable def noHitUpProb (P : SeqIndepPartition G) (p : ℝ) (n : V)
    (q : ↥(P.upstreamNeighbors n) → ZMod 2) : ℝ :=
  p ^ (P.upstreamDeg n - hammingNorm q) * (1 - p) ^ hammingNorm q

theorem noHitUpProb_def (P : SeqIndepPartition G) (p : ℝ) (n : V)
    (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    noHitUpProb P p n q = p ^ (P.upstreamDeg n - hammingNorm q) * (1 - p) ^ hammingNorm q := by
  rfl

theorem noHitUpProb_nonneg (P : SeqIndepPartition G) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V)
    (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    0 ≤ noHitUpProb P p n q := by
  rw [noHitUpProb_def]
  exact mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)

/-- Conditional probability $P_m(q) = P(Q_n^{\uparrow} = q \mid \theta = \{m, n\})$ of an
upstream query vector $q$ when the desired edge is the upstream edge $\{m, n\}$. -/
noncomputable def hitUpProb (P : SeqIndepPartition G) (p : ℝ) (n : V)
    (m : ↥(P.upstreamNeighbors n)) (q : ↥(P.upstreamNeighbors n) → ZMod 2) : ℝ :=
  p ^ (P.upstreamDeg n - hammingNorm (q + Pi.single m 1)) *
    (1 - p) ^ hammingNorm (q + Pi.single m 1)

theorem hitUpProb_def (P : SeqIndepPartition G) (p : ℝ) (n : V)
    (m : ↥(P.upstreamNeighbors n)) (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    hitUpProb P p n m q =
      p ^ (P.upstreamDeg n - hammingNorm (q + Pi.single m 1)) *
        (1 - p) ^ hammingNorm (q + Pi.single m 1) := by
  rfl

theorem hitUpProb_eq_noHitUpProb (P : SeqIndepPartition G) (p : ℝ) (n : V)
    (m : ↥(P.upstreamNeighbors n)) (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    hitUpProb P p n m q = noHitUpProb P p n (q + Pi.single m 1) := by
  rfl

theorem hitUpProb_nonneg (P : SeqIndepPartition G) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V)
    (m : ↥(P.upstreamNeighbors n)) (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    0 ≤ hitUpProb P p n m q := by
  rw [hitUpProb_eq_noHitUpProb]
  exact noHitUpProb_nonneg P hp n _

/-- The Hamming weight of any upstream query vector is at most the upstream degree $U_n$. -/
theorem hammingNorm_le_upstreamDeg (P : SeqIndepPartition G) (n : V)
    (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    hammingNorm q ≤ P.upstreamDeg n := by
  rw [P.upstreamDeg_def, ← Fintype.card_coe (P.upstreamNeighbors n)]
  exact hammingNorm_le_card_fintype

private lemma hammingNorm_eq_card_filter {ι : Type*} [Fintype ι] (q : ι → ZMod 2) :
    hammingNorm q = by classical exact (Finset.univ.filter fun i ↦ q i ≠ 0).card := by
  classical
  rfl

private lemma apply_add_single_one {ι : Type*} [DecidableEq ι] (q : ι → ZMod 2) (m i : ι) :
    (q + (Pi.single m (1 : ZMod 2) : ι → ZMod 2)) i = q i + if i = m then 1 else 0 := by
  simp [Pi.single_apply]

/-- Flipping coordinate `m` of an upstream query vector `q` changes its Hamming weight by `-1` if
`q m = 1` and by `+1` if `q m = 0`. -/
theorem hammingNorm_add_single_one (P : SeqIndepPartition G) (n : V)
    (m : ↥(P.upstreamNeighbors n)) (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    hammingNorm (q + Pi.single m 1) =
      if q m = 1 then hammingNorm q - 1 else hammingNorm q + 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hcard : ∀ f : ↥(P.upstreamNeighbors n) → ZMod 2,
      hammingNorm f = (Finset.univ.filter fun i ↦ f i ≠ 0).card := fun _ ↦ rfl
  rw [hcard, hcard]
  by_cases hqm : q m = 1
  · have hm_mem : m ∈ Finset.univ.filter (fun i ↦ q i ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, hqm ▸ h10⟩
    have hfilt : (Finset.univ.filter fun i ↦
          (q + (Pi.single m (1 : ZMod 2) : ↥(P.upstreamNeighbors n) → ZMod 2)) i ≠ 0) =
        (Finset.univ.filter fun i ↦ q i ≠ 0).erase m := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        apply_add_single_one]
      by_cases hi : i = m
      · subst hi
        simp [hqm, h11]
      · simp [hi]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hqm h, hfilt, Finset.card_erase_of_mem hm_mem]
  · have hqm0 : q m = 0 := (zmod2_eq_zero_or_eq_one (q m)).resolve_right hqm
    have hm_not : m ∉ Finset.univ.filter (fun i ↦ q i ≠ 0) := by
      simp [hqm0]
    have hfilt : (Finset.univ.filter fun i ↦
          (q + (Pi.single m (1 : ZMod 2) : ↥(P.upstreamNeighbors n) → ZMod 2)) i ≠ 0) =
        insert m (Finset.univ.filter fun i ↦ q i ≠ 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        apply_add_single_one]
      by_cases hi : i = m
      · subst hi
        simp [hqm0]
      · simp [hi]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqm, hfilt, Finset.card_insert_of_notMem hm_not]

/-- When `q m = 1`, the Hamming weight of `q` is at least `1`. -/
theorem one_le_hammingNorm_of_apply_eq_one {P : SeqIndepPartition G} {n : V}
    {m : ↥(P.upstreamNeighbors n)} {q : ↥(P.upstreamNeighbors n) → ZMod 2}
    (hq : q m = 1) : 1 ≤ hammingNorm q := by
  have hcard : hammingNorm q = (Finset.univ.filter fun i ↦ q i ≠ 0).card := rfl
  rw [hcard]
  refine Finset.one_le_card.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, ?_⟩⟩
  rw [hq]
  decide

/-- When `q m = 0`, `hammingNorm q + 1 ≤ P.upstreamDeg n`. -/
theorem hammingNorm_add_one_le_upstreamDeg_of_apply_eq_zero {P : SeqIndepPartition G} {n : V}
    {m : ↥(P.upstreamNeighbors n)} {q : ↥(P.upstreamNeighbors n) → ZMod 2}
    (hq : q m = 0) : hammingNorm q + 1 ≤ P.upstreamDeg n := by
  have h10 : (0 : ZMod 2) ≠ 1 := by decide
  have hflip := hammingNorm_add_single_one P n m q
  rw [hq, ite_eq_right_iff.mpr fun h ↦ absurd h h10] at hflip
  rw [← hflip]
  exact hammingNorm_le_upstreamDeg P n _

private lemma prod_ite_zmod2_eq_pow {ι : Type*} [Fintype ι] (f : ι → ZMod 2) (a b : ℝ) :
    (∏ m : ι, if f m = 0 then a else b) =
      a ^ (Fintype.card ι - hammingNorm f) * b ^ hammingNorm f := by
  classical
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hne : (Finset.univ.filter fun m ↦ f m ≠ 0).card = hammingNorm f := by
    rw [hammingNorm_eq_card_filter]
  have heq : (Finset.univ.filter fun m ↦ f m = 0).card = Fintype.card ι - hammingNorm f := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (p := fun m ↦ f m = 0)
    rw [Finset.card_univ, hne] at hsum
    omega
  rw [heq, hne]

/-- Conditional upstream query probability when the desired edge is not in $\mathcal{U}_n$. -/
theorem upQueryCondProb_of_not_mem_upstreamEdges (P : SeqIndepPartition G) (p : ℝ) (n : V)
    {e : ↥G.edgeFinset} (he : (e : Sym2 V) ∉ P.upstreamEdges n)
    (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    upQueryCondProb P p n e q = noHitUpProb P p n q := by
  rw [upQueryCondProb_def, noHitUpProb_def]
  have hterm : ∀ m : ↥(P.upstreamNeighbors n),
      (if q m + (if (e : Sym2 V) = s(m.1, n) then 1 else 0) = 0 then p else 1 - p) =
        if q m = 0 then p else 1 - p := by
    intro m
    have hne : (e : Sym2 V) ≠ s(m.1, n) := fun h ↦
      he (P.mem_upstreamEdges_iff.mpr ⟨m.1, m.2, h.symm⟩)
    simp [hne]
  rw [Finset.prod_congr rfl fun m _ ↦ hterm m, prod_ite_zmod2_eq_pow,
    Fintype.card_coe, ← P.upstreamDeg_def]

/-- Conditional upstream query probability when the desired edge equals an upstream edge
`{m, n}`. -/
theorem upQueryCondProb_of_eq_upstreamEdge (P : SeqIndepPartition G) (p : ℝ) (n : V)
    {e : ↥G.edgeFinset} (m : ↥(P.upstreamNeighbors n)) (he : (e : Sym2 V) = s(m.1, n))
    (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    upQueryCondProb P p n e q = hitUpProb P p n m q := by
  rw [upQueryCondProb_def, hitUpProb_def]
  have hterm : ∀ k : ↥(P.upstreamNeighbors n),
      (if q k + (if (e : Sym2 V) = s(k.1, n) then 1 else 0) = 0 then p else 1 - p) =
        if (q + (Pi.single m (1 : ZMod 2) : ↥(P.upstreamNeighbors n) → ZMod 2)) k = 0 then
          p else 1 - p := by
    intro k
    have hiff : (e : Sym2 V) = s(k.1, n) ↔ k = m := by
      rw [he]
      constructor
      · intro hs
        rcases Sym2.eq_iff.mp hs with ⟨hm_eq, -⟩ | ⟨hmn, -⟩
        · exact Subtype.ext hm_eq.symm
        · exact absurd hmn (P.mem_upstreamNeighbors_iff.mp m.2).1.symm.ne
      · rintro rfl
        rfl
    rw [apply_add_single_one]
    by_cases hkm : k = m
    · subst hkm
      simp [hiff.mpr rfl]
    · simp [mt hiff.mp hkm, hkm]
  rw [Finset.prod_congr rfl fun k _ ↦ hterm k, prod_ite_zmod2_eq_pow,
    Fintype.card_coe, ← P.upstreamDeg_def]

/-- Marginal probability mass of an upstream query subvector $q \in \mathbb{F}_2^{U_n}$ at
server `n`. -/
noncomputable def marginalUpProb (P : SeqIndepPartition G) (p : ℝ) (n : V)
    (q : ↥(P.upstreamNeighbors n) → ZMod 2) : ℝ :=
  ((G.edgeFinset.card - P.upstreamDeg n : ℕ) : ℝ) / G.edgeFinset.card * noHitUpProb P p n q +
    (G.edgeFinset.card : ℝ)⁻¹ * ∑ m : ↥(P.upstreamNeighbors n), hitUpProb P p n m q

theorem marginalUpProb_def (P : SeqIndepPartition G) (p : ℝ) (n : V)
    (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    marginalUpProb P p n q =
      ((G.edgeFinset.card - P.upstreamDeg n : ℕ) : ℝ) / G.edgeFinset.card *
          noHitUpProb P p n q +
        (G.edgeFinset.card : ℝ)⁻¹ * ∑ m : ↥(P.upstreamNeighbors n), hitUpProb P p n m q := by
  rfl

theorem marginalUpProb_nonneg (P : SeqIndepPartition G) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (n : V) (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    0 ≤ marginalUpProb P p n q := by
  rw [marginalUpProb_def]
  refine add_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (noHitUpProb_nonneg P hp n q)) ?_
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun m _ ↦ hitUpProb_nonneg P hp n m q)

/-- Exact marginal distribution of the upstream query subvector $Q_n^{\uparrow}$. -/
theorem prob_queryUp_eq_marginalUpProb (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V)
    (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    (protocolMeasure G p).real {ω | queryUp P n ω = q} = marginalUpProb P p n q := by
  classical
  rw [prob_queryUp_eq_sum P hE hp n q, ← Finset.mul_sum, marginalUpProb_def]
  let S_up : Finset ↥G.edgeFinset :=
    Finset.univ.filter fun e : ↥G.edgeFinset ↦ (e : Sym2 V) ∈ P.upstreamEdges n
  let S_no : Finset ↥G.edgeFinset :=
    Finset.univ.filter fun e : ↥G.edgeFinset ↦ (e : Sym2 V) ∉ P.upstreamEdges n
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ↥G.edgeFinset))
    (p := fun e : ↥G.edgeFinset ↦ (e : Sym2 V) ∈ P.upstreamEdges n)
    (f := fun e : ↥G.edgeFinset ↦ upQueryCondProb P p n e q)
  have hno_sum : (∑ e ∈ S_no, upQueryCondProb P p n e q) =
      (S_no.card : ℝ) * noHitUpProb P p n q := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun e he ↦
      upQueryCondProb_of_not_mem_upstreamEdges P p n (Finset.mem_filter.mp he).2 q
  have hcard_up : S_up.card = P.upstreamDeg n := by
    rw [← P.card_upstreamEdges n]
    refine Finset.card_bij (fun e _ ↦ (e : Sym2 V))
      (fun e he ↦ (Finset.mem_filter.mp he).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
    exact ⟨⟨e, P.upstreamEdges_subset_edgeFinset n he⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  have hcard_sum : S_up.card + S_no.card = G.edgeFinset.card := by
    simpa [S_up, S_no, Finset.card_univ, Fintype.card_coe] using
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ↥G.edgeFinset))
        (p := fun e : ↥G.edgeFinset ↦ (e : Sym2 V) ∈ P.upstreamEdges n)
  have hcard_no : S_no.card = G.edgeFinset.card - P.upstreamDeg n := by omega
  have hup_sum : (∑ m : ↥(P.upstreamNeighbors n), hitUpProb P p n m q) =
      ∑ e ∈ S_up, upQueryCondProb P p n e q := by
    refine Finset.sum_bij (fun m _ ↦ ⟨s(m.1, n),
        P.upstreamEdges_subset_edgeFinset n (P.mem_upstreamEdges_iff.mpr ⟨m.1, m.2, rfl⟩)⟩)
      (fun m _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, P.mem_upstreamEdges_iff.mpr ⟨m.1, m.2, rfl⟩⟩)
      (fun m₁ _ m₂ _ h ↦ ?_) (fun e he ↦ ?_) (fun m _ ↦ ?_)
    · have hs : s(m₁.1, n) = s(m₂.1, n) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hs with ⟨hm, -⟩ | ⟨hm, -⟩
      · exact Subtype.ext hm
      · exact absurd hm (P.mem_upstreamNeighbors_iff.mp m₁.2).1.symm.ne
    · obtain ⟨m, hm, hme⟩ := P.mem_upstreamEdges_iff.mp (Finset.mem_filter.mp he).2
      exact ⟨⟨m, hm⟩, Finset.mem_univ _, Subtype.ext hme⟩
    · exact (upQueryCondProb_of_eq_upstreamEdge P p n m rfl q).symm
  rw [← hsplit]
  change (G.edgeFinset.card : ℝ)⁻¹ *
      ((∑ e ∈ S_up, upQueryCondProb P p n e q) + ∑ e ∈ S_no, upQueryCondProb P p n e q) = _
  rw [hno_sum, hcard_no, ← hup_sum]
  ring

/-- The marginal distribution `marginalUpProb P p n` sums to `1` over all upstream query vectors.
-/
theorem sum_marginalUpProb_eq_one (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    (∑ q : ↥(P.upstreamNeighbors n) → ZMod 2, marginalUpProb P p n q) = 1 := by
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  simp_rw [← prob_queryUp_eq_marginalUpProb P hE hp n, ← measureReal_map_singleton
    (protocolMeasure G p) (Measurable.of_discrete.aemeasurable) _, Measure.real]
  rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, sum_measure_singleton,
    Finset.coe_univ, Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
    Set.preimage_univ, measure_univ, ENNReal.toReal_one]

/-- Shannon entropy $H(Q_n^{\uparrow})$ of the upstream query subvector at server `n`, measured in
bits. -/
noncomputable def queryUpEntropyBits (P : SeqIndepPartition G) (p : ℝ) (n : V) : ℝ :=
  InformationTheory.shannonEntropyRVReal (queryUp P n) (protocolMeasure G p) / Real.log 2

theorem queryUpEntropyBits_def (P : SeqIndepPartition G) (p : ℝ) (n : V) :
    queryUpEntropyBits P p n =
      InformationTheory.shannonEntropyRVReal (queryUp P n)
        (protocolMeasure G p) / Real.log 2 := by
  rfl

/-- Explicit sum formula for $H(Q_n^{\uparrow})$ in terms of `marginalUpProb`. -/
theorem queryUpEntropyBits_eq_sum_neg_mul_logb (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    queryUpEntropyBits P p n =
      - ∑ q : ↥(P.upstreamNeighbors n) → ZMod 2,
        marginalUpProb P p n q * Real.logb 2 (marginalUpProb P p n q) := by
  rw [queryUpEntropyBits_def, InformationTheory.shannonEntropyRVReal_def,
    InformationTheory.shannonEntropyReal_def, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [measureReal_map_singleton (protocolMeasure G p) Measurable.of_discrete.aemeasurable q,
    prob_queryUp_eq_marginalUpProb P hE hp n q, Real.negMulLog, Real.logb]
  ring

private lemma sum_negMulLog_prod_fin :
    ∀ (k : ℕ) (w : Fin k → ZMod 2 → ℝ),
      (∀ i, w i 0 + w i 1 = 1) →
      (∑ q : Fin k → ZMod 2, Real.negMulLog (∏ i : Fin k, w i (q i))) =
        ∑ i : Fin k, (Real.negMulLog (w i 0) + Real.negMulLog (w i 1))
  | 0, w, _ => by
      have huniq : Unique (Fin 0 → ZMod 2) := inferInstance
      rw [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty,
        Real.negMulLog_one, Finset.sum_empty]
  | k + 1, w, hw => by
      let e : ZMod 2 × (Fin k → ZMod 2) ≃ (Fin (k + 1) → ZMod 2) :=
        ⟨fun x ↦ Fin.cons x.1 x.2, fun q ↦ (q 0, Fin.tail q),
          fun ⟨b, q'⟩ ↦ by ext <;> simp, fun q ↦ Fin.cons_self_tail q⟩
      rw [← e.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (b : ZMod 2) (q' : Fin k → ZMod 2),
          Real.negMulLog (∏ i : Fin (k + 1), w i (e (b, q') i)) =
            (∏ j : Fin k, w j.succ (q' j)) * Real.negMulLog (w 0 b) +
              w 0 b * Real.negMulLog (∏ j : Fin k, w j.succ (q' j)) := by
        intro b q'
        have hprod : (∏ i : Fin (k + 1), w i (e (b, q') i)) =
            w 0 b * ∏ j : Fin k, w j.succ (q' j) := by
          rw [Fin.prod_univ_succ]
          rfl
        rw [hprod, Real.negMulLog_mul]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      have hprod_sum : (∑ q' : Fin k → ZMod 2, ∏ j : Fin k, w j.succ (q' j)) = 1 := by
        rw [← Fintype.prod_sum (fun (j : Fin k) (b : ZMod 2) ↦ w j.succ b)]
        refine Finset.prod_eq_one fun j _ ↦ ?_
        rw [sum_zmod2, hw j.succ]
      rw [hprod_sum, one_mul, sum_zmod2 (fun b ↦ Real.negMulLog (w 0 b)),
        ← Finset.sum_mul, sum_zmod2 (fun b ↦ w 0 b), hw 0, one_mul,
        sum_negMulLog_prod_fin k (fun j ↦ w j.succ) (fun j ↦ hw j.succ)]
      simp only [Fin.sum_univ_succ, Finset.sum_add_distrib]
      ring

private lemma sum_negMulLog_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ZMod 2 → ℝ)
    (hw : ∀ i, w i 0 + w i 1 = 1) :
    (∑ q : ι → ZMod 2, Real.negMulLog (∏ i : ι, w i (q i))) =
      ∑ i : ι, (Real.negMulLog (w i 0) + Real.negMulLog (w i 1)) := by
  let e := Fintype.equivFin ι
  let eqv : (Fin (Fintype.card ι) → ZMod 2) ≃ (ι → ZMod 2) :=
    Equiv.piCongrLeft' (fun _ ↦ ZMod 2) e.symm
  rw [← eqv.sum_comp]
  have hprod : ∀ q : Fin (Fintype.card ι) → ZMod 2,
      (∏ i : ι, w i (eqv q i)) = ∏ k : Fin (Fintype.card ι), w (e.symm k) (q k) := by
    intro q
    rw [← e.symm.prod_comp (fun i ↦ w i (eqv q i))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [eqv]
  simp_rw [hprod]
  rw [sum_negMulLog_prod_fin (Fintype.card ι) (fun k ↦ w (e.symm k)) (fun k ↦ hw (e.symm k))]
  exact e.symm.sum_comp fun i ↦ Real.negMulLog (w i 0) + Real.negMulLog (w i 1)

/-- Conditional Shannon entropy (in bits) of $Q_n^{\uparrow}$ given the target edge $\theta$:
$H(Q_n^{\uparrow} \mid \theta) = U_n H_b(p)$. -/
theorem condEntropyBits_queryUp_eq (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    @InformationTheory.condEntropyRVReal (ProtocolOutcome G)
      (↥(P.upstreamNeighbors n) → ZMod 2) ↥G.edgeFinset
      inferInstance inferInstance inferInstance inferInstance ⊤
      (queryUp P n) ProtocolOutcome.desiredEdge (protocolMeasure G p) / Real.log 2 =
      P.upstreamDeg n * binEntropyBits p := by
  let _ : MeasurableSpace ↥G.edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥G.edgeFinset := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  let μ : Measure (ProtocolOutcome G) := protocolMeasure G p
  let Qu : ProtocolOutcome G → (↥(P.upstreamNeighbors n) → ZMod 2) := queryUp P n
  let θ : ProtocolOutcome G → ↥G.edgeFinset := ProtocolOutcome.desiredEdge
  have hQu : AEMeasurable Qu μ := Measurable.of_discrete.aemeasurable
  have hθ : AEMeasurable θ μ := Measurable.of_discrete.aemeasurable
  let c : ℝ := (G.edgeFinset.card : ℝ)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hE))
  have hsnd : ∀ e : ↥G.edgeFinset, (μ.map fun ω ↦ (Qu ω, θ ω)).snd.real {e} = c := by
    intro e
    rw [Measure.snd_map_prodMk₀ hQu hθ, measureReal_map_singleton μ hθ e]
    exact desiredEdge_prob hE hp e
  have hjoint : ∀ (e : ↥G.edgeFinset) (q : ↥(P.upstreamNeighbors n) → ZMod 2),
      (μ.map fun ω ↦ (Qu ω, θ ω)).real {(q, e)} = c * upQueryCondProb P p n e q := by
    intro e q
    rw [measureReal_map_singleton μ (hQu.prodMk hθ) (q, e)]
    have hs : {ω | (Qu ω, θ ω) = (q, e)} = {ω | ω.desiredEdge = e ∧ queryUp P n ω = q} := by
      ext ω
      simp [Qu, θ, Prod.ext_iff, and_comm]
    rw [hs]
    exact prob_desiredEdge_queryUp P hE hp n e q
  have hfiber : ∀ e : ↥G.edgeFinset,
      (∑ q : ↥(P.upstreamNeighbors n) → ZMod 2,
        Real.negMulLog (upQueryCondProb P p n e q)) =
      P.upstreamDeg n * Real.binEntropy p := by
    intro e
    let w : ↥(P.upstreamNeighbors n) → ZMod 2 → ℝ := fun m b ↦
      if b + (if (e : Sym2 V) = s(m.1, n) then 1 else 0) = 0 then p else 1 - p
    have hw : ∀ m, w m 0 + w m 1 = 1 := by
      intro m
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      dsimp only [w]
      by_cases he : (e : Sym2 V) = s(m.1, n)
      · simp [he, h11]
      · simp [he, h10]
    have hbin : ∀ m, Real.negMulLog (w m 0) + Real.negMulLog (w m 1) = Real.binEntropy p := by
      intro m
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      dsimp only [w]
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      by_cases he : (e : Sym2 V) = s(m.1, n)
      · simp [he, h11, add_comm]
      · simp [he, h10]
    simp_rw [upQueryCondProb_def]
    rw [sum_negMulLog_prod w hw]
    simp_rw [hbin, Finset.sum_const, Finset.card_univ, Fintype.card_coe, ← P.upstreamDeg_def,
      nsmul_eq_mul]
  rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def]
  have hsum_e : ∀ e : ↥G.edgeFinset,
      (∑ q : ↥(P.upstreamNeighbors n) → ZMod 2,
        (μ.map fun ω ↦ (Qu ω, θ ω)).real {(q, e)} *
          Real.log ((μ.map fun ω ↦ (Qu ω, θ ω)).snd.real {e} /
            (μ.map fun ω ↦ (Qu ω, θ ω)).real {(q, e)})) =
      c * (P.upstreamDeg n * Real.binEntropy p) := by
    intro e
    have hterm : ∀ q : ↥(P.upstreamNeighbors n) → ZMod 2,
        (μ.map fun ω ↦ (Qu ω, θ ω)).real {(q, e)} *
          Real.log ((μ.map fun ω ↦ (Qu ω, θ ω)).snd.real {e} /
            (μ.map fun ω ↦ (Qu ω, θ ω)).real {(q, e)}) =
        c * Real.negMulLog (upQueryCondProb P p n e q) := by
      intro q
      rw [hsnd e, hjoint e q]
      by_cases hq : upQueryCondProb P p n e q = 0
      · simp [hq]
      · rw [div_mul_eq_div_div, div_self hc_pos.ne', one_div, Real.log_inv, Real.negMulLog]
        ring
    simp_rw [hterm, ← Finset.mul_sum, hfiber e]
  rw [Finset.sum_congr rfl fun e _ ↦ hsum_e e, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul]
  have hK0 : (G.edgeFinset.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne'
  rw [← mul_assoc, mul_inv_cancel₀ hK0, one_mul, binEntropyBits_def]
  ring

/-- Exact mutual information leakage identity `miLeakage P p n = H(Q_n^↑) - U_n H_b(p)` for all
servers `n : V`. -/
theorem miLeakage_eq_queryUpEntropyBits_sub (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    miLeakage P p n = queryUpEntropyBits P p n - P.upstreamDeg n * binEntropyBits p := by
  rw [miLeakage_eq_mutualInfo_queryUp P hE hp n]
  let _ : MeasurableSpace ↥G.edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥G.edgeFinset := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  have hθ : AEMeasurable (ProtocolOutcome.desiredEdge : ProtocolOutcome G → ↥G.edgeFinset)
      (protocolMeasure G p) := Measurable.of_discrete.aemeasurable
  have hQu : AEMeasurable (queryUp P n) (protocolMeasure G p) :=
    Measurable.of_discrete.aemeasurable
  rw [InformationTheory.mutualInfoRV_comm hθ hQu,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hQu hθ,
    sub_div, ← queryUpEntropyBits_def, condEntropyBits_queryUp_eq P hE hp n]

/-- Theorem 1 (MI leakage half): piecewise per-server mutual information leakage according to
whether $n \in \mathcal{I}_1$ or $n \in \mathcal{I}_s$ ($s \ge 2$). -/
theorem miLeakage_eq_piecewise (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    miLeakage P p n =
      if n ∈ P.firstPart then 0
      else queryUpEntropyBits P p n - P.upstreamDeg n * binEntropyBits p := by
  by_cases hn : n ∈ P.firstPart
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    exact miLeakage_eq_zero_of_mem_firstPart P hE hp hn
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    exact miLeakage_eq_queryUpEntropyBits_sub P hE hp n

/-- For servers in the last independent set $\mathcal{I}_\kappa$, the MI leakage formula holds
with upstream degree $U_n = d_n$. -/
theorem miLeakage_eq_of_mem_lastPart (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) {n : V}
    (hn : n ∈ P.lastPart) :
    miLeakage P p n = queryUpEntropyBits P p n - G.degree n * binEntropyBits p := by
  rw [miLeakage_eq_queryUpEntropyBits_sub P hE hp n, P.upstreamDeg_eq_degree_of_mem_lastPart hn]

/-- Weight-grouped marginal probability of an upstream query subvector of Hamming weight `w`
when the graph has `K` edges and server `n` has upstream degree `U`. -/
noncomputable def upWeightProb (K U : ℕ) (p : ℝ) (w : ℕ) : ℝ :=
  ((K - U : ℕ) : ℝ) / K * (p ^ (U - w) * (1 - p) ^ w) +
    (K : ℝ)⁻¹ *
      ((w : ℝ) * (p ^ (U - (w - 1)) * (1 - p) ^ (w - 1)) +
        ((U - w : ℕ) : ℝ) * (p ^ (U - (w + 1)) * (1 - p) ^ (w + 1)))

theorem upWeightProb_def (K U : ℕ) (p : ℝ) (w : ℕ) :
    upWeightProb K U p w =
      ((K - U : ℕ) : ℝ) / K * (p ^ (U - w) * (1 - p) ^ w) +
        (K : ℝ)⁻¹ *
          ((w : ℝ) * (p ^ (U - (w - 1)) * (1 - p) ^ (w - 1)) +
            ((U - w : ℕ) : ℝ) * (p ^ (U - (w + 1)) * (1 - p) ^ (w + 1))) := by
  rfl

/-- `marginalUpProb P p n q` depends only on `K = G.edgeFinset.card`, `U_n = P.upstreamDeg n`, `p`,
and the Hamming weight `hammingNorm q`. -/
theorem marginalUpProb_eq_upWeightProb (P : SeqIndepPartition G) (p : ℝ) (n : V)
    (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    marginalUpProb P p n q =
      upWeightProb G.edgeFinset.card (P.upstreamDeg n) p (hammingNorm q) := by
  classical
  let s₁ := Finset.univ.filter fun m : ↥(P.upstreamNeighbors n) ↦ q m = 1
  let s₀ := Finset.univ.filter fun m : ↥(P.upstreamNeighbors n) ↦ q m ≠ 1
  have hs₁ : s₁ = Finset.univ.filter fun m : ↥(P.upstreamNeighbors n) ↦ q m ≠ 0 := by
    ext m
    simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_eq_one (q m) with h | h <;> simp [h]
  have hs₁_card : s₁.card = hammingNorm q := by
    rw [hs₁, ← hammingNorm_eq_card_filter]
  have hsum_card : s₁.card + s₀.card = P.upstreamDeg n := by
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ↥(P.upstreamNeighbors n))) (p := fun m ↦ q m = 1)
    rwa [Finset.card_univ, Fintype.card_coe, ← P.upstreamDeg_def] at hc
  have hs₀_card : s₀.card = P.upstreamDeg n - hammingNorm q := by omega
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset ↥(P.upstreamNeighbors n))) (p := fun m ↦ q m = 1)
    (f := fun m ↦ hitUpProb P p n m q)
  have hsum₁ : (∑ m ∈ s₁, hitUpProb P p n m q) =
      (hammingNorm q : ℝ) * (p ^ (P.upstreamDeg n - (hammingNorm q - 1)) *
        (1 - p) ^ (hammingNorm q - 1)) := by
    have hcongr : (∑ m ∈ s₁, hitUpProb P p n m q) =
        ∑ _m ∈ s₁, p ^ (P.upstreamDeg n - (hammingNorm q - 1)) *
          (1 - p) ^ (hammingNorm q - 1) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hitUpProb_def, hammingNorm_add_single_one,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hm).2 h]
    rw [hcongr, Finset.sum_const, hs₁_card, nsmul_eq_mul]
  have hsum₀ : (∑ m ∈ s₀, hitUpProb P p n m q) =
      ((P.upstreamDeg n - hammingNorm q : ℕ) : ℝ) *
        (p ^ (P.upstreamDeg n - (hammingNorm q + 1)) * (1 - p) ^ (hammingNorm q + 1)) := by
    have hcongr : (∑ m ∈ s₀, hitUpProb P p n m q) =
        ∑ _m ∈ s₀, p ^ (P.upstreamDeg n - (hammingNorm q + 1)) *
          (1 - p) ^ (hammingNorm q + 1) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hitUpProb_def, hammingNorm_add_single_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hm).2]
    rw [hcongr, Finset.sum_const, hs₀_card, nsmul_eq_mul]
  rw [marginalUpProb_def, noHitUpProb_def, upWeightProb_def]
  change _ = _ + (G.edgeFinset.card : ℝ)⁻¹ * _
  rw [← hsplit]
  change _ + (G.edgeFinset.card : ℝ)⁻¹ *
      ((∑ m ∈ s₁, hitUpProb P p n m q) + ∑ m ∈ s₀, hitUpProb P p n m q) = _
  rw [hsum₁, hsum₀]

private lemma card_filter_hammingNorm_eq_choose {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℕ) :
    (Finset.univ.filter fun q : ι → ZMod 2 ↦ hammingNorm q = w).card =
      (Fintype.card ι).choose w := by
  classical
  rw [← Finset.card_univ (α := ι), ← Finset.card_powersetCard w (Finset.univ : Finset ι)]
  refine Finset.card_bij (fun q _ ↦ Finset.univ.filter fun i ↦ q i ≠ 0)
    (fun q hq ↦ ?_) (fun q₁ _ q₂ _ h ↦ ?_) (fun s hs ↦ ?_)
  · rw [Finset.mem_filter] at hq
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [← hammingNorm_eq_card_filter, hq.2]⟩
  · funext i
    have hm : q₁ i ≠ 0 ↔ q₂ i ≠ 0 := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp h i
    rcases zmod2_eq_zero_or_eq_one (q₁ i) with h₁ | h₁ <;>
      rcases zmod2_eq_zero_or_eq_one (q₂ i) with h₂ | h₂ <;> simp_all
  · rw [Finset.mem_powersetCard] at hs
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    refine ⟨fun i ↦ if i ∈ s then 1 else 0, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hfilt : (Finset.univ.filter fun i ↦ (if i ∈ s then (1 : ZMod 2) else 0) ≠ 0) = s := by
        ext i; simp [h10]
      change (Finset.univ.filter fun i ↦ (if i ∈ s then (1 : ZMod 2) else 0) ≠ 0).card = w
      rw [hfilt, hs.2]
    · ext i; simp [h10]

/-- Binomial-grouped expansion of $H(Q_n^{\uparrow})$ in bits (`eq:H_up` + `eq:marginal`). -/
theorem queryUpEntropyBits_eq_sum_choose (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    queryUpEntropyBits P p n =
      - ∑ w ∈ Finset.range (P.upstreamDeg n + 1),
        ((P.upstreamDeg n).choose w : ℝ) *
          (upWeightProb G.edgeFinset.card (P.upstreamDeg n) p w *
            Real.logb 2 (upWeightProb G.edgeFinset.card (P.upstreamDeg n) p w)) := by
  classical
  rw [queryUpEntropyBits_eq_sum_neg_mul_logb P hE hp n]
  congr 1
  have hmaps : ∀ q ∈ (Finset.univ : Finset (↥(P.upstreamNeighbors n) → ZMod 2)),
      hammingNorm q ∈ Finset.range (P.upstreamDeg n + 1) := fun q _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingNorm_le_upstreamDeg P n q))
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun q ↦ marginalUpProb P p n q * Real.logb 2 (marginalUpProb P p n q))
  rw [← hfib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hconst :
      (∑ q ∈ Finset.univ.filter (fun q : ↥(P.upstreamNeighbors n) → ZMod 2 ↦ hammingNorm q = w),
          marginalUpProb P p n q * Real.logb 2 (marginalUpProb P p n q)) =
        ∑ _q ∈ Finset.univ.filter (fun q : ↥(P.upstreamNeighbors n) → ZMod 2 ↦ hammingNorm q = w),
          upWeightProb G.edgeFinset.card (P.upstreamDeg n) p w *
            Real.logb 2 (upWeightProb G.edgeFinset.card (P.upstreamDeg n) p w) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [marginalUpProb_eq_upWeightProb, (Finset.mem_filter.mp hq).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, card_filter_hammingNorm_eq_choose,
    Fintype.card_coe, ← P.upstreamDeg_def]

/-- `queryUpEntropyBits` depends only on the total file count `K = G.edgeFinset.card`, upstream
degree `U_n`, and bias `p`. -/
theorem queryUpEntropyBits_eq_of_upstreamDeg_eq {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (P₁ : SeqIndepPartition G₁) (P₂ : SeqIndepPartition G₂)
    (hE₁ : G₁.edgeFinset.Nonempty) (hE₂ : G₂.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) {n₁ : V₁} {n₂ : V₂}
    (hK : G₁.edgeFinset.card = G₂.edgeFinset.card)
    (hU : P₁.upstreamDeg n₁ = P₂.upstreamDeg n₂) :
    queryUpEntropyBits P₁ p n₁ = queryUpEntropyBits P₂ p n₂ := by
  rw [queryUpEntropyBits_eq_sum_choose P₁ hE₁ hp n₁,
    queryUpEntropyBits_eq_sum_choose P₂ hE₂ hp n₂, hK, hU]

/-- Per-server MI leakage depends only on the total file count `K = G.edgeFinset.card`, upstream
degree `U_n`, and bias `p`. -/
theorem miLeakage_eq_of_upstreamDeg_eq {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (P₁ : SeqIndepPartition G₁) (P₂ : SeqIndepPartition G₂)
    (hE₁ : G₁.edgeFinset.Nonempty) (hE₂ : G₂.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) {n₁ : V₁} {n₂ : V₂}
    (hK : G₁.edgeFinset.card = G₂.edgeFinset.card)
    (hU : P₁.upstreamDeg n₁ = P₂.upstreamDeg n₂) :
    miLeakage P₁ p n₁ = miLeakage P₂ p n₂ := by
  rw [miLeakage_eq_queryUpEntropyBits_sub P₁ hE₁ hp n₁,
    miLeakage_eq_queryUpEntropyBits_sub P₂ hE₂ hp n₂,
    queryUpEntropyBits_eq_of_upstreamDeg_eq P₁ P₂ hE₁ hE₂ hp hK hU, hU]

end MarginalAndConditionalEntropy

end Papers.arxiv_2607_21014
