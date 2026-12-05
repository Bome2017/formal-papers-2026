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

public import Papers.arxiv_2607_21014.Protocol

/-!
# Expected Download and Exact Download Formula for G-WPIR

This module formalizes Section IV-A (`subsec:rate_biased`) and the download-cost and rate
assertions of Theorems 1 and 2 (`eq:download_exact`) for the unit-subpacketization G-WPIR protocol
(`arXiv:2607.21014v1`). All results in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_21014.condEntropyBits_response_eq_prob_query_ne_zero`: conditional response
  entropy $H(A_n \mid Q_n) = P(Q_n \neq 0)$ in bits.
* `Papers.arxiv_2607_21014.expectedDownload_eq_sum_prob_query_ne_zero`,
  `Papers.arxiv_2607_21014.expectedDownload_eq_card_sub_sum_prob_query_eq_zero`,
  `Papers.arxiv_2607_21014.one_le_expectedDownload`,
  `Papers.arxiv_2607_21014.rate_pos`,
  `Papers.arxiv_2607_21014.rate_le_one`: expected download and rate bounds.
* `Papers.arxiv_2607_21014.upNullProb`,
  `Papers.arxiv_2607_21014.prob_queryUp_eq_zero`,
  `Papers.arxiv_2607_21014.prob_query_eq_zero_of_mem_firstPart_of_degree_pos`,
  `Papers.arxiv_2607_21014.prob_query_eq_zero_of_mem_firstPart_of_degree_zero`,
  `Papers.arxiv_2607_21014.prob_query_eq_zero_of_downstreamDeg_pos`,
  `Papers.arxiv_2607_21014.prob_query_eq_zero_of_downstreamDeg_zero`,
  `Papers.arxiv_2607_21014.prob_query_eq_zero_of_mem_lastPart`: null-query probabilities.
* `Papers.arxiv_2607_21014.paperDownloadFormula`,
  `Papers.arxiv_2607_21014.expectedDownload_eq`,
  `Papers.arxiv_2607_21014.expectedDownload_le_paperDownloadFormula`,
  `Papers.arxiv_2607_21014.expectedDownload_eq_paperDownloadFormula`: exact expected download,
  paper formula `eq:download_exact`, unconditional upper bound, and exactness hypotheses.

## Source correspondence

* Section III-B (`subsec:main_results`, Theorems 1 and 2, equation `eq:download_exact`) and
  Section IV-A (`subsec:rate_biased`, equations `eq:null_up_expand`–`eq:null_last`) of
  `main.tex`.

## Formalization Notes

* Equation `eq:download_exact` (`main.tex:354–367`, `498–509`) omits the possibility that an
  intermediate-part server $n \in \mathcal{I}_s$ ($2 \le s \le \kappa - 1$) has
  $d_n^{\downarrow} = 0$ (or $n \in \mathcal{I}_1$ has $d_n = 0$). `expectedDownload_eq` gives the
  exact repaired identity and `expectedDownload_le_paperDownloadFormula` proves that
  `eq:download_exact` remains a valid unconditional upper bound for all $p \in [1/2, 1]$ (with a
  connected 6-vertex witness in `Counterexample6.lean`).
-/

public section

namespace Papers.arxiv_2607_21014

open scoped BigOperators
open MeasureTheory ProbabilityTheory

section ExpectedDownload

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ b : ZMod 2, f b) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma map_pair_real_singleton {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure (ProtocolOutcome G)) (f : ProtocolOutcome G → α)
    (g : ProtocolOutcome G → β) (a : α) (b : β) :
    (μ.map fun ω ↦ (f ω, g ω)).real {(a, b)} = μ.real {ω | g ω = b ∧ f ω = a} := by
  have hmeas : AEMeasurable (fun ω ↦ (f ω, g ω)) μ := Measurable.of_discrete.aemeasurable
  rw [Measure.real, Measure.map_apply_of_aemeasurable hmeas (measurableSet_singleton (a, b)),
    Measure.real]
  congr 2
  ext ω
  simp [and_comm]

private lemma map_snd_real_singleton {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure (ProtocolOutcome G)) (f : ProtocolOutcome G → α)
    (g : ProtocolOutcome G → β) (b : β) :
    (μ.map fun ω ↦ (f ω, g ω)).snd.real {b} = μ.real {ω | g ω = b} := by
  have hf : AEMeasurable f μ := Measurable.of_discrete.aemeasurable
  have hg : AEMeasurable g μ := Measurable.of_discrete.aemeasurable
  rw [Measure.snd_map_prodMk₀ hf hg, Measure.real,
    Measure.map_apply_of_aemeasurable hg (measurableSet_singleton b), Measure.real]
  rfl

private lemma prob_query_ne_zero_eq_sum (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    (protocolMeasure G p).real {ω | query P n ω ≠ 0} =
      ∑ q : ↥(G.neighborFinset n) → ZMod 2,
        if q = 0 then 0 else (protocolMeasure G p).real {ω | query P n ω = q} := by
  classical
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  have hpart : {ω : ProtocolOutcome G | query P n ω ≠ 0} =
      ⋃ q ∈ ({q : ↥(G.neighborFinset n) → ZMod 2 | q ≠ 0} :
        Finset (↥(G.neighborFinset n) → ZMod 2)), {ω | query P n ω = q} := by
    ext ω
    simp
  have hdisj : Set.Pairwise
      (({q : ↥(G.neighborFinset n) → ZMod 2 | q ≠ 0} :
        Finset (↥(G.neighborFinset n) → ZMod 2)) : Set (↥(G.neighborFinset n) → ZMod 2))
      (fun q₁ q₂ ↦ Disjoint {ω : ProtocolOutcome G | query P n ω = q₁}
        {ω : ProtocolOutcome G | query P n ω = q₂}) := by
    intro q₁ _ q₂ _ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [hpart, Measure.real, measure_biUnion_finset hdisj fun _ _ ↦ .of_discrete,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q = 0 <;> simp [hq, Measure.real]

/-- Conditional Shannon entropy of server `n`'s response given its query equals the non-null query
probability $P(Q_n \neq 0)$ in bits. -/
theorem condEntropyBits_response_eq_prob_query_ne_zero (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    InformationTheory.condEntropyRVReal (response P n) (query P n) (protocolMeasure G p) /
        Real.log 2 =
      (protocolMeasure G p).real {ω | query P n ω ≠ 0} := by
  classical
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def]
  have hterm : ∀ q : ↥(G.neighborFinset n) → ZMod 2,
      (∑ a : ZMod 2,
        ((protocolMeasure G p).map fun ω ↦ (response P n ω, query P n ω)).real {(a, q)} *
          Real.log
            (((protocolMeasure G p).map fun ω ↦ (response P n ω, query P n ω)).snd.real {q} /
              ((protocolMeasure G p).map fun ω ↦ (response P n ω, query P n ω)).real {(a, q)})) =
      (if q = 0 then 0 else (protocolMeasure G p).real {ω | query P n ω = q}) * Real.log 2 := by
    intro q
    simp_rw [map_pair_real_singleton, map_snd_real_singleton, prob_query_response P hE hp n q]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    by_cases hq0 : q = 0
    · subst hq0
      rw [sum_zmod2]
      simp only [↓reduceIte, h10, mul_one, mul_zero, zero_mul, add_zero]
      by_cases hμ : (protocolMeasure G p).real {ω | query P n ω = 0} = 0
      · simp [hμ]
      · rw [div_self hμ, Real.log_one, mul_zero]
    · simp only [hq0, ↓reduceIte]
      rw [sum_zmod2]
      by_cases hμ : (protocolMeasure G p).real {ω | query P n ω = q} = 0
      · simp [hμ]
      · have hdiv : (protocolMeasure G p).real {ω | query P n ω = q} /
            ((protocolMeasure G p).real {ω | query P n ω = q} * (1 / 2)) = 2 := by
          field_simp [hμ]
        rw [hdiv]
        ring
  simp_rw [hterm, ← Finset.sum_mul]
  rw [mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne', prob_query_ne_zero_eq_sum P hE hp n]

/-- Expected total download $\mathbb{E}[D] = \sum_{n \in \mathcal{V}} P(Q_n \neq 0)$. -/
theorem expectedDownload_eq_sum_prob_query_ne_zero (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    expectedDownload P p = ∑ n : V, (protocolMeasure G p).real {ω | query P n ω ≠ 0} := by
  rw [expectedDownload_def]
  exact Finset.sum_congr rfl fun n _ ↦
    condEntropyBits_response_eq_prob_query_ne_zero P hE hp n

theorem prob_query_ne_zero_eq_one_sub (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    (protocolMeasure G p).real {ω | query P n ω ≠ 0} =
      1 - (protocolMeasure G p).real {ω | query P n ω = 0} := by
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  have hcomp : {ω : ProtocolOutcome G | query P n ω ≠ 0} =
      ({ω : ProtocolOutcome G | query P n ω = 0})ᶜ := rfl
  rw [hcomp, measureReal_compl (MeasurableSet.of_discrete)]
  simp [probReal_univ]

/-- Expected total download expressed via null-query probabilities:
$\mathbb{E}[D] = N - \sum_{n \in \mathcal{V}} P(Q_n = 0)$. -/
theorem expectedDownload_eq_card_sub_sum_prob_query_eq_zero (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    expectedDownload P p =
      (Fintype.card V : ℝ) - ∑ n : V, (protocolMeasure G p).real {ω | query P n ω = 0} := by
  rw [expectedDownload_eq_sum_prob_query_ne_zero P hE hp]
  simp_rw [prob_query_ne_zero_eq_one_sub P hE hp]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- In every protocol outcome on a graph with at least one edge, at least one endpoint of the
desired edge receives a nonzero query. -/
private lemma exists_query_ne_zero (P : SeqIndepPartition G) (ω : ProtocolOutcome G) :
    ∃ n : V, query P n ω ≠ 0 := by
  obtain ⟨e₀, he₀, hdes⟩ :
      ∃ e₀, ∃ he₀ : e₀ ∈ G.edgeFinset, ω.desiredEdge = ⟨e₀, he₀⟩ :=
    ⟨ω.desiredEdge.1, ω.desiredEdge.2, rfl⟩
  induction e₀ using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := G.mem_edgeFinset.mp he₀
    have check_dir : ∀ u v : V, G.Adj u v → P.partIdx u < P.partIdx v →
        (ω.desiredEdge : Sym2 V) = s(u, v) → ∃ n : V, query P n ω ≠ 0 := by
      intro u v huv hlt hdes_eq
      by_cases hcoin : ω.clientCoin u = 0
      · refine ⟨v, fun hq0 ↦ ?_⟩
        have hmem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
        have hbit := congrFun hq0 ⟨u, hmem⟩
        have hnot : ¬ P.partIdx v < P.partIdx u := not_lt_of_gt hlt
        rw [query_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hcoin, zero_add] at hbit
        have hswap : (ω.desiredEdge : Sym2 V) = s(u, v) := hdes_eq
        simp [hswap] at hbit
      · refine ⟨u, fun hq0 ↦ hcoin ?_⟩
        have hmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
        have hbit := congrFun hq0 ⟨v, hmem⟩
        rw [query_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hbit
        exact hbit
    rcases lt_or_gt_of_ne (P.partIdx_ne_of_adj hadj) with hlt | hgt
    · exact check_dir a b hadj hlt (congrArg Subtype.val hdes)
    · exact check_dir b a hadj.symm hgt ((congrArg Subtype.val hdes).trans Sym2.eq_swap)

/-- On any graph with at least one edge, the expected download is at least `1` bit. -/
theorem one_le_expectedDownload (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    1 ≤ expectedDownload P p := by
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  rw [expectedDownload_eq_sum_prob_query_ne_zero P hE hp]
  have huniv : (Set.univ : Set (ProtocolOutcome G)) = ⋃ n : V, {ω | query P n ω ≠ 0} := by
    ext ω
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact exists_query_ne_zero P ω
  have hle : (protocolMeasure G p).real Set.univ ≤
      ∑ n : V, (protocolMeasure G p).real {ω | query P n ω ≠ 0} := by
    rw [huniv]
    exact measureReal_iUnion_fintype_le fun n ↦ {ω | query P n ω ≠ 0}
  simpa [probReal_univ] using hle

/-- On any graph with at least one edge, the expected download is strictly positive. -/
theorem expectedDownload_pos (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    0 < expectedDownload P p :=
  lt_of_lt_of_le zero_lt_one (one_le_expectedDownload P hE hp)

/-- On any graph with at least one edge, the achievable rate is strictly positive. -/
theorem rate_pos (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    0 < rate P p := by
  rw [rate_def]
  exact one_div_pos.mpr (expectedDownload_pos P hE hp)

/-- On any graph with at least one edge, the achievable rate is at most `1`. -/
theorem rate_le_one (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    rate P p ≤ 1 := by
  rw [rate_def]
  exact div_le_one_of_le₀ (one_le_expectedDownload P hE hp)
    (expectedDownload_pos P hE hp).le

end ExpectedDownload

section NullQueryProbs

/-- Closed-form expression for the upstream null-query probability $P(Q_n^{\uparrow} = \mathbf{0})$
at server `n` with $U_n \ge 1$. -/
noncomputable def upNullProb {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : SeqIndepPartition G) (p : ℝ) (n : V) : ℝ :=
  ((G.edgeFinset.card - P.upstreamDeg n : ℕ) * p ^ P.upstreamDeg n +
      P.upstreamDeg n * (1 - p) * p ^ (P.upstreamDeg n - 1)) / G.edgeFinset.card

theorem upNullProb_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : SeqIndepPartition G) (p : ℝ) (n : V) :
    upNullProb G P p n =
      ((G.edgeFinset.card - P.upstreamDeg n : ℕ) * p ^ P.upstreamDeg n +
        P.upstreamDeg n * (1 - p) * p ^ (P.upstreamDeg n - 1)) / G.edgeFinset.card := by
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem upNullProb_eq_pow_pred_mul (P : SeqIndepPartition G) {n : V}
    (hn : 1 ≤ P.upstreamDeg n) (p : ℝ) :
    upNullProb G P p n =
      p ^ (P.upstreamDeg n - 1) *
        (G.edgeFinset.card * p + P.upstreamDeg n * (1 - 2 * p)) / G.edgeFinset.card := by
  have hle : P.upstreamDeg n ≤ G.edgeFinset.card := P.upstreamDeg_le_card_edgeFinset n
  have hpow : p ^ P.upstreamDeg n = p * p ^ (P.upstreamDeg n - 1) := by
    have hsplit : P.upstreamDeg n = (P.upstreamDeg n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hsplit, pow_succ']
  rw [upNullProb_def, Nat.cast_sub hle, hpow]
  ring

theorem upNullProb_eq_div (P : SeqIndepPartition G) {n : V}
    (hn : 1 ≤ P.upstreamDeg n) {p : ℝ} (hp : p ≠ 0) :
    upNullProb G P p n =
      p ^ P.upstreamDeg n / G.edgeFinset.card *
        (G.edgeFinset.card - P.upstreamDeg n * (2 * p - 1) / p) := by
  rw [upNullProb_eq_pow_pred_mul P hn p]
  have hpow : p ^ P.upstreamDeg n = p * p ^ (P.upstreamDeg n - 1) := by
    have hsplit : P.upstreamDeg n = (P.upstreamDeg n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hsplit, pow_succ']
  rw [hpow]
  field_simp [hp]
  ring

theorem upQueryCondProb_zero_of_not_mem (P : SeqIndepPartition G) (p : ℝ) (n : V)
    {e : ↥G.edgeFinset} (he : (e : Sym2 V) ∉ P.upstreamEdges n) :
    upQueryCondProb P p n e 0 = p ^ P.upstreamDeg n := by
  rw [upQueryCondProb_def]
  have hfac : ∀ m : ↥(P.upstreamNeighbors n),
      (if (0 : ↥(P.upstreamNeighbors n) → ZMod 2) m +
          (if (e : Sym2 V) = s(m.1, n) then 1 else 0) = 0 then p else 1 - p) = p := by
    intro m
    have hne : (e : Sym2 V) ≠ s(m.1, n) := fun h ↦
      he (P.mem_upstreamEdges_iff.mpr ⟨m.1, m.2, h.symm⟩)
    simp [hne]
  simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_coe, P.upstreamDeg_def]

theorem upQueryCondProb_zero_of_mem (P : SeqIndepPartition G) (p : ℝ) (n : V)
    {e : ↥G.edgeFinset} (he : (e : Sym2 V) ∈ P.upstreamEdges n) :
    upQueryCondProb P p n e 0 = (1 - p) * p ^ (P.upstreamDeg n - 1) := by
  obtain ⟨m₀, hm₀, he₀⟩ := P.mem_upstreamEdges_iff.mp he
  let x₀ : ↥(P.upstreamNeighbors n) := ⟨m₀, hm₀⟩
  have huniq : ∀ x : ↥(P.upstreamNeighbors n), (e : Sym2 V) = s(x.1, n) ↔ x = x₀ := by
    intro x
    constructor
    · intro h
      have hsym : s(m₀, n) = s(x.1, n) := he₀.trans h
      rcases Sym2.eq_iff.mp hsym with ⟨hx, -⟩ | ⟨hm_eq, -⟩
      · exact Subtype.ext hx.symm
      · exact absurd hm_eq (P.mem_upstreamNeighbors_iff.mp hm₀).1.symm.ne
    · rintro rfl
      exact he₀.symm
  rw [upQueryCondProb_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₀)]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hx₀ : (if (0 : ↥(P.upstreamNeighbors n) → ZMod 2) x₀ +
      (if (e : Sym2 V) = s(x₀.1, n) then 1 else 0) = 0 then p else 1 - p) = 1 - p := by
    simp [(huniq x₀).mpr rfl, h10]
  have hrest : ∀ x ∈ Finset.univ.erase x₀,
      (if (0 : ↥(P.upstreamNeighbors n) → ZMod 2) x +
          (if (e : Sym2 V) = s(x.1, n) then 1 else 0) = 0 then p else 1 - p) = p := by
    intro x hx
    have hne : (e : Sym2 V) ≠ s(x.1, n) := mt (huniq x).mp (Finset.ne_of_mem_erase hx)
    simp [hne]
  rw [hx₀, Finset.prod_congr rfl hrest, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, Fintype.card_coe,
    P.upstreamDeg_def]

theorem prob_queryUp_eq_sum_cond (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    (protocolMeasure G p).real {ω | queryUp P n ω = 0} =
      ∑ e : ↥G.edgeFinset, (G.edgeFinset.card : ℝ)⁻¹ * upQueryCondProb P p n e 0 := by
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  have hpart : {ω : ProtocolOutcome G | queryUp P n ω = 0} =
      ⋃ e : ↥G.edgeFinset, {ω | ω.desiredEdge = e ∧ queryUp P n ω = 0} := by
    ext ω
    simp
  have hdisj : Pairwise fun e₁ e₂ : ↥G.edgeFinset ↦
      Disjoint {ω : ProtocolOutcome G | ω.desiredEdge = e₁ ∧ queryUp P n ω = 0}
        {ω : ProtocolOutcome G | ω.desiredEdge = e₂ ∧ queryUp P n ω = 0} := by
    intro e₁ e₂ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  rw [hpart, Measure.real, measure_iUnion hdisj fun _ ↦ .of_discrete, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  exact prob_desiredEdge_queryUp P hE hp n e 0

/-- For every server in the first independent set $\mathcal{I}_1$, the upstream query subvector is
empty, hence identically zero with probability `1`. -/
theorem prob_queryUp_eq_zero_of_mem_firstPart (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) {n : V}
    (hn : n ∈ P.firstPart) :
    (protocolMeasure G p).real {ω | queryUp P n ω = 0} = 1 := by
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  have hemp : P.upstreamNeighbors n = ∅ := P.upstreamNeighbors_eq_empty_of_mem_firstPart hn
  have huniv : {ω : ProtocolOutcome G | queryUp P n ω = 0} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    funext ⟨m, hm⟩
    rw [hemp] at hm
    simp at hm
  rw [huniv, probReal_univ]

/-- Upstream null-query probability (`eq:null_up`) for any server `n` (with $U_n \ge 1$ outside
$\mathcal{I}_1$, and trivially `1` on $\mathcal{I}_1$). -/
theorem prob_queryUp_eq_zero (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    (protocolMeasure G p).real {ω | queryUp P n ω = 0} = upNullProb G P p n := by
  classical
  rw [prob_queryUp_eq_sum_cond P hE hp n, ← Finset.mul_sum]
  let S : Finset ↥G.edgeFinset := Finset.univ.filter fun e ↦ (e : Sym2 V) ∈ P.upstreamEdges n
  have hS_card : S.card = P.upstreamDeg n := by
    rw [← P.card_upstreamEdges n]
    refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ (Finset.mem_filter.mp he).2)
      (fun e₁ _ e₂ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
    refine ⟨⟨e, P.upstreamEdges_subset_edgeFinset n he⟩, Finset.mem_filter.mpr ?_, rfl⟩
    exact ⟨Finset.mem_univ _, he⟩
  have hSc_card : (Finset.univ \ S).card = G.edgeFinset.card - P.upstreamDeg n := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe, hS_card]
  rw [← Finset.sum_sdiff (Finset.subset_univ S)]
  have hsum_S : (∑ e ∈ S, upQueryCondProb P p n e 0) =
      P.upstreamDeg n * (1 - p) * p ^ (P.upstreamDeg n - 1) := by
    have hconst : ∀ e ∈ S, upQueryCondProb P p n e 0 = (1 - p) * p ^ (P.upstreamDeg n - 1) :=
      fun e he ↦ upQueryCondProb_zero_of_mem P p n (Finset.mem_filter.mp he).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hS_card, nsmul_eq_mul]
    ring
  have hsum_Sc : (∑ e ∈ Finset.univ \ S, upQueryCondProb P p n e 0) =
      (G.edgeFinset.card - P.upstreamDeg n : ℕ) * p ^ P.upstreamDeg n := by
    have hconst : ∀ e ∈ Finset.univ \ S, upQueryCondProb P p n e 0 = p ^ P.upstreamDeg n := by
      intro e he
      rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at he
      exact upQueryCondProb_zero_of_not_mem P p n (he.2 he.1)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hSc_card, nsmul_eq_mul]
  rw [hsum_Sc, hsum_S, upNullProb_def, div_eq_inv_mul]

/-- Closed-form upstream null-query probability (`eq:null_up`) when $p \neq 0$. -/
theorem prob_queryUp_eq_zero_of_ne_zero (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hp0 : p ≠ 0) {n : V} (hn : n ∉ P.firstPart) :
    (protocolMeasure G p).real {ω | queryUp P n ω = 0} =
      p ^ P.upstreamDeg n / G.edgeFinset.card *
        (G.edgeFinset.card - P.upstreamDeg n * (2 * p - 1) / p) := by
  rw [prob_queryUp_eq_zero P hE hp n,
    upNullProb_eq_div P (P.one_le_upstreamDeg_of_not_mem_firstPart hn) hp0]

theorem prob_query_eq_zero_eq_down_mul_up (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    (protocolMeasure G p).real {ω | query P n ω = 0} =
      downQueryProb P p n 0 * (protocolMeasure G p).real {ω | queryUp P n ω = 0} := by
  have hset : {ω : ProtocolOutcome G | query P n ω = 0} =
      {ω | queryDown P n ω = 0 ∧ queryUp P n ω = 0} := by
    ext ω
    exact query_eq_zero_iff P n ω
  rw [hset, prob_queryDown_queryUp P hE hp n 0 0, prob_queryUp_eq_sum_cond P hE hp n]

/-- Null-query probability at a server in $\mathcal{I}_1$ with positive degree (`eq:step1`). -/
theorem prob_query_eq_zero_of_mem_firstPart_of_degree_pos (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) {n : V}
    (hn : n ∈ P.firstPart) (hdeg : 0 < G.degree n) :
    (protocolMeasure G p).real {ω | query P n ω = 0} = p := by
  have hd : 0 < P.downstreamDeg n := by
    rw [P.downstreamDeg_eq_degree_of_mem_firstPart hn]
    exact hdeg
  rw [prob_query_eq_zero_eq_down_mul_up P hE hp n, downQueryProb_zero_of_pos P p hd,
    prob_queryUp_eq_zero_of_mem_firstPart P hE hp hn, mul_one]

/-- Null-query probability at an isolated server in $\mathcal{I}_1$. -/
theorem prob_query_eq_zero_of_mem_firstPart_of_degree_zero (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) {n : V}
    (hn : n ∈ P.firstPart) (hdeg : G.degree n = 0) :
    (protocolMeasure G p).real {ω | query P n ω = 0} = 1 := by
  have hd : P.downstreamDeg n = 0 := by
    rw [P.downstreamDeg_eq_degree_of_mem_firstPart hn]
    exact hdeg
  rw [prob_query_eq_zero_eq_down_mul_up P hE hp n, downQueryProb_zero_of_eq_zero P p hd,
    prob_queryUp_eq_zero_of_mem_firstPart P hE hp hn, mul_one]

/-- Unconditional lower bound $P(Q_n = \mathbf{0}) \ge p$ for every server $n \in \mathcal{I}_1$. -/
theorem le_prob_query_eq_zero_of_mem_firstPart (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) {n : V}
    (hn : n ∈ P.firstPart) :
    p ≤ (protocolMeasure G p).real {ω | query P n ω = 0} := by
  rcases Nat.eq_zero_or_pos (G.degree n) with hdeg0 | hdeg
  · rw [prob_query_eq_zero_of_mem_firstPart_of_degree_zero P hE hp hn hdeg0]
    exact hp.2
  · rw [prob_query_eq_zero_of_mem_firstPart_of_degree_pos P hE hp hn hdeg]

/-- Unconditional upper bound $P(Q_n \neq \mathbf{0}) \le 1 - p$ for every server
$n \in \mathcal{I}_1$. -/
theorem prob_query_ne_zero_le_of_mem_firstPart (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) {n : V}
    (hn : n ∈ P.firstPart) :
    (protocolMeasure G p).real {ω | query P n ω ≠ 0} ≤ 1 - p := by
  rw [prob_query_ne_zero_eq_one_sub P hE hp n]
  linarith [le_prob_query_eq_zero_of_mem_firstPart P hE hp hn]

/-- Null-query probability (`eq:null_mid`) for any server with positive downstream degree. -/
theorem prob_query_eq_zero_of_downstreamDeg_pos (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) {n : V}
    (hd : 0 < P.downstreamDeg n) :
    (protocolMeasure G p).real {ω | query P n ω = 0} = p * upNullProb G P p n := by
  rw [prob_query_eq_zero_eq_down_mul_up P hE hp n, downQueryProb_zero_of_pos P p hd,
    prob_queryUp_eq_zero P hE hp n]

/-- Null-query probability (`eq:null_mid`) in closed rational form when $p \neq 0$. -/
theorem prob_query_eq_zero_of_not_mem_firstPart_of_downstreamDeg_pos_of_ne_zero
    (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hp0 : p ≠ 0) {n : V} (hn : n ∉ P.firstPart) (hd : 0 < P.downstreamDeg n) :
    (protocolMeasure G p).real {ω | query P n ω = 0} =
      p ^ (P.upstreamDeg n + 1) / G.edgeFinset.card *
        (G.edgeFinset.card - P.upstreamDeg n * (2 * p - 1) / p) := by
  rw [prob_query_eq_zero_of_downstreamDeg_pos P hE hp hd,
    upNullProb_eq_div P (P.one_le_upstreamDeg_of_not_mem_firstPart hn) hp0, pow_succ']
  ring

/-- Null-query probability (`eq:null_last`) for any server with zero downstream degree. -/
theorem prob_query_eq_zero_of_downstreamDeg_zero (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) {n : V}
    (hd : P.downstreamDeg n = 0) :
    (protocolMeasure G p).real {ω | query P n ω = 0} = upNullProb G P p n := by
  rw [prob_query_eq_zero_eq_down_mul_up P hE hp n, downQueryProb_zero_of_eq_zero P p hd, one_mul,
    prob_queryUp_eq_zero P hE hp n]

/-- Null-query probability (`eq:null_last`) in closed rational form when $p \neq 0$. -/
theorem prob_query_eq_zero_of_not_mem_firstPart_of_downstreamDeg_zero_of_ne_zero
    (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hp0 : p ≠ 0) {n : V} (hn : n ∉ P.firstPart) (hd : P.downstreamDeg n = 0) :
    (protocolMeasure G p).real {ω | query P n ω = 0} =
      p ^ P.upstreamDeg n / G.edgeFinset.card *
        (G.edgeFinset.card - P.upstreamDeg n * (2 * p - 1) / p) := by
  rw [prob_query_eq_zero_of_downstreamDeg_zero P hE hp hd,
    upNullProb_eq_div P (P.one_le_upstreamDeg_of_not_mem_firstPart hn) hp0]

/-- Null-query probability (`eq:null_last`) for every server in the last independent set
$\mathcal{I}_\kappa$. -/
theorem prob_query_eq_zero_of_mem_lastPart (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hp0 : p ≠ 0) {n : V}
    (hn : n ∈ P.lastPart) :
    (protocolMeasure G p).real {ω | query P n ω = 0} =
      p ^ P.upstreamDeg n / G.edgeFinset.card *
        (G.edgeFinset.card - P.upstreamDeg n * (2 * p - 1) / p) := by
  have hnot : n ∉ P.firstPart := Finset.disjoint_right.mp
    (P.disjoint_firstPart_lastPart (P.two_le_numParts hE)) hn
  exact prob_query_eq_zero_of_not_mem_firstPart_of_downstreamDeg_zero_of_ne_zero
    P hE hp hp0 hnot (P.downstreamDeg_eq_zero_of_mem_lastPart hn)

end NullQueryProbs

section DownloadFormula

/-- Paper expression `eq:download_exact` (`main.tex:354–366`) for the expected total download
under a sequential independent-set partition `P`. -/
noncomputable def paperDownloadFormula {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : SeqIndepPartition G) (p : ℝ) : ℝ :=
  (P.firstPart.card : ℝ) * (1 - p) +
    (∑ s : Fin P.numParts,
      if 0 < s.val ∧ s.val + 1 < P.numParts then
        ∑ n ∈ P.parts s,
          (1 - p ^ (P.upstreamDeg n + 1) / G.edgeFinset.card *
            (G.edgeFinset.card - P.upstreamDeg n * (2 * p - 1) / p))
      else 0) +
    ∑ n ∈ P.lastPart,
      (1 - p ^ P.upstreamDeg n / G.edgeFinset.card *
        (G.edgeFinset.card - P.upstreamDeg n * (2 * p - 1) / p))

theorem paperDownloadFormula_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : SeqIndepPartition G) (p : ℝ) :
    paperDownloadFormula G P p =
      (P.firstPart.card : ℝ) * (1 - p) +
        (∑ s : Fin P.numParts,
          if 0 < s.val ∧ s.val + 1 < P.numParts then
            ∑ n ∈ P.parts s,
              (1 - p ^ (P.upstreamDeg n + 1) / G.edgeFinset.card *
                (G.edgeFinset.card - P.upstreamDeg n * (2 * p - 1) / p))
          else 0) +
        ∑ n ∈ P.lastPart,
          (1 - p ^ P.upstreamDeg n / G.edgeFinset.card *
            (G.edgeFinset.card - P.upstreamDeg n * (2 * p - 1) / p)) := by
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem paperDownloadFormula_eq_sum (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp0 : p ≠ 0) :
    paperDownloadFormula G P p =
      ∑ n : V,
        if n ∈ P.firstPart then 1 - p
        else if n ∈ P.lastPart then 1 - upNullProb G P p n
        else 1 - p * upNullProb G P p n := by
  have h2 : 2 ≤ P.numParts := P.two_le_numParts hE
  have hpos : 0 < P.numParts := by omega
  let s0 : Fin P.numParts := ⟨0, hpos⟩
  let slast : Fin P.numParts := ⟨P.numParts - 1, Nat.sub_lt hpos zero_lt_one⟩
  have hs0_ne : s0 ≠ slast := fun h ↦ by
    have hv : (0 : ℕ) = P.numParts - 1 := congrArg Fin.val h; omega
  have hfirst_eq : (P.firstPart.card : ℝ) * (1 - p) =
      ∑ s : Fin P.numParts, if s = s0 then ∑ _n ∈ P.parts s, (1 - p) else 0 := by
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ s0) h,
      P.firstPart_of_pos hpos, Finset.sum_const, nsmul_eq_mul]
  have hlast_eq : (∑ n ∈ P.lastPart,
        (1 - p ^ P.upstreamDeg n / G.edgeFinset.card *
          (G.edgeFinset.card - P.upstreamDeg n * (2 * p - 1) / p))) =
      ∑ s : Fin P.numParts, if s = slast then ∑ n ∈ P.parts s, (1 - upNullProb G P p n) else 0 := by
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ slast) h,
      P.lastPart_of_pos hpos]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnot : n ∉ P.firstPart := P.firstPart_of_pos hpos ▸
      Finset.disjoint_right.mp (P.pairwise_disjoint hs0_ne) hn
    rw [upNullProb_eq_div P (P.one_le_upstreamDeg_of_not_mem_firstPart hnot) hp0]
  have hmid_eq : (∑ s : Fin P.numParts,
        if 0 < s.val ∧ s.val + 1 < P.numParts then
          ∑ n ∈ P.parts s, (1 - p ^ (P.upstreamDeg n + 1) / G.edgeFinset.card *
            (G.edgeFinset.card - P.upstreamDeg n * (2 * p - 1) / p)) else 0) =
      ∑ s : Fin P.numParts,
        if s ≠ s0 ∧ s ≠ slast then ∑ n ∈ P.parts s, (1 - p * upNullProb G P p n) else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hcond : (0 < s.val ∧ s.val + 1 < P.numParts) ↔ (s ≠ s0 ∧ s ≠ slast) := by
      simp only [ne_eq, Fin.ext_iff]
      change (0 < s.val ∧ s.val + 1 < P.numParts) ↔ (s.val ≠ 0 ∧ s.val ≠ P.numParts - 1)
      have := s.isLt; omega
    rw [if_ctx_congr hcond (fun _ ↦ rfl) (fun _ ↦ rfl)]
    split_ifs with hs
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnot : n ∉ P.firstPart := P.firstPart_of_pos hpos ▸
        Finset.disjoint_right.mp (P.pairwise_disjoint (Ne.symm hs.1)) hn
      rw [upNullProb_eq_div P (P.one_le_upstreamDeg_of_not_mem_firstPart hnot) hp0, pow_succ']; ring
    · rfl
  rw [paperDownloadFormula_def, hfirst_eq, hmid_eq, hlast_eq, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, P.sum_univ_eq_sum_parts]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs0 : s = s0
  · subst hs0; simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, hs0_ne, add_zero]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : n ∈ P.firstPart := P.firstPart_of_pos hpos ▸ hn
    simp only [hn1, ↓reduceIte]
  · by_cases hsl : s = slast
    · subst hsl; simp only [hs0, ↓reduceIte, ne_eq, not_true_eq_false, and_false, zero_add]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 : n ∉ P.firstPart := P.firstPart_of_pos hpos ▸
        Finset.disjoint_right.mp (P.pairwise_disjoint (Ne.symm hs0)) hn
      have hnL : n ∈ P.lastPart := P.lastPart_of_pos hpos ▸ hn
      simp only [hn1, ↓reduceIte, hnL]
    · simp only [hs0, ↓reduceIte, ne_eq, not_false_eq_true, hsl, and_self, zero_add, add_zero]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 : n ∉ P.firstPart := P.firstPart_of_pos hpos ▸
        Finset.disjoint_right.mp (P.pairwise_disjoint (Ne.symm hs0)) hn
      have hnL : n ∉ P.lastPart := P.lastPart_of_pos hpos ▸
        Finset.disjoint_right.mp (P.pairwise_disjoint (Ne.symm hsl)) hn
      simp only [hn1, ↓reduceIte, hnL]

/-- Exact expected total download on every finite simple graph with at least one edge, splitting
by $d_n > 0$ on $\mathcal{I}_1$ and by $d_n^{\downarrow} > 0$ vs. $d_n^{\downarrow} = 0$
outside $\mathcal{I}_1$. -/
theorem expectedDownload_eq (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    expectedDownload P p =
      (∑ _n ∈ P.firstPart.filter fun n ↦ 0 < G.degree n, (1 - p)) +
        (∑ n ∈ Finset.univ.filter fun n ↦ n ∉ P.firstPart ∧ 0 < P.downstreamDeg n,
          (1 - p * upNullProb G P p n)) +
        (∑ n ∈ Finset.univ.filter fun n ↦ n ∉ P.firstPart ∧ P.downstreamDeg n = 0,
          (1 - upNullProb G P p n)) := by
  rw [expectedDownload_eq_sum_prob_query_ne_zero P hE hp]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  have h1 : (∑ x ∈ P.firstPart, if 0 < G.degree x then 1 - p else 0) =
      ∑ x : V, if x ∈ P.firstPart ∧ 0 < G.degree x then 1 - p else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    congr 1
    ext x
    simp
  rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [prob_query_ne_zero_eq_one_sub P hE hp n]
  by_cases hn : n ∈ P.firstPart
  · rcases Nat.eq_zero_or_pos (G.degree n) with hdeg0 | hdeg
    · rw [prob_query_eq_zero_of_mem_firstPart_of_degree_zero P hE hp hn hdeg0]
      simp [hn, hdeg0]
    · rw [prob_query_eq_zero_of_mem_firstPart_of_degree_pos P hE hp hn hdeg]
      simp [hn, hdeg]
  · rcases Nat.eq_zero_or_pos (P.downstreamDeg n) with hd0 | hd
    · rw [prob_query_eq_zero_of_downstreamDeg_zero P hE hp hd0]
      simp [hn, hd0]
    · rw [prob_query_eq_zero_of_downstreamDeg_pos P hE hp hd]
      simp [hn, hd, hd.ne']

/-- The paper's download formula (`eq:download_exact`) is an unconditional upper bound on
$\mathbb{E}[D(p)]$ for every graph with at least one edge, every sequential independent-set
partition `P`, and every $p \in [1/2, 1]$. -/
theorem expectedDownload_le_paperDownloadFormula (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    expectedDownload P p ≤ paperDownloadFormula G P p := by
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have hp0 : p ≠ 0 := by linarith [hp.1]
  rw [expectedDownload_eq_sum_prob_query_ne_zero P hE hp01,
    paperDownloadFormula_eq_sum P hE hp0]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [prob_query_ne_zero_eq_one_sub P hE hp01 n]
  by_cases hn1 : n ∈ P.firstPart
  · simp only [hn1, ↓reduceIte]
    linarith [le_prob_query_eq_zero_of_mem_firstPart P hE hp01 hn1]
  · simp only [hn1, ↓reduceIte]
    by_cases hnL : n ∈ P.lastPart
    · simp only [hnL, ↓reduceIte]
      rw [prob_query_eq_zero_of_downstreamDeg_zero P hE hp01
        (P.downstreamDeg_eq_zero_of_mem_lastPart hnL)]
    · simp only [hnL, ↓reduceIte]
      rcases Nat.eq_zero_or_pos (P.downstreamDeg n) with hd0 | hd
      · rw [prob_query_eq_zero_of_downstreamDeg_zero P hE hp01 hd0]
        have hup_nonneg : 0 ≤ upNullProb G P p n := by
          rw [← prob_queryUp_eq_zero P hE hp01 n]
          exact measureReal_nonneg
        nlinarith [hp.2]
      · rw [prob_query_eq_zero_of_downstreamDeg_pos P hE hp01 hd]

/-- The paper's download formula (`eq:download_exact`) holds with equality whenever every server in
$\mathcal{I}_1$ has positive degree and every server in an intermediate part
$\mathcal{I}_s$ ($2 \le s \le \kappa - 1$) has positive downstream degree. -/
theorem expectedDownload_eq_paperDownloadFormula (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hdeg1 : ∀ n ∈ P.firstPart, 0 < G.degree n)
    (hdegMid : ∀ n, n ∉ P.firstPart → n ∉ P.lastPart → 0 < P.downstreamDeg n) :
    expectedDownload P p = paperDownloadFormula G P p := by
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have hp0 : p ≠ 0 := by linarith [hp.1]
  rw [expectedDownload_eq_sum_prob_query_ne_zero P hE hp01,
    paperDownloadFormula_eq_sum P hE hp0]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [prob_query_ne_zero_eq_one_sub P hE hp01 n]
  by_cases hn1 : n ∈ P.firstPart
  · simp only [hn1, ↓reduceIte,
      prob_query_eq_zero_of_mem_firstPart_of_degree_pos P hE hp01 hn1 (hdeg1 n hn1)]
  · simp only [hn1, ↓reduceIte]
    by_cases hnL : n ∈ P.lastPart
    · simp only [hnL, ↓reduceIte,
        prob_query_eq_zero_of_downstreamDeg_zero P hE hp01
          (P.downstreamDeg_eq_zero_of_mem_lastPart hnL)]
    · simp only [hnL, ↓reduceIte,
        prob_query_eq_zero_of_downstreamDeg_pos P hE hp01 (hdegMid n hn1 hnL)]

/-- Specialization of `expectedDownload_eq_paperDownloadFormula` to a largest sequential
independent-set partition (`P.IsLargest`), where $|\mathcal{I}_1| = \alpha(\mathcal{G})$. -/
theorem SeqIndepPartition.IsLargest.expectedDownload_eq_paperDownloadFormula
    {P : SeqIndepPartition G} (hP : P.IsLargest) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hdeg1 : ∀ n ∈ P.firstPart, 0 < G.degree n)
    (hdegMid : ∀ n, n ∉ P.firstPart → n ∉ P.lastPart → 0 < P.downstreamDeg n) :
    expectedDownload P p =
      (G.indepNum : ℝ) * (1 - p) +
        (∑ s : Fin P.numParts,
          if 0 < s.val ∧ s.val + 1 < P.numParts then
            ∑ n ∈ P.parts s,
              (1 - p ^ (P.upstreamDeg n + 1) / G.edgeFinset.card *
                (G.edgeFinset.card - P.upstreamDeg n * (2 * p - 1) / p))
          else 0) +
        ∑ n ∈ P.lastPart,
          (1 - p ^ P.upstreamDeg n / G.edgeFinset.card *
            (G.edgeFinset.card - P.upstreamDeg n * (2 * p - 1) / p)) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by have := two_le_card_verts hE; omega)
  have hbase :=
    Papers.arxiv_2607_21014.expectedDownload_eq_paperDownloadFormula P hE hp hdeg1 hdegMid
  rw [hbase, paperDownloadFormula_def, hP.card_firstPart_eq_indepNum]

end DownloadFormula

end Papers.arxiv_2607_21014
