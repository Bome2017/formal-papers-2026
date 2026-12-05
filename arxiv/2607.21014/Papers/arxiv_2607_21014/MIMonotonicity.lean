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

public import Papers.arxiv_2607_21014.MILeakage

/-!
# Boundary Regimes and Bias Monotonicity of Mutual Information Leakage

This module formalizes the fair-coin ($p = 1/2$) and deterministic ($p = 1$) boundary regimes
(Remark 1 `rem:boundary` and Remark 2) together with monotonicity of per-server mutual information
leakage in the bias parameter $p \in [1/2, 1]$ via binary symmetric channel degradation for the
biased unit-subpacketization G-WPIR protocol (`arXiv:2607.21014v1`). All results in this module
rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_21014.noHitUpProb_half`,
  `Papers.arxiv_2607_21014.hitUpProb_half`,
  `Papers.arxiv_2607_21014.marginalUpProb_half`,
  `Papers.arxiv_2607_21014.queryUpEntropyBits_half`,
  `Papers.arxiv_2607_21014.miLeakage_half`,
  `Papers.arxiv_2607_21014.isStrictlyPrivate_half`,
  `Papers.arxiv_2607_21014.isMIPrivate_half`: fair-coin uniform marginals and strict
  privacy at $p = 1/2$.
* `Papers.arxiv_2607_21014.prob_desiredEdge_query_half`,
  `Papers.arxiv_2607_21014.query_indepFun_desiredEdge_half`,
  `Papers.arxiv_2607_21014.prob_desiredEdge_query_apply_half`,
  `Papers.arxiv_2607_21014.prob_query_apply_half`,
  `Papers.arxiv_2607_21014.query_apply_indepFun_desiredEdge_half`: Remark 1 bit-level
  $\mathrm{Bern}(1/2)$ independence from $\theta$ at $p = 1/2$.
* `Papers.arxiv_2607_21014.prob_clientCoin_eq_zero_one`,
  `Papers.arxiv_2607_21014.prob_queryUp_one`,
  `Papers.arxiv_2607_21014.miLeakage_one`: deterministic $p = 1$ boundary characterization.
* `Papers.arxiv_2607_21014.monotoneOn_miLeakage`: monotonicity of per-server MI leakage in
  $p \in [1/2, 1]$ via binary symmetric channel degradation.

## Source correspondence

* Remark 1 (`rem:boundary`), Remark 2 (`main.tex:601–604`), and monotonicity in `p` on
  $[1/2, 1]$ in Theorem 3(i) (`thm:kn_tradeoff`) of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_21014

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

section BoundaryAndMonotonicity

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

@[simp]
theorem noHitUpProb_two_inv (P : SeqIndepPartition G) (n : V)
    (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    noHitUpProb P 2⁻¹ n q = (2 : ℝ)⁻¹ ^ P.upstreamDeg n := by
  rw [noHitUpProb_def, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, ← pow_add,
    Nat.sub_add_cancel (hammingNorm_le_upstreamDeg P n q)]

theorem noHitUpProb_half (P : SeqIndepPartition G) (n : V)
    (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    noHitUpProb P (1 / 2) n q = (2 : ℝ)⁻¹ ^ P.upstreamDeg n := by
  simp

@[simp]
theorem hitUpProb_two_inv (P : SeqIndepPartition G) (n : V)
    (m : ↥(P.upstreamNeighbors n)) (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    hitUpProb P 2⁻¹ n m q = (2 : ℝ)⁻¹ ^ P.upstreamDeg n := by
  rw [hitUpProb_eq_noHitUpProb, noHitUpProb_two_inv]

theorem hitUpProb_half (P : SeqIndepPartition G) (n : V)
    (m : ↥(P.upstreamNeighbors n)) (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    hitUpProb P (1 / 2) n m q = (2 : ℝ)⁻¹ ^ P.upstreamDeg n := by
  simp

@[simp]
theorem marginalUpProb_two_inv (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    (n : V) (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    marginalUpProb P 2⁻¹ n q = (2 : ℝ)⁻¹ ^ P.upstreamDeg n := by
  rw [marginalUpProb_def, noHitUpProb_two_inv]
  simp_rw [hitUpProb_two_inv, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    ← P.upstreamDeg_def, nsmul_eq_mul]
  have hle : P.upstreamDeg n ≤ G.edgeFinset.card := P.upstreamDeg_le_card_edgeFinset n
  have hK0 : (G.edgeFinset.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne'
  rw [Nat.cast_sub hle]
  field_simp [hK0]
  ring

theorem marginalUpProb_half (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    (n : V) (q : ↥(P.upstreamNeighbors n) → ZMod 2) :
    marginalUpProb P (1 / 2) n q = (2 : ℝ)⁻¹ ^ P.upstreamDeg n := by
  simp [hE]

@[simp]
theorem queryUpEntropyBits_two_inv (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    (n : V) :
    queryUpEntropyBits P 2⁻¹ n = P.upstreamDeg n := by
  have hp : (2⁻¹ : ℝ) ∈ Set.Icc 0 1 := by norm_num
  rw [queryUpEntropyBits_eq_sum_neg_mul_logb P hE hp n]
  simp_rw [marginalUpProb_two_inv P hE n]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe,
    ← P.upstreamDeg_def, nsmul_eq_mul, Real.logb_pow, Real.logb_inv,
    Real.logb_self_eq_one one_lt_two]
  have hpow : (2 : ℝ) ^ P.upstreamDeg n * (2 : ℝ)⁻¹ ^ P.upstreamDeg n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  calc
    -(((2 ^ P.upstreamDeg n : ℕ) : ℝ) *
        ((2 : ℝ)⁻¹ ^ P.upstreamDeg n * ((P.upstreamDeg n : ℝ) * -1)))
        = ((2 : ℝ) ^ P.upstreamDeg n * (2 : ℝ)⁻¹ ^ P.upstreamDeg n) * (P.upstreamDeg n : ℝ) := by
          push_cast
          ring
    _ = (P.upstreamDeg n : ℝ) := by rw [hpow, one_mul]

theorem queryUpEntropyBits_half (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty) (n : V) :
    queryUpEntropyBits P (1 / 2) n = P.upstreamDeg n := by
  simp [hE]

/-- At the fair-coin boundary $p = 1/2$, per-server MI leakage vanishes everywhere. -/
@[simp]
theorem miLeakage_two_inv (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty) (n : V) :
    miLeakage P 2⁻¹ n = 0 := by
  have hp : (2⁻¹ : ℝ) ∈ Set.Icc 0 1 := by norm_num
  rw [miLeakage_eq_queryUpEntropyBits_sub P hE hp n, queryUpEntropyBits_two_inv P hE n,
    binEntropyBits_two_inv, mul_one, sub_self]

/-- At the fair-coin boundary $p = 1/2$, per-server MI leakage vanishes everywhere. -/
theorem miLeakage_half (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty) (n : V) :
    miLeakage P (1 / 2) n = 0 := by
  simp [hE]

/-- At $p = 1/2$, the protocol achieves strict privacy ($I(\theta; Q_n, A_n) = 0$ for all `n`). -/
theorem isStrictlyPrivate_half (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty) :
    IsStrictlyPrivate P (1 / 2) :=
  (isStrictlyPrivate_iff P (1 / 2)).mpr fun n ↦ miLeakage_half P hE n

/-- At $p = 1/2$, the protocol is $0$-MI-private across all servers. -/
theorem isMIPrivate_half (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty) :
    IsMIPrivate P (1 / 2) 0 :=
  (isMIPrivate_iff P (1 / 2) 0).mpr fun n ↦ (miLeakage_half P hE n).le

/-- Remark 1 (`rem:boundary`): at $p = 1/2$, the full query vector $Q_n$ factors independently of
$\theta$ at server `n`. -/
theorem prob_desiredEdge_query_half (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    (n : V) (e : ↥G.edgeFinset) (q : ↥(G.neighborFinset n) → ZMod 2) :
    (protocolMeasure G (1 / 2)).real {ω | ω.desiredEdge = e ∧ query P n ω = q} =
      (G.edgeFinset.card : ℝ)⁻¹ * (protocolMeasure G (1 / 2)).real {ω | query P n ω = q} := by
  have hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have : IsProbabilityMeasure (protocolMeasure G (1 / 2)) :=
    isProbabilityMeasure_protocolMeasure hE hp
  have hup_half : ∀ (e' : ↥G.edgeFinset) (qu : ↥(P.upstreamNeighbors n) → ZMod 2),
      upQueryCondProb P (1 / 2) n e' qu = (2 : ℝ)⁻¹ ^ P.upstreamDeg n := by
    intro e' qu
    rw [upQueryCondProb_def]
    have hconst : ∀ m : ↥(P.upstreamNeighbors n),
        (if qu m + (if (e' : Sym2 V) = s(m.1, n) then 1 else 0) = 0 then (1 / 2 : ℝ)
          else 1 - 1 / 2) = (2 : ℝ)⁻¹ := fun _ ↦ by split_ifs <;> norm_num
    simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_coe, P.upstreamDeg_def]
  have hpart : {ω : ProtocolOutcome G | query P n ω = q} =
      ⋃ e' : ↥G.edgeFinset, {ω | ω.desiredEdge = e' ∧ query P n ω = q} := by
    ext ω; simp
  have hdisj : Pairwise fun e₁ e₂ : ↥G.edgeFinset ↦
      Disjoint {ω : ProtocolOutcome G | ω.desiredEdge = e₁ ∧ query P n ω = q}
        {ω | ω.desiredEdge = e₂ ∧ query P n ω = q} := by
    intro e₁ e₂ hne; exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  have hmarg : (protocolMeasure G (1 / 2)).real {ω | query P n ω = q} =
      downQueryProb P (1 / 2) n (queryDecompEquiv P n q).1 * (2 : ℝ)⁻¹ ^ P.upstreamDeg n := by
    rw [hpart, Measure.real, measure_iUnion hdisj fun _ ↦ .of_discrete, tsum_fintype,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    change (∑ e' : ↥G.edgeFinset,
      (protocolMeasure G (1 / 2)).real {ω | ω.desiredEdge = e' ∧ query P n ω = q}) = _
    simp_rw [prob_desiredEdge_query P hE hp n _ q, hup_half, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, ← mul_assoc]
    have hK0 : (G.edgeFinset.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne'
    rw [mul_inv_cancel₀ hK0, one_mul]
  rw [prob_desiredEdge_query P hE hp n e q, hup_half, hmarg]
  ring

/-- Remark 1 (`rem:boundary`): at $p = 1/2$, the full query vector $Q_n$ is independent of the
desired file index $\theta$. -/
theorem query_indepFun_desiredEdge_half (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    (n : V) :
    @ProbabilityTheory.IndepFun (ProtocolOutcome G) (↥(G.neighborFinset n) → ZMod 2)
      ↥G.edgeFinset inferInstance inferInstance ⊤ (query P n) ProtocolOutcome.desiredEdge
      (protocolMeasure G (1 / 2)) := by
  let _ : MeasurableSpace ↥G.edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥G.edgeFinset := ⟨fun _ ↦ trivial⟩
  have hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have : IsProbabilityMeasure (protocolMeasure G (1 / 2)) :=
    isProbabilityMeasure_protocolMeasure hE hp
  refine indepFun_of_prob_eq_mul Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable fun q e ↦ ?_
  have hpre : {ω : ProtocolOutcome G | ProtocolOutcome.desiredEdge ω = e} =
      ProtocolOutcome.desiredEdge ⁻¹' {e} := rfl
  have hset : {ω : ProtocolOutcome G | query P n ω = q ∧ ω.desiredEdge = e} =
      {ω : ProtocolOutcome G | ω.desiredEdge = e ∧ query P n ω = q} := by
    ext ω; simp [and_comm]
  rw [hpre, hset, desiredEdge_prob hE hp e, mul_comm]
  exact prob_desiredEdge_query_half P hE n e q

/-- Remark 1 (`rem:boundary`): at $p = 1/2$, every individual query bit is $\mathrm{Bern}(1/2)$
jointly independently of $\theta$. -/
theorem prob_desiredEdge_query_apply_half (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    (n : V) (j : ↥(G.neighborFinset n)) (e : ↥G.edgeFinset) (b : ZMod 2) :
    (protocolMeasure G (1 / 2)).real {ω | ω.desiredEdge = e ∧ query P n ω j = b} =
      (G.edgeFinset.card : ℝ)⁻¹ * (1 / 2) := by
  classical
  have hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  let v₀ : V := if P.partIdx n < P.partIdx j.1 then n else j.1
  let flip : ProtocolOutcome G ≃ ProtocolOutcome G :=
    { toFun := fun ω ↦
        ⟨ω.desiredEdge, ω.storedFile, Function.update ω.clientCoin v₀ (ω.clientCoin v₀ + 1)⟩
      invFun := fun ω ↦
        ⟨ω.desiredEdge, ω.storedFile, Function.update ω.clientCoin v₀ (ω.clientCoin v₀ + 1)⟩
      left_inv := fun ω ↦ by
        rcases ω with ⟨d, W, c⟩
        have hc : Function.update (Function.update c v₀ (c v₀ + 1)) v₀
            ((Function.update c v₀ (c v₀ + 1)) v₀ + 1) = c := by
          funext v
          by_cases hv : v = v₀
          · subst hv; simp [add_assoc, h11]
          · simp [hv]
        exact congrArg (ProtocolOutcome.mk d W) hc
      right_inv := fun ω ↦ by
        rcases ω with ⟨d, W, c⟩
        have hc : Function.update (Function.update c v₀ (c v₀ + 1)) v₀
            ((Function.update c v₀ (c v₀ + 1)) v₀ + 1) = c := by
          funext v
          by_cases hv : v = v₀
          · subst hv; simp [add_assoc, h11]
          · simp [hv]
        exact congrArg (ProtocolOutcome.mk d W) hc }
  have hmeas_flip : ∀ ω : ProtocolOutcome G,
      (protocolMeasure G (1 / 2)).real {flip ω} = (protocolMeasure G (1 / 2)).real {ω} := by
    intro ω
    rw [protocolMeasure_real_singleton hE hp, protocolMeasure_real_singleton hE hp]
    congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hhalf : ∀ x : ZMod 2, (if x = 0 then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := fun x ↦ by
      split_ifs <;> norm_num
    rw [hhalf _, hhalf _]
  have hflip_coin : ∀ (ω : ProtocolOutcome G) (v : V),
      (flip ω).clientCoin v = Function.update ω.clientCoin v₀ (ω.clientCoin v₀ + 1) v :=
    fun _ _ ↦ rfl
  have hflip_edge : ∀ ω : ProtocolOutcome G, (flip ω).desiredEdge = ω.desiredEdge := fun _ ↦ rfl
  have hquery_flip : ∀ ω : ProtocolOutcome G, query P n (flip ω) j = query P n ω j + 1 := by
    intro ω
    rw [query_apply, query_apply, hflip_coin, hflip_coin, hflip_edge]
    by_cases hlt : P.partIdx n < P.partIdx j.1
    · have hv₀ : v₀ = n := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      simp only [hlt, ↓reduceIte, hv₀, Function.update_self]
    · have hv₀ : v₀ = j.1 := ite_eq_right_iff.mpr fun h ↦ absurd h hlt
      simp only [hlt, ↓reduceIte, hv₀, Function.update_self]
      ring
  have hswap : (protocolMeasure G (1 / 2)).real {ω | ω.desiredEdge = e ∧ query P n ω j = 0} =
      (protocolMeasure G (1 / 2)).real {ω | ω.desiredEdge = e ∧ query P n ω j = 1} := by
    rw [protocolMeasure_real_eq_sum hE hp, protocolMeasure_real_eq_sum hE hp, ← flip.sum_comp]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hiff : flip ω ∈ {ω' : ProtocolOutcome G | ω'.desiredEdge = e ∧ query P n ω' j = 0} ↔
        ω ∈ {ω' : ProtocolOutcome G | ω'.desiredEdge = e ∧ query P n ω' j = 1} := by
      change (flip ω).desiredEdge = e ∧ query P n (flip ω) j = 0 ↔
        ω.desiredEdge = e ∧ query P n ω j = 1
      rw [hflip_edge ω, hquery_flip ω]
      generalize query P n ω j = x
      rcases zmod2_eq_zero_or_eq_one x with rfl | rfl <;> simp [h10, h11]
    rw [if_ctx_congr hiff (fun _ ↦ hmeas_flip ω) (fun _ ↦ rfl)]
  have hsum_e : (protocolMeasure G (1 / 2)).real {ω | ω.desiredEdge = e ∧ query P n ω j = 0} +
      (protocolMeasure G (1 / 2)).real {ω | ω.desiredEdge = e ∧ query P n ω j = 1} =
      (G.edgeFinset.card : ℝ)⁻¹ := by
    have : IsProbabilityMeasure (protocolMeasure G (1 / 2)) :=
      isProbabilityMeasure_protocolMeasure hE hp
    have hunion : {ω : ProtocolOutcome G | ω.desiredEdge = e ∧ query P n ω j = 0} ∪
        {ω | ω.desiredEdge = e ∧ query P n ω j = 1} =
        ProtocolOutcome.desiredEdge ⁻¹' {e} := by
      ext ω
      change (ω.desiredEdge = e ∧ query P n ω j = 0) ∨
          (ω.desiredEdge = e ∧ query P n ω j = 1) ↔ ω.desiredEdge = e
      generalize query P n ω j = x
      rcases zmod2_eq_zero_or_eq_one x with rfl | rfl <;> tauto
    have hdisj : Disjoint {ω : ProtocolOutcome G | ω.desiredEdge = e ∧ query P n ω j = 0}
        {ω | ω.desiredEdge = e ∧ query P n ω j = 1} :=
      Set.disjoint_left.mpr fun ω h₀ h₁ ↦ h10 (h₁.2.symm.trans h₀.2)
    rw [Measure.real, Measure.real, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measure_union hdisj .of_discrete, hunion, ← Measure.real, desiredEdge_prob hE hp e]
  rcases zmod2_eq_zero_or_eq_one b with rfl | rfl <;> linarith

/-- Remark 1 (`rem:boundary`): at $p = 1/2$, every individual query bit has marginal
$\mathrm{Bern}(1/2)$. -/
theorem prob_query_apply_half (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    (n : V) (j : ↥(G.neighborFinset n)) (b : ZMod 2) :
    (protocolMeasure G (1 / 2)).real {ω | query P n ω j = b} = 1 / 2 := by
  have hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have : IsProbabilityMeasure (protocolMeasure G (1 / 2)) :=
    isProbabilityMeasure_protocolMeasure hE hp
  have hpart : {ω : ProtocolOutcome G | query P n ω j = b} =
      ⋃ e : ↥G.edgeFinset, {ω | ω.desiredEdge = e ∧ query P n ω j = b} := by
    ext ω; simp
  have hdisj : Pairwise fun e₁ e₂ : ↥G.edgeFinset ↦
      Disjoint {ω : ProtocolOutcome G | ω.desiredEdge = e₁ ∧ query P n ω j = b}
        {ω | ω.desiredEdge = e₂ ∧ query P n ω j = b} := by
    intro e₁ e₂ hne; exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  rw [hpart, Measure.real, measure_iUnion hdisj fun _ ↦ .of_discrete, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  change (∑ e : ↥G.edgeFinset,
    (protocolMeasure G (1 / 2)).real {ω | ω.desiredEdge = e ∧ query P n ω j = b}) = 1 / 2
  simp_rw [prob_desiredEdge_query_apply_half P hE n j _ b, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul, ← mul_assoc]
  have hK0 : (G.edgeFinset.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne'
  rw [mul_inv_cancel₀ hK0, one_mul]

/-- Remark 1 (`rem:boundary`): at $p = 1/2$, every individual query bit is independent of $\theta$.
-/
theorem query_apply_indepFun_desiredEdge_half (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) (n : V) (j : ↥(G.neighborFinset n)) :
    @ProbabilityTheory.IndepFun (ProtocolOutcome G) (ZMod 2) ↥G.edgeFinset inferInstance
      inferInstance ⊤ (fun ω ↦ query P n ω j) ProtocolOutcome.desiredEdge
      (protocolMeasure G (1 / 2)) := by
  let _ : MeasurableSpace ↥G.edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥G.edgeFinset := ⟨fun _ ↦ trivial⟩
  have hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have : IsProbabilityMeasure (protocolMeasure G (1 / 2)) :=
    isProbabilityMeasure_protocolMeasure hE hp
  refine indepFun_of_prob_eq_mul Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable fun b e ↦ ?_
  have hpre : {ω : ProtocolOutcome G | ProtocolOutcome.desiredEdge ω = e} =
      ProtocolOutcome.desiredEdge ⁻¹' {e} := rfl
  have hset : {ω : ProtocolOutcome G | query P n ω j = b ∧ ω.desiredEdge = e} =
      {ω : ProtocolOutcome G | ω.desiredEdge = e ∧ query P n ω j = b} := by
    ext ω; simp [and_comm]
  rw [hpre, hset, desiredEdge_prob hE hp e, prob_query_apply_half P hE n j b, mul_comm]
  exact prob_desiredEdge_query_apply_half P hE n j e b

/-- At $p = 1$, all client coins are $0$ almost surely. -/
theorem prob_clientCoin_eq_zero_one (hE : G.edgeFinset.Nonempty) :
    (protocolMeasure G 1).real {ω | ∀ v : V, ω.clientCoin v = 0} = 1 := by
  classical
  have hp : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have : IsProbabilityMeasure (protocolMeasure G 1) := isProbabilityMeasure_protocolMeasure hE hp
  rw [protocolMeasure_real_eq_sum hE hp, sum_protocolOutcome]
  have hsingle : ∀ e : ↥G.edgeFinset,
      (∑ W : ↥G.edgeFinset → ZMod 2, ∑ c : V → ZMod 2,
        if ({ desiredEdge := e, storedFile := W, clientCoin := c } : ProtocolOutcome G) ∈
            {ω | ∀ v : V, ω.clientCoin v = 0} then
          (protocolMeasure G 1).real {{ desiredEdge := e, storedFile := W, clientCoin := c }}
        else 0) = (G.edgeFinset.card : ℝ)⁻¹ := by
    intro e
    have hinner : ∀ W : ↥G.edgeFinset → ZMod 2,
        (∑ c : V → ZMod 2,
          if ({ desiredEdge := e, storedFile := W, clientCoin := c } : ProtocolOutcome G) ∈
              {ω | ∀ v : V, ω.clientCoin v = 0} then
            (protocolMeasure G 1).real {{ desiredEdge := e, storedFile := W, clientCoin := c }}
          else 0) = (G.edgeFinset.card : ℝ)⁻¹ * ((2 : ℝ) ^ G.edgeFinset.card)⁻¹ := by
      intro W
      rw [Finset.sum_eq_single (0 : V → ZMod 2)]
      · simp [protocolMeasure_real_singleton hE hp]
      · intro c _ hc0
        have hex : ∃ v : V, c v ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hc0 (funext hall)
        obtain ⟨v, hv⟩ := hex
        have hnot :
            ({ desiredEdge := e, storedFile := W, clientCoin := c } : ProtocolOutcome G) ∉
              {ω | ∀ u : V, ω.clientCoin u = 0} := fun h ↦ hv (h v)
        simp [hnot]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_coe, nsmul_eq_mul]
    push_cast
    have h20 : (2 : ℝ) ^ G.edgeFinset.card ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [← mul_assoc, mul_comm ((2 : ℝ) ^ G.edgeFinset.card) (G.edgeFinset.card : ℝ)⁻¹,
      mul_assoc, mul_inv_cancel₀ h20, mul_one]
  simp_rw [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hK0 : (G.edgeFinset.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne'
  exact mul_inv_cancel₀ hK0

/-- At $p = 1$, every upstream query bit reduces almost surely to the edge indicator
$\mathbf{1}[\theta = \{m, n\}]$. -/
theorem prob_queryUp_one (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty) (n : V) :
    (protocolMeasure G 1).real
      {ω | ∀ m : ↥(P.upstreamNeighbors n),
        queryUp P n ω m = if (ω.desiredEdge : Sym2 V) = s(m.1, n) then 1 else 0} = 1 := by
  have hp : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have : IsProbabilityMeasure (protocolMeasure G 1) := isProbabilityMeasure_protocolMeasure hE hp
  have hsub : {ω : ProtocolOutcome G | ∀ v : V, ω.clientCoin v = 0} ⊆
      {ω | ∀ m : ↥(P.upstreamNeighbors n),
        queryUp P n ω m = if (ω.desiredEdge : Sym2 V) = s(m.1, n) then 1 else 0} := by
    intro ω hω m
    rw [queryUp_apply, hω m.1, zero_add]
  refine le_antisymm ?_ ?_
  · have hle := measureReal_mono (μ := protocolMeasure G 1)
      (Set.subset_univ {ω : ProtocolOutcome G | ∀ m : ↥(P.upstreamNeighbors n),
        queryUp P n ω m = if (ω.desiredEdge : Sym2 V) = s(m.1, n) then 1 else 0})
      (measure_ne_top _ _)
    rwa [probReal_univ] at hle
  · conv_lhs => rw [← prob_clientCoin_eq_zero_one hE]
    exact measureReal_mono hsub (measure_ne_top _ _)

/-- At $p = 1$, per-server MI leakage reduces to $H(Q_n^{\uparrow})$. -/
@[simp]
theorem miLeakage_one (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty) (n : V) :
    miLeakage P 1 n = queryUpEntropyBits P 1 n := by
  have hp : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  rw [miLeakage_eq_queryUpEntropyBits_sub P hE hp n, binEntropyBits_one, mul_zero, sub_zero]

private noncomputable def bscWeight {ι : Type*} [Fintype ι] (δ : ℝ) (q q' : ι → ZMod 2) : ℝ :=
  ∏ m : ι, if q' m = q m then 1 - δ else δ

private lemma bscWeight_nonneg {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1)
    (q q' : ι → ZMod 2) :
    0 ≤ bscWeight δ q q' := by
  refine Finset.prod_nonneg fun m _ ↦ ?_
  split_ifs <;> linarith [hδ.1, hδ.2]

private lemma sum_bscWeight_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (δ : ℝ)
    (q : ι → ZMod 2) :
    (∑ q' : ι → ZMod 2, bscWeight δ q q') = 1 := by
  dsimp only [bscWeight]
  rw [← Fintype.prod_sum (fun (m : ι) (b : ZMod 2) ↦ if b = q m then 1 - δ else δ)]
  refine Finset.prod_eq_one fun m _ ↦ ?_
  rw [sum_zmod2]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod2_eq_zero_or_eq_one (q m) with h | h
  · simp [h, h01.symm]
  · simp [h, h01]

private lemma sum_upQueryCondProb_mul_bscWeight (P : SeqIndepPartition G) (n : V)
    (e : ↥G.edgeFinset) {p₁ p₂ δ : ℝ}
    (hp₁ : (1 - δ) * p₂ + δ * (1 - p₂) = p₁)
    (q' : ↥(P.upstreamNeighbors n) → ZMod 2) :
    (∑ q : ↥(P.upstreamNeighbors n) → ZMod 2,
      upQueryCondProb P p₂ n e q * bscWeight δ q q') = upQueryCondProb P p₁ n e q' := by
  have h1p₁ : (1 - δ) * (1 - p₂) + δ * p₂ = 1 - p₁ := by linarith
  have hprod : ∀ q : ↥(P.upstreamNeighbors n) → ZMod 2,
      upQueryCondProb P p₂ n e q * bscWeight δ q q' =
        ∏ m : ↥(P.upstreamNeighbors n),
          (if q m + (if (e : Sym2 V) = s(m.1, n) then 1 else 0) = 0 then p₂ else 1 - p₂) *
            (if q' m = q m then 1 - δ else δ) := by
    intro q
    rw [upQueryCondProb_def, bscWeight, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (m : ↥(P.upstreamNeighbors n)) (b : ZMod 2) ↦
    (if b + (if (e : Sym2 V) = s(m.1, n) then 1 else 0) = 0 then p₂ else 1 - p₂) *
      (if q' m = b then 1 - δ else δ)),
    upQueryCondProb_def]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [sum_zmod2]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_eq_one (q' m) with hq' | hq' <;>
    by_cases he : (e : Sym2 V) = s(m.1, n) <;>
    · simp [hq', he, h10, h11]
      linarith [hp₁, h1p₁]

private noncomputable def bscPairPMF (P : SeqIndepPartition G) (n : V) {δ : ℝ}
    (hδ : δ ∈ Set.Icc 0 1)
    (z : ↥G.edgeFinset × (↥(P.upstreamNeighbors n) → ZMod 2)) :
    PMF (↥G.edgeFinset × (↥(P.upstreamNeighbors n) → ZMod 2)) :=
  PMF.ofFintype (fun z' ↦
      if z'.1 = z.1 then ENNReal.ofReal (bscWeight δ z.2 z'.2) else 0) <| by
    rw [Fintype.sum_prod_type]
    have houter : ∀ e' : ↥G.edgeFinset,
        (∑ q' : ↥(P.upstreamNeighbors n) → ZMod 2,
          if e' = z.1 then ENNReal.ofReal (bscWeight δ z.2 q') else 0) =
        if e' = z.1 then 1 else 0 := by
      intro e'
      by_cases he : e' = z.1
      · subst he
        simp only [↓reduceIte]
        rw [← ENNReal.ofReal_sum_of_nonneg fun q' _ ↦ bscWeight_nonneg hδ z.2 q',
          sum_bscWeight_eq_one, ENNReal.ofReal_one]
      · simp [he]
    simp [houter]

private lemma bscPairPMF_toMeasure_real [MeasurableSpace ↥G.edgeFinset]
    [MeasurableSingletonClass ↥G.edgeFinset] (P : SeqIndepPartition G) (n : V) {δ : ℝ}
    (hδ : δ ∈ Set.Icc 0 1)
    (z z' : ↥G.edgeFinset × (↥(P.upstreamNeighbors n) → ZMod 2)) :
    (bscPairPMF P n hδ z).toMeasure.real {z'} =
      if z'.1 = z.1 then bscWeight δ z.2 z'.2 else 0 := by
  rw [Measure.real, (bscPairPMF P n hδ z).toMeasure_apply_singleton _ (measurableSet_singleton _),
    bscPairPMF, PMF.ofFintype_apply]
  split_ifs
  · exact ENNReal.toReal_ofReal (bscWeight_nonneg hδ z.2 z'.2)
  · simp

/-- Per-server mutual information leakage is monotone nondecreasing in the coin bias parameter
$p \in [1/2, 1]$. -/
theorem monotoneOn_miLeakage (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty) (n : V) :
    MonotoneOn (fun p ↦ miLeakage P p n) (Set.Icc (1 / 2) 1) := by
  intro p₁ hp₁_half p₂ hp₂_half hp₁₂
  rcases eq_or_lt_of_le hp₂_half.1 with hp₂_eq | hp₂_gt
  · have hp_eq : p₁ = p₂ := le_antisymm hp₁₂ (hp₂_eq ▸ hp₁_half.1)
    subst hp_eq
    exact le_rfl
  · have hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp₁_half.1], hp₁_half.2⟩
    have hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp₂_half.1], hp₂_half.2⟩
    have hden : 0 < 2 * p₂ - 1 := by linarith
    have hden_ne : 2 * p₂ - 1 ≠ 0 := hden.ne'
    let δ : ℝ := (p₂ - p₁) / (2 * p₂ - 1)
    have hδ : δ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (sub_nonneg.mpr hp₁₂) hden.le, ?_⟩
      rw [div_le_one hden]
      linarith [hp₁_half.1, hp₂_half.2]
    have hbsc : (1 - δ) * p₂ + δ * (1 - p₂) = p₁ := by
      dsimp only [δ]
      rw [one_sub_div hden_ne, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        div_eq_iff hden_ne]
      ring
    change miLeakage P p₁ n ≤ miLeakage P p₂ n
    rw [miLeakage_eq_mutualInfo_queryUp P hE hp₁ n, miLeakage_eq_mutualInfo_queryUp P hE hp₂ n]
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
    let E := ↥G.edgeFinset
    let Q := ↥(P.upstreamNeighbors n) → ZMod 2
    let _ : MeasurableSpace E := ⊤
    have _ : MeasurableSingletonClass E := ⟨fun _ ↦ trivial⟩
    have _ : IsProbabilityMeasure (protocolMeasure G p₁) :=
      isProbabilityMeasure_protocolMeasure hE hp₁
    have _ : IsProbabilityMeasure (protocolMeasure G p₂) :=
      isProbabilityMeasure_protocolMeasure hE hp₂
    let ρ₁ : Measure (E × Q) :=
      (protocolMeasure G p₁).map fun ω ↦ (ω.desiredEdge, queryUp P n ω)
    let ρ₂ : Measure (E × Q) :=
      (protocolMeasure G p₂).map fun ω ↦ (ω.desiredEdge, queryUp P n ω)
    let κ : Kernel (E × Q) (E × Q) :=
      ⟨fun z ↦ (bscPairPMF P n hδ z).toMeasure, measurable_of_finite _⟩
    have _ : IsMarkovKernel κ := ⟨fun z ↦ PMF.toMeasure.isProbabilityMeasure _⟩
    have hbind_real : ∀ (α : Measure (E × Q)) [IsProbabilityMeasure α] (e' : E) (q' : Q),
        (κ ∘ₘ α).real {(e', q')} = ∑ q : Q, α.real {(e', q)} * bscWeight δ q q' := by
      intro α _ e' q'
      rw [Measure.comp_eq_sum_of_countable, Measure.real,
        Measure.sum_apply _ (measurableSet_singleton _), tsum_fintype,
        ENNReal.toReal_sum fun z _ ↦ by
          rw [smul_apply, smul_eq_mul]
          exact ENNReal.mul_ne_top (measure_ne_top α _) (measure_ne_top (κ z) _)]
      have hterm : ∀ z : E × Q,
          (α {z} • κ z).real {(e', q')} =
            if z.1 = e' then α.real {z} * bscWeight δ z.2 q' else 0 := by
        intro z
        rw [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ← Measure.real]
        change α.real {z} * (bscPairPMF P n hδ z).toMeasure.real {(e', q')} = _
        rw [bscPairPMF_toMeasure_real P n hδ z (e', q')]
        by_cases hze : e' = z.1
        · subst hze
          simp
        · simp [hze, Ne.symm hze]
      change (∑ z : E × Q, (α {z} • κ z).real {(e', q')}) = _
      simp_rw [hterm, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp
    have hρ_real : ∀ {p : ℝ}, p ∈ Set.Icc (0 : ℝ) 1 → ∀ (e : E) (q : Q),
        ((protocolMeasure G p).map fun ω ↦ (ω.desiredEdge, queryUp P n ω)).real {(e, q)} =
          (G.edgeFinset.card : ℝ)⁻¹ * upQueryCondProb P p n e q := by
      intro p hp e q
      have _ : IsProbabilityMeasure (protocolMeasure G p) :=
        isProbabilityMeasure_protocolMeasure hE hp
      rw [measureReal_map_singleton (protocolMeasure G p) Measurable.of_discrete.aemeasurable
        (e, q)]
      have hs : {ω : ProtocolOutcome G | (ω.desiredEdge, queryUp P n ω) = (e, q)} =
          {ω | ω.desiredEdge = e ∧ queryUp P n ω = q} := by
        ext ω
        simp [Prod.ext_iff]
      rw [hs]
      exact prob_desiredEdge_queryUp P hE hp n e q
    have hρ_prod_real : ∀ {p : ℝ}, p ∈ Set.Icc (0 : ℝ) 1 → ∀ (e : E) (q : Q),
        (((protocolMeasure G p).map fun ω ↦ (ω.desiredEdge, queryUp P n ω)).fst.prod
          ((protocolMeasure G p).map fun ω ↦ (ω.desiredEdge, queryUp P n ω)).snd).real
            {(e, q)} =
          (G.edgeFinset.card : ℝ)⁻¹ *
            ∑ e'' : E, (G.edgeFinset.card : ℝ)⁻¹ * upQueryCondProb P p n e'' q := by
      intro p hp e q
      have _ : IsProbabilityMeasure (protocolMeasure G p) :=
        isProbabilityMeasure_protocolMeasure hE hp
      have hθ : AEMeasurable (ProtocolOutcome.desiredEdge : ProtocolOutcome G → E)
          (protocolMeasure G p) := Measurable.of_discrete.aemeasurable
      have hQu : AEMeasurable (queryUp P n) (protocolMeasure G p) :=
        Measurable.of_discrete.aemeasurable
      have hpre : {ω : ProtocolOutcome G | ω.desiredEdge = e} =
          ProtocolOutcome.desiredEdge ⁻¹' {e} := rfl
      rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
        ← Measure.real, ← Measure.real, Measure.fst_map_prodMk₀ hθ hQu,
        Measure.snd_map_prodMk₀ hθ hQu, measureReal_map_singleton _ hθ e,
        measureReal_map_singleton _ hQu q, hpre, desiredEdge_prob hE hp e,
        prob_queryUp_eq_sum P hE hp n q]
    have hcomp_joint : κ ∘ₘ ρ₂ = ρ₁ := by
      refine Measure.ext_of_singleton fun ⟨e', q'⟩ ↦ ?_
      refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
      change (κ ∘ₘ ρ₂).real {(e', q')} = ρ₁.real {(e', q')}
      rw [hbind_real ρ₂ e' q']
      dsimp only [ρ₁, ρ₂, E, Q]
      simp_rw [hρ_real hp₂ e', hρ_real hp₁ e' q', mul_assoc, ← Finset.mul_sum]
      rw [sum_upQueryCondProb_mul_bscWeight P n e' hbsc q']
    have hcomp_prod : κ ∘ₘ (ρ₂.fst.prod ρ₂.snd) = ρ₁.fst.prod ρ₁.snd := by
      refine Measure.ext_of_singleton fun ⟨e', q'⟩ ↦ ?_
      refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
      change (κ ∘ₘ (ρ₂.fst.prod ρ₂.snd)).real {(e', q')} = (ρ₁.fst.prod ρ₁.snd).real {(e', q')}
      rw [hbind_real (ρ₂.fst.prod ρ₂.snd) e' q']
      dsimp only [ρ₁, ρ₂, E, Q]
      rw [hρ_prod_real hp₁ e' q']
      simp_rw [hρ_prod_real hp₂ e']
      have hswap : (∑ q : ↥(P.upstreamNeighbors n) → ZMod 2,
          ((G.edgeFinset.card : ℝ)⁻¹ *
            ∑ e'' : ↥G.edgeFinset,
              (G.edgeFinset.card : ℝ)⁻¹ * upQueryCondProb P p₂ n e'' q) *
            bscWeight δ q q') =
          (G.edgeFinset.card : ℝ)⁻¹ *
            ∑ e'' : ↥G.edgeFinset, (G.edgeFinset.card : ℝ)⁻¹ *
              ∑ q : ↥(P.upstreamNeighbors n) → ZMod 2,
                upQueryCondProb P p₂ n e'' q * bscWeight δ q q' := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      rw [hswap]
      congr 1
      refine Finset.sum_congr rfl fun e'' _ ↦ ?_
      rw [sum_upQueryCondProb_mul_bscWeight P n e'' hbsc q']
    have hdpi : InformationTheory.mutualInfo ρ₁ ≤ InformationTheory.mutualInfo ρ₂ := by
      rw [InformationTheory.mutualInfo_def ρ₁, InformationTheory.mutualInfo_def ρ₂,
        ← hcomp_prod, ← hcomp_joint]
      exact InformationTheory.klDiv_comp_right_le ρ₂ (ρ₂.fst.prod ρ₂.snd) κ
    have hne₁ : InformationTheory.mutualInfo ρ₁ ≠ ⊤ :=
      InformationTheory.mutualInfo_ne_top_of_fintype ρ₁
    have hne₂ : InformationTheory.mutualInfo ρ₂ ≠ ⊤ :=
      InformationTheory.mutualInfo_ne_top_of_fintype ρ₂
    rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def]
    exact (ENNReal.toReal_le_toReal hne₁ hne₂).mpr hdpi

end BoundaryAndMonotonicity

end Papers.arxiv_2607_21014
