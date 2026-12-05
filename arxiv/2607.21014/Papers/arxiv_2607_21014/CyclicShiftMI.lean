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

public import Papers.arxiv_2607_21014.CyclicShiftGain

/-!
# Cyclic-Shift Protocol Mutual Information Leakage Bound and Boundaries

This module proves Part (ii) of Theorem 4 (`thm:shift_leakage`, equation `eq:shift_mi`) for
Protocol 2 on `completeGraph V` (`arXiv:2607.21014v1`), together with the $p = 1/2$ strict-privacy
boundary (`shiftMILeakage_half`) and the $N = 2$ degenerate case (`shiftMILeakage_card_two`).
All results in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_21014.shiftMILeakage_le_avg`,
  `Papers.arxiv_2607_21014.shiftMILeakage_le_avg_sub`: Theorem 4(ii) upper bound (`eq:shift_mi`),
  $\varepsilon_{\mathrm{shift}}^{\mathrm{MI}} \le
  \frac{1}{N} \sum_{s=2}^N \varepsilon_{v_s}^{\mathrm{MI}}$,
  and explicit entropy-difference expansion.
* `Papers.arxiv_2607_21014.shiftMILeakage_card_two`,
  `Papers.arxiv_2607_21014.shiftMILeakage_half`: vanishing MI leakage for $N = 2$ and at
  $p = 1/2$ for all $N \ge 2$.

## Source correspondence

* Theorem 4(ii) (`thm:shift_leakage`, equation `eq:shift_mi` and $p = 1/2$ boundary, proof lines
  `main.tex:879–894`) of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_21014

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory SimpleGraph

section CyclicShiftMILeakage

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma measureReal_map_singleton {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure Ω) {f : Ω → α} (hf : AEMeasurable f μ) (a : α) :
    (μ.map f).real {a} = μ.real {ω | f ω = a} := by
  rw [Measure.real, Measure.map_apply_of_aemeasurable hf (measurableSet_singleton a),
    Measure.real]
  rfl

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

private lemma shiftMeasure_real_prod_singleton (hN : 2 ≤ Fintype.card V) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (S : Set (ProtocolOutcome (completeGraph V)))
    (r : Fin (Fintype.card V)) :
    (shiftMeasure V p).real (S ×ˢ ({r} : Set (Fin (Fintype.card V)))) =
      (Fintype.card V : ℝ)⁻¹ * (protocolMeasure (completeGraph V) p).real S := by
  have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
  have hE := edgeFinset_nonempty_completeGraph hN
  have : IsProbabilityMeasure (protocolMeasure (completeGraph V) p) :=
    isProbabilityMeasure_protocolMeasure hE hp
  rw [shiftMeasure_eq_prod hN hp, Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
    show ((protocolMeasure (completeGraph V) p) S).toReal =
      (protocolMeasure (completeGraph V) p).real S from rfl,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton r), PMF.uniformFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin, mul_comm]

private lemma shiftOffset_prob (hN : 2 ≤ Fintype.card V) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (r : Fin (Fintype.card V)) :
    (shiftMeasure V p).real {x | shiftOffset x = r} = (Fintype.card V : ℝ)⁻¹ := by
  have hE := edgeFinset_nonempty_completeGraph hN
  have : IsProbabilityMeasure (protocolMeasure (completeGraph V) p) :=
    isProbabilityMeasure_protocolMeasure hE hp
  have hset : {x : ShiftOutcome V | shiftOffset x = r} =
      Set.univ ×ˢ ({r} : Set (Fin (Fintype.card V))) := by
    ext ⟨ω, r'⟩; simp [shiftOffset_def]
  rw [hset, shiftMeasure_real_prod_singleton hN hp Set.univ r, probReal_univ, mul_one]

private lemma shiftOffset_desiredEdge_prob (hN : 2 ≤ Fintype.card V) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (r : Fin (Fintype.card V))
    (e : ↥(completeGraph V).edgeFinset) :
    (shiftMeasure V p).real {x | shiftOffset x = r ∧ shiftDesiredEdge x = e} =
      (Fintype.card V : ℝ)⁻¹ * ((completeGraph V).edgeFinset.card : ℝ)⁻¹ := by
  have hE := edgeFinset_nonempty_completeGraph hN
  have hset : {x : ShiftOutcome V | shiftOffset x = r ∧ shiftDesiredEdge x = e} =
      (ProtocolOutcome.desiredEdge ⁻¹' {e}) ×ˢ ({r} : Set (Fin (Fintype.card V))) := by
    ext ⟨ω, r'⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff,
      shiftOffset_def, shiftDesiredEdge_def]
    tauto
  rw [hset, shiftMeasure_real_prod_singleton hN hp, desiredEdge_prob hE hp e]

private lemma shiftOffset_indepFun_desiredEdge (hN : 2 ≤ Fintype.card V) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    let _ : MeasurableSpace ↥(completeGraph V).edgeFinset := ⊤
    @ProbabilityTheory.IndepFun (ShiftOutcome V) (Fin (Fintype.card V))
      ↥(completeGraph V).edgeFinset inferInstance inferInstance ⊤
      shiftOffset shiftDesiredEdge (shiftMeasure V p) := by
  let _ : MeasurableSpace ↥(completeGraph V).edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥(completeGraph V).edgeFinset := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure (shiftMeasure V p) := isProbabilityMeasure_shiftMeasure hN hp
  refine indepFun_of_prob_eq_mul Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable fun r e ↦ ?_
  have hpre : {x : ShiftOutcome V | shiftDesiredEdge x = e} = shiftDesiredEdge ⁻¹' {e} := rfl
  rw [shiftOffset_desiredEdge_prob hN hp r e, shiftOffset_prob hN hp r, hpre,
    shiftDesiredEdge_prob hN hp e]

private lemma prob_shiftQuery_given_offset (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : V)
    (s : Fin (Fintype.card V)) (q : ↥((completeGraph V).neighborFinset n) → ZMod 2) :
    (shiftMeasure V p).real {x | shiftQuery P n x = q ∧ shiftOffset x = rOfPos P n s} =
      (Fintype.card V : ℝ)⁻¹ *
        (protocolMeasure (completeGraph V) p).real
          {ω | query (shiftPartition P (rOfPos P n s)) n ω = q} := by
  have hset : {x : ShiftOutcome V | shiftQuery P n x = q ∧ shiftOffset x = rOfPos P n s} =
      {ω : ProtocolOutcome (completeGraph V) |
          query (shiftPartition P (rOfPos P n s)) n ω = q} ×ˢ
        ({rOfPos P n s} : Set (Fin (Fintype.card V))) := by
    ext ⟨ω, r⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff,
      shiftQuery_def, shiftOffset_def]
    constructor
    · rintro ⟨hq, rfl⟩; exact ⟨hq, rfl⟩
    · rintro ⟨hq, rfl⟩; exact ⟨hq, rfl⟩
  rw [hset, shiftMeasure_real_prod_singleton hN hp]

private lemma prob_shiftQuery_given_offset_desiredEdge (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : V)
    (s : Fin (Fintype.card V)) (e : ↥(completeGraph V).edgeFinset)
    (q : ↥((completeGraph V).neighborFinset n) → ZMod 2) :
    (shiftMeasure V p).real
        {x | shiftQuery P n x = q ∧ shiftOffset x = rOfPos P n s ∧ shiftDesiredEdge x = e} =
      (Fintype.card V : ℝ)⁻¹ *
        (protocolMeasure (completeGraph V) p).real
          {ω | ω.desiredEdge = e ∧ query (shiftPartition P (rOfPos P n s)) n ω = q} := by
  have hset :
      {x : ShiftOutcome V |
          shiftQuery P n x = q ∧ shiftOffset x = rOfPos P n s ∧ shiftDesiredEdge x = e} =
        {ω : ProtocolOutcome (completeGraph V) |
            ω.desiredEdge = e ∧ query (shiftPartition P (rOfPos P n s)) n ω = q} ×ˢ
          ({rOfPos P n s} : Set (Fin (Fintype.card V))) := by
    ext ⟨ω, r⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff,
      shiftQuery_def, shiftOffset_def, shiftDesiredEdge_def]
    constructor
    · rintro ⟨hq, rfl, he⟩; exact ⟨⟨he, hq⟩, rfl⟩
    · rintro ⟨⟨he, hq⟩, rfl⟩; exact ⟨hq, rfl, he⟩
  rw [hset, shiftMeasure_real_prod_singleton hN hp]

private lemma condEntropyRVReal_shiftQuery_sub_eq_avg (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : V) :
    let _ : MeasurableSpace ↥(completeGraph V).edgeFinset := ⊤
    @InformationTheory.condEntropyRVReal (ShiftOutcome V)
        (↥((completeGraph V).neighborFinset n) → ZMod 2) (Fin (Fintype.card V))
        inferInstance inferInstance inferInstance inferInstance inferInstance
        (shiftQuery P n) shiftOffset (shiftMeasure V p) -
      @InformationTheory.condEntropyRVReal (ShiftOutcome V)
        (↥((completeGraph V).neighborFinset n) → ZMod 2)
        (Fin (Fintype.card V) × ↥(completeGraph V).edgeFinset)
        inferInstance inferInstance inferInstance inferInstance inferInstance
        (shiftQuery P n) (fun x ↦ (shiftOffset x, shiftDesiredEdge x)) (shiftMeasure V p) =
      (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V),
        (@InformationTheory.mutualInfoRV ↥(completeGraph V).edgeFinset
          (↥((completeGraph V).neighborFinset (P.completePartEquiv s)) → ZMod 2)
          (ProtocolOutcome (completeGraph V)) ⊤ inferInstance inferInstance
          ProtocolOutcome.desiredEdge (query P (P.completePartEquiv s))
          (protocolMeasure (completeGraph V) p)).toReal := by
  let _ : MeasurableSpace ↥(completeGraph V).edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥(completeGraph V).edgeFinset := ⟨fun _ ↦ trivial⟩
  have hE := edgeFinset_nonempty_completeGraph hN
  have : IsProbabilityMeasure (protocolMeasure (completeGraph V) p) :=
    isProbabilityMeasure_protocolMeasure hE hp
  have : IsProbabilityMeasure (shiftMeasure V p) := isProbabilityMeasure_shiftMeasure hN hp
  let μ := shiftMeasure V p
  let μ₁ := protocolMeasure (completeGraph V) p
  let Q := shiftQuery P n
  let R := shiftOffset (V := V)
  let θ := shiftDesiredEdge (V := V)
  let θ₁ : ProtocolOutcome (completeGraph V) → ↥(completeGraph V).edgeFinset :=
    ProtocolOutcome.desiredEdge
  have hQ_m : AEMeasurable Q μ := Measurable.of_discrete.aemeasurable
  have hR_m : AEMeasurable R μ := Measurable.of_discrete.aemeasurable
  have hθ_m : AEMeasurable θ μ := Measurable.of_discrete.aemeasurable
  have hRθ_m : AEMeasurable (fun x ↦ (R x, θ x)) μ := Measurable.of_discrete.aemeasurable
  have hθ₁_m : AEMeasurable θ₁ μ₁ := Measurable.of_discrete.aemeasurable
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm₁ :
      InformationTheory.condEntropyRVReal Q R μ =
        (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V),
          InformationTheory.shannonEntropyRVReal
            (query (shiftPartition P (rOfPos P n s)) n) μ₁ := by
    rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def,
      ← (shiftPosEquiv P n).sum_comp, Finset.mul_sum]
    simp_rw [shiftPosEquiv_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyReal_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have h1 : (μ.map fun x ↦ (Q x, R x)).real {(q, rOfPos P n s)} =
        (Fintype.card V : ℝ)⁻¹ *
          μ₁.real {ω | query (shiftPartition P (rOfPos P n s)) n ω = q} := by
      rw [measureReal_map_singleton μ (hQ_m.prodMk hR_m)]
      have hs : {x : ShiftOutcome V | (Q x, R x) = (q, rOfPos P n s)} =
          {x | shiftQuery P n x = q ∧ shiftOffset x = rOfPos P n s} := by
        ext x; simp [Q, R, Prod.ext_iff]
      rw [hs]
      exact prob_shiftQuery_given_offset hN P hp n s q
    have h2 : (μ.map fun x ↦ (Q x, R x)).snd.real {rOfPos P n s} = (Fintype.card V : ℝ)⁻¹ := by
      rw [Measure.snd_map_prodMk₀ hQ_m hR_m, measureReal_map_singleton μ hR_m]
      exact shiftOffset_prob hN hp (rOfPos P n s)
    have h3 : (μ₁.map (query (shiftPartition P (rOfPos P n s)) n)).real {q} =
        μ₁.real {ω | query (shiftPartition P (rOfPos P n s)) n ω = q} :=
      measureReal_map_singleton μ₁ Measurable.of_discrete.aemeasurable q
    rw [h1, h2, h3, Real.negMulLog]
    by_cases hμ : μ₁.real {ω | query (shiftPartition P (rOfPos P n s)) n ω = q} = 0
    · simp [hμ]
    · rw [div_mul_eq_div_div, div_self (inv_ne_zero hN0), one_div, Real.log_inv]; ring
  have hterm₂ :
      InformationTheory.condEntropyRVReal Q (fun x ↦ (R x, θ x)) μ =
        (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V),
          InformationTheory.condEntropyRVReal
            (query (shiftPartition P (rOfPos P n s)) n) θ₁ μ₁ := by
    rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def,
      Fintype.sum_prod_type, ← (shiftPosEquiv P n).sum_comp, Finset.mul_sum]
    simp_rw [shiftPosEquiv_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have h1 : (μ.map fun x ↦ (Q x, (R x, θ x))).real {(q, (rOfPos P n s, e))} =
        (Fintype.card V : ℝ)⁻¹ *
          μ₁.real {ω | ω.desiredEdge = e ∧ query (shiftPartition P (rOfPos P n s)) n ω = q} := by
      rw [measureReal_map_singleton μ (hQ_m.prodMk hRθ_m)]
      have hs : {x : ShiftOutcome V | (Q x, (R x, θ x)) = (q, (rOfPos P n s, e))} =
          {x | shiftQuery P n x = q ∧ shiftOffset x = rOfPos P n s ∧ shiftDesiredEdge x = e} := by
        ext x; simp [Q, R, θ, Prod.ext_iff]
      rw [hs]
      exact prob_shiftQuery_given_offset_desiredEdge hN P hp n s e q
    have h2 : (μ.map fun x ↦ (Q x, (R x, θ x))).snd.real {(rOfPos P n s, e)} =
        (Fintype.card V : ℝ)⁻¹ * ((completeGraph V).edgeFinset.card : ℝ)⁻¹ := by
      rw [Measure.snd_map_prodMk₀ hQ_m hRθ_m, measureReal_map_singleton μ hRθ_m]
      have hs : {x : ShiftOutcome V | (R x, θ x) = (rOfPos P n s, e)} =
          {x | shiftOffset x = rOfPos P n s ∧ shiftDesiredEdge x = e} := by
        ext x; simp [R, θ, Prod.ext_iff]
      rw [hs]
      exact shiftOffset_desiredEdge_prob hN hp (rOfPos P n s) e
    have h3 : (μ₁.map fun ω ↦ (query (shiftPartition P (rOfPos P n s)) n ω, θ₁ ω)).real {(q, e)} =
        μ₁.real {ω | ω.desiredEdge = e ∧ query (shiftPartition P (rOfPos P n s)) n ω = q} := by
      rw [measureReal_map_singleton μ₁ (Measurable.of_discrete.aemeasurable.prodMk hθ₁_m)]
      have hs : {ω : ProtocolOutcome (completeGraph V) |
            (query (shiftPartition P (rOfPos P n s)) n ω, θ₁ ω) = (q, e)} =
          {ω | ω.desiredEdge = e ∧ query (shiftPartition P (rOfPos P n s)) n ω = q} := by
        ext ω; simp [θ₁, Prod.ext_iff, and_comm]
      rw [hs]
    have h4 : (μ₁.map fun ω ↦ (query (shiftPartition P (rOfPos P n s)) n ω, θ₁ ω)).snd.real {e} =
        ((completeGraph V).edgeFinset.card : ℝ)⁻¹ := by
      rw [Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable hθ₁_m,
        measureReal_map_singleton μ₁ hθ₁_m e]
      exact desiredEdge_prob hE hp e
    rw [h1, h2, h3, h4]
    by_cases hμ :
        μ₁.real {ω | ω.desiredEdge = e ∧ query (shiftPartition P (rOfPos P n s)) n ω = q} = 0
    · simp [hμ]
    · rw [mul_div_mul_left _ _ (inv_ne_zero hN0)]; ring
  have hmi_shift_eq : ∀ s : Fin (Fintype.card V),
      (InformationTheory.shannonEntropyRVReal (query (shiftPartition P (rOfPos P n s)) n) μ₁ -
        InformationTheory.condEntropyRVReal
          (query (shiftPartition P (rOfPos P n s)) n) θ₁ μ₁) =
      (InformationTheory.mutualInfoRV θ₁ (query P (P.completePartEquiv s)) μ₁).toReal := by
    intro s
    rw [← InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
        Measurable.of_discrete.aemeasurable hθ₁_m,
      InformationTheory.mutualInfoRV_comm Measurable.of_discrete.aemeasurable hθ₁_m]
    obtain ⟨hperm, hjoint⟩ := condProb_shiftPartition_eq hN P hp n s
    let δ : Fin (Fintype.card V) :=
      ⟨((P.completePartEquiv.symm n).val + (Fintype.card V - s.val)) % Fintype.card V,
        Nat.mod_lt _ (Fin.pos s)⟩
    let π := shiftVertexPerm P δ
    let eEdge := completeEdgePerm π
    let eQ := completeQueryPerm π hperm
    have hcomp :
        (μ₁.map fun ω ↦ (θ₁ ω, query (shiftPartition P (rOfPos P n s)) n ω)).map
            (Prod.map eEdge.symm eQ.symm) =
          μ₁.map fun ω ↦ (θ₁ ω, query P (P.completePartEquiv s) ω) := by
      rw [Measure.map_map (Measurable.of_discrete.prodMap Measurable.of_discrete)
        Measurable.of_discrete]
      refine Measure.ext_of_singleton fun ⟨e', q'⟩ ↦ ?_
      obtain ⟨e, rfl⟩ := eEdge.symm.surjective e'
      obtain ⟨q, rfl⟩ := eQ.symm.surjective q'
      refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
      change (μ₁.map (Prod.map eEdge.symm eQ.symm ∘
          fun ω ↦ (θ₁ ω, query (shiftPartition P (rOfPos P n s)) n ω))).real
            {(eEdge.symm e, eQ.symm q)} =
        (μ₁.map fun ω ↦ (θ₁ ω, query P (P.completePartEquiv s) ω)).real
            {(eEdge.symm e, eQ.symm q)}
      rw [Measure.real, Measure.real,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
      have hpre1 :
          (Prod.map eEdge.symm eQ.symm ∘
            fun ω ↦ (θ₁ ω, query (shiftPartition P (rOfPos P n s)) n ω)) ⁻¹'
              {(eEdge.symm e, eQ.symm q)} =
            {ω | ω.desiredEdge = e ∧ query (shiftPartition P (rOfPos P n s)) n ω = q} := by
        ext ω
        simp [θ₁, Prod.ext_iff, eEdge.symm.injective.eq_iff, eQ.symm.injective.eq_iff]
      have hpre2 : (fun ω ↦ (θ₁ ω, query P (P.completePartEquiv s) ω)) ⁻¹'
            {(eEdge.symm e, eQ.symm q)} =
          {ω | ω.desiredEdge = eEdge.symm e ∧
            query P (P.completePartEquiv s) ω = eQ.symm q} := by
        ext ω; simp [θ₁, Prod.ext_iff]
      rw [hpre1, hpre2]
      exact hjoint e q
    have hmi_raw :
        InformationTheory.mutualInfoRV θ₁ (query (shiftPartition P (rOfPos P n s)) n) μ₁ =
          InformationTheory.mutualInfoRV θ₁ (query P (P.completePartEquiv s)) μ₁ := by
      refine le_antisymm ?_ ?_
      · rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def]
        have hback :
            (μ₁.map fun ω ↦ (θ₁ ω, query (shiftPartition P (rOfPos P n s)) n ω)) =
              (μ₁.map fun ω ↦ (θ₁ ω, query P (P.completePartEquiv s) ω)).map
                (Prod.map eEdge eQ) := by
          rw [← hcomp, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          have hid : (Prod.map eEdge eQ ∘ Prod.map eEdge.symm eQ.symm) = id := by
            ext ⟨a, b⟩ <;> simp
          rw [hid, Measure.map_id]
        conv_lhs => rw [hback]
        exact InformationTheory.mutualInfo_map_prodMap_le _ Measurable.of_discrete
          Measurable.of_discrete
      · rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def, ← hcomp]
        exact InformationTheory.mutualInfo_map_prodMap_le _ Measurable.of_discrete
          Measurable.of_discrete
    exact congrArg ENNReal.toReal hmi_raw
  change InformationTheory.condEntropyRVReal Q R μ -
      InformationTheory.condEntropyRVReal Q (fun x ↦ (R x, θ x)) μ = _
  rw [hterm₁, hterm₂, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ hmi_shift_eq s

/-- Theorem 4(ii) (`thm:shift_leakage`, `eq:shift_mi`): per-server mutual information leakage under
Protocol 2 is at most the average of Protocol 1 per-server MI leakages over all $N$ positions. -/
theorem shiftMILeakage_le_avg (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : V) :
    shiftMILeakage P p n ≤
      (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V),
        miLeakage P p (P.completePartEquiv s) := by
  let _ : MeasurableSpace ↥(completeGraph V).edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥(completeGraph V).edgeFinset := ⟨fun _ ↦ trivial⟩
  have hE := edgeFinset_nonempty_completeGraph hN
  have : IsProbabilityMeasure (protocolMeasure (completeGraph V) p) :=
    isProbabilityMeasure_protocolMeasure hE hp
  have : IsProbabilityMeasure (shiftMeasure V p) := isProbabilityMeasure_shiftMeasure hN hp
  let μ := shiftMeasure V p
  let μ₁ := protocolMeasure (completeGraph V) p
  let Q := shiftQuery P n
  let R := shiftOffset (V := V)
  let θ := shiftDesiredEdge (V := V)
  have hQ_m : AEMeasurable Q μ := Measurable.of_discrete.aemeasurable
  have hR_m : AEMeasurable R μ := Measurable.of_discrete.aemeasurable
  have hθ_m : AEMeasurable θ μ := Measurable.of_discrete.aemeasurable
  have hQR_m : AEMeasurable (fun x ↦ (Q x, R x)) μ := Measurable.of_discrete.aemeasurable
  have hmi_le :
      (InformationTheory.mutualInfoRV θ Q μ).toReal ≤
        (InformationTheory.mutualInfoRV θ (fun x ↦ (Q x, R x)) μ).toReal := by
    have hdpi := InformationTheory.mutualInfoRV_comp_le (X := θ) (Y := fun x ↦ (Q x, R x))
      (P := μ) (f := id) (g := Prod.fst) hθ_m hQR_m measurable_id measurable_fst
    have hfin := InformationTheory.mutualInfoRV_ne_top_of_fintype θ (fun x ↦ (Q x, R x)) μ
    have hfinQ := InformationTheory.mutualInfoRV_ne_top_of_fintype θ Q μ
    exact (ENNReal.toReal_le_toReal hfinQ hfin).mpr hdpi
  have hind : R ⟂ᵢ[μ] θ := shiftOffset_indepFun_desiredEdge hN hp
  have hcond_R :
      InformationTheory.condEntropyRVReal R θ μ = InformationTheory.shannonEntropyRVReal R μ :=
    (InformationTheory.condEntropyRVReal_eq_shannonEntropyRVReal_iff hR_m hθ_m).mpr hind
  have hmi_expand :
      (InformationTheory.mutualInfoRV θ (fun x ↦ (Q x, R x)) μ).toReal =
        InformationTheory.condEntropyRVReal Q R μ -
          InformationTheory.condEntropyRVReal Q (fun x ↦ (R x, θ x)) μ := by
    rw [InformationTheory.mutualInfoRV_comm hθ_m hQR_m,
      InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hQR_m hθ_m,
      InformationTheory.shannonEntropyRVReal_prod_eq_right hQ_m hR_m,
      InformationTheory.condEntropyRVReal_prod_left hQ_m hR_m hθ_m, hcond_R]
    ring
  rw [shiftMILeakage_eq_mutualInfo_query hN P hp n]
  calc
    (@InformationTheory.mutualInfoRV ↥(completeGraph V).edgeFinset
        (↥((completeGraph V).neighborFinset n) → ZMod 2) (ShiftOutcome V)
        ⊤ inferInstance inferInstance shiftDesiredEdge
        (shiftQuery P n) (shiftMeasure V p)).toReal / Real.log 2
      ≤ (InformationTheory.condEntropyRVReal Q R μ -
          InformationTheory.condEntropyRVReal Q (fun x ↦ (R x, θ x)) μ) / Real.log 2 := by
        refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
        exact hmi_le.trans_eq hmi_expand
    _ = (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V),
          miLeakage P p (P.completePartEquiv s) := by
        rw [condEntropyRVReal_shiftQuery_sub_eq_avg hN P hp n]
        simp_rw [miLeakage_eq_mutualInfo_query P hE hp, ← Finset.sum_div, mul_div_assoc']

/-- Theorem 4(ii) (`thm:shift_leakage`, `eq:shift_mi`): expanded form summing over positions
$s \ge 2$ (0-indexed $s \ne 0$) of $[H(Q_{v_s}^\uparrow) - (s - 1) H_b(p)]$. -/
theorem shiftMILeakage_le_avg_sub (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) (n : V) :
    shiftMILeakage P p n ≤
      (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V),
        if s.val = 0 then 0 else queryUpEntropyBits P p (P.completePartEquiv s) -
          (s.val : ℝ) * binEntropyBits p := by
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  refine (shiftMILeakage_le_avg hN P hp01 n).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs0 : s.val = 0
  · have hs_eq : s = ⟨0, by omega⟩ := Fin.ext hs0
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h, hs_eq, miLeakage_completeGraph_zero hN P hp]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0, miLeakage_completeGraph hN P hp s]

/-- Boundary behavior for $K_2$ (`Fintype.card V = 2`): since $K_2$ has only one edge, $\theta$ is
deterministic and `shiftMILeakage` vanishes identically on $[0, 1]$. -/
theorem shiftMILeakage_card_two (hN : Fintype.card V = 2)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : V) :
    shiftMILeakage P p n = 0 := by
  let _ : MeasurableSpace ↥(completeGraph V).edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥(completeGraph V).edgeFinset := ⟨fun _ ↦ trivial⟩
  have hN2 : 2 ≤ Fintype.card V := by omega
  have : IsProbabilityMeasure (shiftMeasure V p) := isProbabilityMeasure_shiftMeasure hN2 hp
  have hcard1 : Fintype.card ↥(completeGraph V).edgeFinset = 1 := by
    rw [Fintype.card_coe, card_edgeFinset_completeGraph, hN]
  have hsub : Subsingleton ↥(completeGraph V).edgeFinset := Fintype.card_le_one_iff_subsingleton.mp
    hcard1.le
  obtain ⟨e₀⟩ := Finset.Nonempty.to_subtype (edgeFinset_nonempty_completeGraph hN2)
  have hconst : (shiftDesiredEdge : ShiftOutcome V → ↥(completeGraph V).edgeFinset) = fun _ ↦ e₀ :=
    funext fun _ ↦ Subsingleton.elim _ _
  have hind :
      (shiftDesiredEdge : ShiftOutcome V → ↥(completeGraph V).edgeFinset) ⟂ᵢ[shiftMeasure V p]
        shiftQuery P n := by
    rw [hconst]
    exact indepFun_const_left e₀ (shiftQuery P n)
  have hmi : InformationTheory.mutualInfoRV shiftDesiredEdge (shiftQuery P n)
      (shiftMeasure V p) = 0 :=
    (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).mpr hind
  rw [shiftMILeakage_eq_mutualInfo_query hN2 P hp n, hmi, ENNReal.toReal_zero, zero_div]

/-- Fair-coin boundary for Protocol 2 (`p = 1 / 2`): every server has zero MI leakage for all
$N \ge 2$. -/
theorem shiftMILeakage_half (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) (n : V) :
    shiftMILeakage P (1 / 2) n = 0 := by
  let _ : MeasurableSpace ↥(completeGraph V).edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥(completeGraph V).edgeFinset := ⟨fun _ ↦ trivial⟩
  have hp01 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have : IsProbabilityMeasure (shiftMeasure V (1 / 2)) := isProbabilityMeasure_shiftMeasure hN hp01
  have hle : shiftMILeakage P (1 / 2) n ≤ 0 := by
    have h := shiftMILeakage_le_avg hN P hp01 n
    have hsum0 : (∑ s : Fin (Fintype.card V), miLeakage P (1 / 2) (P.completePartEquiv s)) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ miLeakage_completeGraph_half hN P s
    rw [hsum0, mul_zero] at h
    exact h
  have hge : 0 ≤ shiftMILeakage P (1 / 2) n := by
    rw [shiftMILeakage_eq_mutualInfo_query hN P hp01 n]
    exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos one_lt_two).le
  exact le_antisymm hle hge

end CyclicShiftMILeakage

end Papers.arxiv_2607_21014
