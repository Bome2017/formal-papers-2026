module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, Clélia de Mulatier, "A formal framework for higher-order spin
   models via hypergraphs, polymatroids, and the Tutte polynomial", arXiv:2608.14628,
   https://arxiv.org/abs/2608.14628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14628.AndIsing
public import Papers.arxiv_2608_14628.DeltaPotts
public import Papers.arxiv_2608_14628.ParityIsing

/-!
# Source Discrepancy Counterexample and Joint Non-Vacuity Witnesses

This module records:

1. A compiling counterexample (`loopless_uniqueness_unamended_counterexample`) to the unamended
   non-constancy hypothesis of Proposition 2.28 (`prop:loopless_uniqueness`,
   `mainaxv.tex:602-608`, `arXiv:2608.14628v1`), complementing the
   counterexamples `parityIsing_delcon_unamended_counterexample` (in `ParityIsing.lean`) and
   `deltaPotts_contraction_unamended_counterexample` (in `DeltaPotts.lean`).
2. Non-degenerate joint-hypothesis witness theorems (`witness_contractionClosed_polymatroid`,
   `witness_graphWithBlisters_contraction`) instantiating the main framework hypotheses on explicit
   finite hypergraphs with `≥ 3` vertices and `≥ 2` hyperedges.
-/

namespace Papers.arxiv_2608_14628

public section

/-- Counterexample to the literal unamended statement of Proposition 2.28
(`prop:loopless_uniqueness`, `mainaxv.tex:602-608`, `arXiv:2608.14628v1`): for the 2-state Delta
Potts interaction family, `k = 1`, and the multiset `A = {0, 0}` of cardinality `2`, the
unrestricted map `Φ^2 : (Fin 2 → ZMod 2) → ℂ` is not constant, yet the restricted map
`s ↦ Φ^2(s|_A)` is constantly `1` and agrees with both distinct subsets `A₁ = ∅` and `A₂ = {0}`
of `A`. The repaired version `InteractionFamily.loopblind_subset_unique` in
`LoopblindFamilies.lean` assumes non-constancy of the restricted map `s ↦ Φ^{|A|}(s|_A)`. -/
theorem loopless_uniqueness_unamended_counterexample :
    ∃ (A : Multiset (Fin 1)),
      A.card = 2 ∧
      (¬ ∃ c : ℂ, ∀ s : Fin 2 → ZMod 2, (deltaPottsFamily 2).phi 2 s = c) ∧
      ∃ (A₁ A₂ : Finset (Fin 1)),
        A₁ ≠ A₂ ∧
        (∀ i ∈ A₁, i ∈ A) ∧
        (∀ i ∈ A₂, i ∈ A) ∧
        (∀ s : Fin 1 → ZMod 2,
          (deltaPottsFamily 2).evalMultiset (A.map s) =
            (deltaPottsFamily 2).evalMultiset (A₁.val.map s)) ∧
        (∀ s : Fin 1 → ZMod 2,
          (deltaPottsFamily 2).evalMultiset (A.map s) =
            (deltaPottsFamily 2).evalMultiset (A₂.val.map s)) := by
  refine ⟨Multiset.replicate 2 (0 : Fin 1), Multiset.card_replicate 2 (0 : Fin 1), ?_,
    ∅, {0}, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h0 := hc (fun _ ↦ (0 : ZMod 2))
    have h1 := hc (fun i ↦ if i = 0 then (0 : ZMod 2) else 1)
    rw [deltaPottsFamily_phi] at h0 h1
    have h0' : (1 : ℂ) = c := by simpa using h0
    have hneq : ¬ ∀ i j : Fin 2,
        (if i = 0 then (0 : ZMod 2) else 1) = (if j = 0 then (0 : ZMod 2) else 1) := by
      intro hall
      have := hall 0 1
      simp at this
    have h1' : (0 : ℂ) = c := by simpa [hneq] using h1
    exact one_ne_zero (h0'.trans h1'.symm)
  · decide
  · intro i hi
    exact (Finset.notMem_empty i hi).elim
  · intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    exact Multiset.mem_replicate.mpr ⟨by decide, rfl⟩
  · intro s
    rw [deltaPottsFamily_evalMultiset, deltaPottsFamily_evalMultiset]
    simp
  · intro s
    rw [deltaPottsFamily_evalMultiset, deltaPottsFamily_evalMultiset]
    simp

/-- Non-degenerate 3-vertex, 2-hyperedge loopless hypergraph with edges `{0, 1, 2}` and `{0, 1}`. -/
private def witnessHypergraph : MultisetHypergraph (Fin 3) (Fin 2) where
  verts := Finset.univ
  edges := Finset.univ
  inc e := if e = 0 then ({0, 1, 2} : Finset (Fin 3)).val else ({0, 1} : Finset (Fin 3)).val
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_zero_of_notMem _ he := (he (Finset.mem_univ _)).elim

private lemma witnessHypergraph_isLoopless : witnessHypergraph.IsLoopless := by
  rw [MultisetHypergraph.isLoopless_iff]
  intro e _
  fin_cases e <;> simp [witnessHypergraph]

private lemma witnessHypergraph_inc0 :
    witnessHypergraph.inc 0 = ((0 : Fin 3) ::ₘ (1 : Fin 3) ::ₘ {(2 : Fin 3)}) := by
  decide

private lemma witnessHypergraph_inc1 :
    witnessHypergraph.inc 1 = ((0 : Fin 3) ::ₘ {(1 : Fin 3)}) := by
  decide

private lemma witnessHypergraph_boolParityIsing_counting :
    (boolParityIsingFamily.inducedModel witnessHypergraph).countingFunc witnessHypergraph.edges =
      2 := by
  rw [HypergraphicalModel.countingFunc_def]
  have he0 : (0 : Fin 2) ∈ witnessHypergraph.edges := Finset.mem_univ 0
  have he1 : (1 : Fin 2) ∈ witnessHypergraph.edges := Finset.mem_univ 1
  have heq :
      {s : witnessHypergraph.verts → ZMod 2 //
        ∀ e ∈ witnessHypergraph.edges, e ∈ witnessHypergraph.edges →
          (boolParityIsingFamily.inducedModel witnessHypergraph).phi e s = 1} ≃ ZMod 2 :=
    { toFun := fun s ↦ s.1 ⟨0, Finset.mem_univ 0⟩
      invFun := fun a ↦
        ⟨fun v ↦ if v.1 = 2 then 0 else a, by
          intro e he _
          rw [InteractionFamily.inducedModel_phi_of_mem _ _ he,
            boolParityIsingFamily_evalMultiset, MultisetHypergraph.restrictState_def]
          fin_cases e
          · have hsum : (Multiset.pmap (fun (v : Fin 3) (_ : v ∈ witnessHypergraph.verts) ↦
                if v = 2 then (0 : ZMod 2) else a) (witnessHypergraph.inc 0)
                (witnessHypergraph.inc_subset_verts he)).sum = 0 := by
              rw [Multiset.pmap_eq_map, witnessHypergraph_inc0]
              simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
                Multiset.sum_singleton]
              have h02 : (0 : Fin 3) ≠ 2 := by decide
              have h12 : (1 : Fin 3) ≠ 2 := by decide
              simp only [h02, h12, ↓reduceIte, add_zero]
              exact CharTwo.add_self_eq_zero a
            simp [hsum]
          · have hsum : (Multiset.pmap (fun (v : Fin 3) (_ : v ∈ witnessHypergraph.verts) ↦
                if v = 2 then (0 : ZMod 2) else a) (witnessHypergraph.inc 1)
                (witnessHypergraph.inc_subset_verts he)).sum = 0 := by
              rw [Multiset.pmap_eq_map, witnessHypergraph_inc1]
              simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
                Multiset.sum_singleton]
              have h02 : (0 : Fin 3) ≠ 2 := by decide
              have h12 : (1 : Fin 3) ≠ 2 := by decide
              simp only [h02, h12, ↓reduceIte]
              exact CharTwo.add_self_eq_zero a
            simp [hsum]⟩
      left_inv := by
        rintro ⟨s, hs⟩
        have h0 := hs 0 he0 he0
        have h1 := hs 1 he1 he1
        rw [InteractionFamily.inducedModel_phi_of_mem _ _ he0,
          boolParityIsingFamily_evalMultiset, MultisetHypergraph.restrictState_def] at h0
        rw [InteractionFamily.inducedModel_phi_of_mem _ _ he1,
          boolParityIsingFamily_evalMultiset, MultisetHypergraph.restrictState_def] at h1
        have hsum0 : s ⟨0, Finset.mem_univ 0⟩ + s ⟨1, Finset.mem_univ 1⟩ +
            s ⟨2, Finset.mem_univ 2⟩ = 0 := by
          have hc : (Multiset.pmap (fun v hv ↦ s ⟨v, hv⟩) (witnessHypergraph.inc 0)
              (witnessHypergraph.inc_subset_verts he0)).sum = 0 := by
            by_contra hne; simp [hne] at h0
          have hc' : ((witnessHypergraph.inc 0).map
              (fun v : Fin 3 ↦ s ⟨v, Finset.mem_univ v⟩)).sum = 0 := by
            rw [← Multiset.pmap_eq_map _ _ _ (witnessHypergraph.inc_subset_verts he0)]
            exact hc
          rw [witnessHypergraph_inc0] at hc'
          simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
            Multiset.sum_singleton] at hc'
          rwa [← add_assoc] at hc'
        have hsum1 : s ⟨0, Finset.mem_univ 0⟩ + s ⟨1, Finset.mem_univ 1⟩ = 0 := by
          have hc : (Multiset.pmap (fun v hv ↦ s ⟨v, hv⟩) (witnessHypergraph.inc 1)
              (witnessHypergraph.inc_subset_verts he1)).sum = 0 := by
            by_contra hne; simp [hne] at h1
          have hc' : ((witnessHypergraph.inc 1).map
              (fun v : Fin 3 ↦ s ⟨v, Finset.mem_univ v⟩)).sum = 0 := by
            rw [← Multiset.pmap_eq_map _ _ _ (witnessHypergraph.inc_subset_verts he1)]
            exact hc
          rw [witnessHypergraph_inc1] at hc'
          simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
            Multiset.sum_singleton] at hc'
          exact hc'
        have hs2 : s ⟨2, Finset.mem_univ 2⟩ = 0 := by
          rw [hsum1, zero_add] at hsum0; exact hsum0
        have hs1 : s ⟨1, Finset.mem_univ 1⟩ = s ⟨0, Finset.mem_univ 0⟩ := by
          have := congrArg (s ⟨0, Finset.mem_univ 0⟩ + ·) hsum1
          simpa [← add_assoc, CharTwo.add_self_eq_zero] using this
        apply Subtype.ext
        funext ⟨v, hv⟩
        fin_cases v
        · simp
        · simp [hs1]
        · simp [hs2]
      right_inv := fun a ↦ by simp }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, ZMod.card]

private lemma witnessHypergraph_deltaPotts_counting :
    ((deltaPottsFamily 3).inducedModel witnessHypergraph).countingFunc witnessHypergraph.edges =
      3 := by
  rw [HypergraphicalModel.countingFunc_def]
  have he0 : (0 : Fin 2) ∈ witnessHypergraph.edges := Finset.mem_univ 0
  have heq :
      {s : witnessHypergraph.verts → ZMod 3 //
        ∀ e ∈ witnessHypergraph.edges, e ∈ witnessHypergraph.edges →
          ((deltaPottsFamily 3).inducedModel witnessHypergraph).phi e s = 1} ≃ ZMod 3 :=
    { toFun := fun s ↦ s.1 ⟨0, Finset.mem_univ 0⟩
      invFun := fun a ↦
        ⟨fun _ ↦ a, by
          intro e he _
          rw [InteractionFamily.inducedModel_phi_of_mem _ _ he,
            deltaPottsFamily_evalMultiset, MultisetHypergraph.restrictState_def]
          simp⟩
      left_inv := by
        rintro ⟨s, hs⟩
        have h0 := hs 0 he0 he0
        rw [InteractionFamily.inducedModel_phi_of_mem _ _ he0,
          deltaPottsFamily_evalMultiset, MultisetHypergraph.restrictState_def] at h0
        simp only [Multiset.mem_pmap, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at h0
        apply Subtype.ext
        funext ⟨v, hv⟩
        have hv0 : v ∈ witnessHypergraph.inc 0 := by
          simp only [witnessHypergraph, ↓reduceIte, Finset.mem_val]
          fin_cases v <;> decide
        have h00 : (0 : Fin 3) ∈ witnessHypergraph.inc 0 := by
          simp only [witnessHypergraph, ↓reduceIte, Finset.mem_val]
          decide
        exact h0 _ ⟨0, h00, rfl⟩ _ ⟨v, hv0, rfl⟩
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, ZMod.card]

/-- Joint non-vacuity witness for the main deletion–contraction and polymatroid-rank theorems
(`theo:contraction_closure`, `cor:partition_delcon`, `thm:submodularity`,
`thm:structural_integer_rank`, `cor:rank_is_polymatroid`) on a non-degenerate 3-vertex,
2-hyperedge loopless hypergraph across all three principal interaction families (`boolParityIsing`,
3-state `deltaPotts`, and `andIsing`). -/
theorem witness_contractionClosed_polymatroid :
    ∃ (H : MultisetHypergraph (Fin 3) (Fin 2)),
      H.IsLoopless ∧
      H.verts.card = 3 ∧
      H.edges.card = 2 ∧
      (boolParityIsingFamily.IsLoopblind ∧
        boolParityIsingFamily.IsBoolean ∧
        boolParityIsingFamily.IsFuncRepr ∧
        boolParityIsingFamily.IsContractionClosed ∧
        boolParityIsingFamily.IsGroupCoset ∧
        boolParityIsingFamily.IsGloballySatisfiable) ∧
      ((deltaPottsFamily 3).IsLoopblind ∧
        (deltaPottsFamily 3).IsBoolean ∧
        (deltaPottsFamily 3).IsFuncRepr ∧
        (deltaPottsFamily 3).IsContractionClosed ∧
        (deltaPottsFamily 3).IsGroupCoset ∧
        (deltaPottsFamily 3).IsGloballySatisfiable) ∧
      (andIsingFamily.IsLoopblind ∧
        andIsingFamily.IsBoolean ∧
        andIsingFamily.IsFuncRepr ∧
        andIsingFamily.IsContractionClosed ∧
        andIsingFamily.IsGroupCoset ∧
        andIsingFamily.IsGloballySatisfiable) ∧
      (boolParityIsingFamily.inducedModel H).natRank H.edges = 2 ∧
      ((deltaPottsFamily 3).inducedModel H).natRank H.edges = 2 ∧
      (andIsingFamily.inducedModel H).natRank H.edges = 3 := by
  refine ⟨witnessHypergraph, witnessHypergraph_isLoopless, by decide, by decide,
    ⟨boolParityIsing_isLoopblind, boolParityIsingFamily_isBoolean,
      boolParityIsing_isFuncRepr, boolParityIsing_isContractionClosed,
      boolParityIsing_isGroupCoset, boolParityIsing_isGloballySatisfiable⟩,
    ⟨deltaPotts_isLoopblind 3, deltaPottsFamily_isBoolean 3,
      deltaPotts_isFuncRepr 3, deltaPotts_isContractionClosed 3 (by decide),
      deltaPotts_isGroupCoset 3, deltaPotts_isGloballySatisfiable 3⟩,
    ⟨andIsing_isLoopblind, andIsingFamily_isBoolean,
      andIsing_isFuncRepr, andIsing_isContractionClosed,
      andIsing_isGroupCoset, andIsing_isGloballySatisfiable⟩,
    ?_, ?_, ?_⟩
  · have hq : 1 < Nat.card (ZMod 2) := by
      rw [Nat.card_eq_fintype_card, ZMod.card]; norm_num
    exact HypergraphicalModel.natRank_eq_of_countingFunc_eq_pow _ hq (by decide) (by
      rw [witnessHypergraph_boolParityIsing_counting, Nat.card_eq_fintype_card, ZMod.card]
      decide)
  · have hq : 1 < Nat.card (ZMod 3) := by
      rw [Nat.card_eq_fintype_card, ZMod.card]; norm_num
    exact HypergraphicalModel.natRank_eq_of_countingFunc_eq_pow _ hq (by decide) (by
      rw [witnessHypergraph_deltaPotts_counting, Nat.card_eq_fintype_card, ZMod.card]
      decide)
  · have hq : 1 < Nat.card (ZMod 2) := by
      rw [Nat.card_eq_fintype_card, ZMod.card]; norm_num
    have hcount := andIsing_countingFunc_eq_two_pow_sub witnessHypergraph (Finset.Subset.refl _)
    have hev : (witnessHypergraph.edgesVerts witnessHypergraph.edges).card = 3 := by
      have : witnessHypergraph.edgesVerts witnessHypergraph.edges = Finset.univ := by
        ext v
        simp only [Finset.mem_univ, iff_true, MultisetHypergraph.mem_edgesVerts]
        refine ⟨0, Finset.mem_univ 0, ?_⟩
        simp only [witnessHypergraph, ↓reduceIte, Finset.mem_val]
        fin_cases v <;> decide
      rw [this]; decide
    exact HypergraphicalModel.natRank_eq_of_countingFunc_eq_pow _ hq (by decide) (by
      rw [hcount, hev, Nat.card_eq_fintype_card, ZMod.card])

/-- Non-degenerate 3-vertex loopless graph with blisters having edges `{0, 1}`, `{1, 2}`, and
blister `{0}`. -/
private def witnessBlisterGraph : MultisetHypergraph (Fin 3) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc e :=
    if e = 0 then ({0, 1} : Finset (Fin 3)).val
    else if e = 1 then ({1, 2} : Finset (Fin 3)).val
    else ({0} : Finset (Fin 3)).val
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_zero_of_notMem _ he := (he (Finset.mem_univ _)).elim

/-- Joint non-vacuity witness for graphs with blisters (Definition 5.14 and Proposition 5.15,
`prop:blister_unique`): exhibits a 3-vertex loopless graph with blisters containing a size-2 edge
`e = {0, 1}`, an adjacent size-2 edge `{1, 2}`, and a blister `{0}`, and instantiates the pivot
contraction isomorphism `blister_contraction_pivot_iso`. -/
theorem witness_graphWithBlisters_contraction :
    ∃ (H : MultisetHypergraph (Fin 3) (Fin 3))
      (hH : H.IsGraphWithBlisters)
      (he : (0 : Fin 3) ∈ H.edges)
      (d₀ : FuncDecomp boolParityIsingFamily (H.inc 0).card)
      (enum₀ : Fin (H.inc 0).card ≃ H.edgeVerts 0)
      (d₁ : FuncDecomp boolParityIsingFamily (H.inc 0).card)
      (enum₁ : Fin (H.inc 0).card ≃ H.edgeVerts 0),
      H.edgeVerts 0 = {0, 1} ∧
      H.IsBlister 2 ∧
      d₀.depVerts enum₀ = {0} ∧
      d₁.depVerts enum₁ = {1} ∧
      Nonempty (HypergraphIso
        (d₀.contractHypergraph (boolParityIsing_isContractionClosedAt d₀) hH.isLoopless he enum₀)
        (d₁.contractHypergraph
          (boolParityIsing_isContractionClosedAt d₁) hH.isLoopless he enum₁)) := by
  have hL : witnessBlisterGraph.IsLoopless := by
    rw [MultisetHypergraph.isLoopless_iff]
    intro e _
    fin_cases e <;> simp [witnessBlisterGraph]
  have hB : witnessBlisterGraph.IsGraphWithBlisters := by
    rw [MultisetHypergraph.isGraphWithBlisters_iff]
    refine ⟨hL, fun e _ ↦ ?_⟩
    fin_cases e <;> simp [witnessBlisterGraph]
  have he : (0 : Fin 3) ∈ witnessBlisterGraph.edges := Finset.mem_univ 0
  have heuv : witnessBlisterGraph.edgeVerts 0 = {0, 1} := by
    rw [MultisetHypergraph.edgeVerts_def]
    simp [witnessBlisterGraph]
  have h0mem : (0 : Fin 3) ∈ witnessBlisterGraph.edgeVerts 0 := by rw [heuv]; simp
  have h1mem : (1 : Fin 3) ∈ witnessBlisterGraph.edgeVerts 0 := by rw [heuv]; simp
  let enum₀ := boolParityIsingPivotDecomp hL he h0mem
  let enum₁ := boolParityIsingPivotDecomp hL he h1mem
  have hdep₀ : (boolParityIsingDecomp (witnessBlisterGraph.inc 0).card).depVerts enum₀ = {0} :=
    boolParityIsingPivotDecomp_depVerts hL he h0mem
  have hdep₁ : (boolParityIsingDecomp (witnessBlisterGraph.inc 0).card).depVerts enum₁ = {1} :=
    boolParityIsingPivotDecomp_depVerts hL he h1mem
  refine ⟨witnessBlisterGraph, hB, he,
    boolParityIsingDecomp (witnessBlisterGraph.inc 0).card, enum₀,
    boolParityIsingDecomp (witnessBlisterGraph.inc 0).card, enum₁,
    heuv, ?_, hdep₀, hdep₁,
    ⟨blister_contraction_pivot_iso hB he (by decide : (0 : Fin 3) ≠ 1) heuv _ enum₀ hdep₀ _
      enum₁ hdep₁⟩⟩
  rw [MultisetHypergraph.isBlister_iff]
  exact ⟨Finset.mem_univ 2, by simp [witnessBlisterGraph]⟩

end

end Papers.arxiv_2608_14628
