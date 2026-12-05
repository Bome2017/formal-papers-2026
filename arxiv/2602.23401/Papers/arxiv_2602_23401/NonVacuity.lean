module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Grammar-Constrained (CFL) Reachability: Subcubic Preprocessing, Indexing Trade-offs, and
   Structured Decoding Semantics", arXiv:2602.23401, https://arxiv.org/abs/2602.23401. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23401.DynamicDyck
public import Papers.arxiv_2602_23401.LinDistIndex
public import Papers.arxiv_2602_23401.LinearTALNF
public import Papers.arxiv_2602_23401.LinearTALNFCounterexample
public import Papers.arxiv_2602_23401.LinearTALNFGeneral
public import Papers.arxiv_2602_23401.LowerBounds
public import Papers.arxiv_2602_23401.SWDIndex

/-!
# Joint-Hypothesis Non-Vacuity Witnesses for `arXiv:2602.23401`

This module constructs concrete, non-degenerate intended-domain witness instances (`n ≥ 2`,
non-empty languages with both positive and negative queries, nontrivial multi-edge paths, and
explicit updates) exercising the joint hypotheses of every headline theorem in the package:

- `satIndex_and_swd_nonvacuous`: Theorems 2.1, 2.2, and 4.1 (`SatIndex` + `SWDIndex`).
- `linear_talnf_repairs_nonvacuous`: Lemma 3.1 Repair 1 (`linear_to_talnf_general`) and
  Repair 2 (`linear_to_talnf_unit_eps_free`) on `{0^m 1^m | m ≥ 1}`.
- `linIndex_swd_and_linDist_nonvacuous`: Theorems 3.1, 3.2, 4.1, and 5.1 (`LinIndex`, `SWDIndex`,
  and `LinDistIndex` distinguishing shortest length-2 vs length-4 accepted paths on a sparse graph).
- `dynamicBidirectedDyck_nonvacuous`: Theorem 4.2 (`dynamicBidirectedDyck_theorem`) on a 4-vertex,
  2-parenthesis bidirected Dyck graph undergoing live insertions and deletions.
- `lowerBounds_reductions_nonvacuous`: Theorems 6.1 and 6.2 (`BMM → Dyck_1` and
  `OMv → Dynamic Transitive Closure` reductions and circuit-family inhabitation).
-/

namespace Papers.arxiv_2602_23401

public section

/-! ### Non-degenerate witness for `SatIndex` & `SWDIndex` (Theorems 2.1, 2.2, 4.1) -/

/-- Sample 3-nonterminal CNF grammar (`S → A B`, `A → 0`, `B → 1`) over `Fin 2`. -/
abbrev sampleCNF : ContextFreeGrammar (Fin 2) where
  NT := Fin 3
  initial := 0
  rules :=
    { ⟨0, [.nonterminal 1, .nonterminal 2]⟩,
      ⟨1, [.terminal 0]⟩,
      ⟨2, [.terminal 1]⟩ }

/-- Sample 3-vertex labeled directed graph with edges `0 -0-> 1` and `1 -1-> 2`. -/
@[expose] def sampleCNFGraph : LabeledDigraph (Fin 3) (Fin 2) where
  edgeLabel u v :=
    if u = 0 ∧ v = 1 then some 0
    else if u = 1 ∧ v = 2 then some 1
    else none

private theorem sampleCNF_isCNF : IsCNF sampleCNF := by
  rw [isCNF_iff]
  intro r hr
  simp only [sampleCNF, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨1, 2, rfl⟩
  · exact Or.inr (Or.inl ⟨0, rfl⟩)
  · exact Or.inr (Or.inl ⟨1, rfl⟩)

/-- Joint-hypothesis non-vacuity witness for Theorems 2.1, 2.2, and 4.1 (`SatIndex` + `SWDIndex`)
on a 3-vertex, 2-edge graph and 3-nonterminal CNF grammar (`S → A B`, `A → 0`, `B → 1`),
exhibiting both positive reachability `(0, 2)` and negative reachability `(2, 0)`. -/
theorem satIndex_and_swd_nonvacuous :
    IsCNF sampleCNF ∧
    (satIndexBuild sampleCNFGraph sampleCNF).query 0 0 2 = true ∧
    (satIndexBuild sampleCNFGraph sampleCNF).query 0 2 0 = false ∧
    cfrQuery sampleCNFGraph sampleCNF 0 2 ∧
    ¬ cfrQuery sampleCNFGraph sampleCNF 2 0 ∧
    (swdFromSatIndex (satIndexBuild sampleCNFGraph sampleCNF)).Valid sampleCNFGraph sampleCNF ∧
    (swdFromSatIndex (satIndexBuild sampleCNFGraph sampleCNF)).dag.size ≤
      (satIndexBuild sampleCNFGraph sampleCNF).trueCount := by
  have hcnf := sampleCNF_isCNF
  have hpos : cfrQuery sampleCNFGraph sampleCNF 0 2 := by
    rw [cfrQuery_iff_mem_nonterminalRel, mem_nonterminalRel_iff]
    have he1 : sampleCNFGraph.edgeLabel 0 1 = some 0 := rfl
    have he2 : sampleCNFGraph.edgeLabel 1 2 = some 1 := rfl
    refine ⟨LabeledPath.cons he1 (LabeledPath.cons he2 (.nil 2)), ?_⟩
    rw [LabeledPath.trace_cons, LabeledPath.trace_cons, LabeledPath.trace_nil,
      mem_nonterminalLanguage_iff]
    have hp0 : sampleCNF.Produces [.nonterminal 0] ([.nonterminal 1] ++ [.nonterminal 2]) :=
      ContextFreeGrammar.produces_nonterminal_iff.mpr
        ⟨⟨0, [.nonterminal 1, .nonterminal 2]⟩, by simp [sampleCNF], rfl, rfl⟩
    have hp1 : sampleCNF.Produces [.nonterminal 1] [.terminal 0] :=
      ContextFreeGrammar.produces_nonterminal_iff.mpr
        ⟨⟨1, [.terminal 0]⟩, by simp [sampleCNF], rfl, rfl⟩
    have hp2 : sampleCNF.Produces [.nonterminal 2] [.terminal 1] :=
      ContextFreeGrammar.produces_nonterminal_iff.mpr
        ⟨⟨2, [.terminal 1]⟩, by simp [sampleCNF], rfl, rfl⟩
    exact hp0.trans_derives (ContextFreeGrammar.Derives.append
      (ContextFreeGrammar.Produces.single hp1) (ContextFreeGrammar.Produces.single hp2))
  have hneg : ¬ cfrQuery sampleCNFGraph sampleCNF 2 0 := by
    rw [cfrQuery_iff_mem_nonterminalRel, mem_nonterminalRel_iff]
    rintro ⟨π, _⟩
    cases π with
    | @cons _ w _ a he _ =>
      dsimp only [sampleCNFGraph] at he
      split_ifs at he with h1 h2
      · exact absurd h1.1 (by decide)
      · exact absurd h2.1 (by decide)
  have hq_pos : (satIndexBuild sampleCNFGraph sampleCNF).query 0 0 2 = true :=
    (satIndexBuild_query_correct sampleCNFGraph sampleCNF hcnf 0 2).mpr hpos
  have hq_neg : (satIndexBuild sampleCNFGraph sampleCNF).query 0 2 0 = false := by
    cases h : (satIndexBuild sampleCNFGraph sampleCNF).query 0 2 0
    · rfl
    · exact absurd ((satIndexBuild_query_correct sampleCNFGraph sampleCNF hcnf 2 0).mp h) hneg
  obtain ⟨hswd, -, -, hsz, -⟩ :=
    swdIndex_from_satIndex_theorem sampleCNFGraph sampleCNF
      (satIndexBuild_valid sampleCNFGraph sampleCNF)
  exact ⟨hcnf, hq_pos, hq_neg, hpos, hneg, hswd, hsz⟩

/-! ### Non-degenerate witness for Lemma 3.1 Repairs 1 & 2 (`LinearTALNF` / `LinearTALNFGeneral`) -/

/-- Sample non-regular linear CFG `S → 0 S 1 | 0 1` generating `{0^m 1^m | m ≥ 1}`. -/
abbrev sampleLinear : ContextFreeGrammar (Fin 2) where
  NT := Unit
  initial := ()
  rules :=
    { ⟨(), [.terminal 0, .nonterminal (), .terminal 1]⟩,
      ⟨(), [.terminal 0, .terminal 1]⟩ }

private theorem sampleLinear_isLinear : IsLinearCFG sampleLinear := by
  rw [isLinearCFG_iff]
  intro r hr
  rw [isLinearRule_iff]
  simp only [sampleLinear, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact Or.inr ⟨[0], [1], (), rfl⟩
  · exact Or.inl ⟨[0, 1], rfl⟩

/-- Joint-hypothesis non-vacuity witness for both sharp repairs of Lemma 3.1
(`linear_to_talnf_unit_eps_free` and `linear_to_talnf_general`) on the non-regular linear grammar
`S → 0 S 1 | 0 1` generating `{0^m 1^m | m ≥ 1}`. -/
theorem linear_talnf_repairs_nonvacuous :
    IsLinearCFG sampleLinear ∧
    [0, 0, 1, 1] ∈ sampleLinear.language ∧
    (∃ (g₁ : ContextFreeGrammar (Fin 2)) (_ : Fintype g₁.NT),
      IsTALNF g₁ ∧ [0, 0, 1, 1] ∈ g₁.language ∧
      numProductions g₁ ≤ totalRhsLength sampleLinear + 1) ∧
    (∃ (g₂ : ContextFreeGrammar (Fin 2)) (_ : Fintype g₂.NT),
      IsTALNF g₂ ∧ [0, 0, 1, 1] ∈ g₂.language ∧
      numProductions g₂ ≤ 2 * Fintype.card sampleLinear.NT * totalRhsLength sampleLinear + 1) := by
  have hlin := sampleLinear_isLinear
  have hunit : ∀ r ∈ sampleLinear.rules, ∀ B : sampleLinear.NT, r.output ≠ [.nonterminal B] := by
    intro r hr B
    simp only [sampleLinear, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp
  have heps : ∀ r ∈ sampleLinear.rules, r.output = [] → r.input = sampleLinear.initial := by
    intro r hr h0
    simp only [sampleLinear, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp at h0
  have hmem : [0, 0, 1, 1] ∈ sampleLinear.language := by
    rw [ContextFreeGrammar.mem_language_iff]
    have hp1 : sampleLinear.Produces [.nonterminal ()]
        ([.terminal 0] ++ ([.nonterminal ()] ++ [.terminal 1])) :=
      ContextFreeGrammar.produces_nonterminal_iff.mpr
        ⟨⟨(), [.terminal 0, .nonterminal (), .terminal 1]⟩, by simp [sampleLinear], rfl, rfl⟩
    have hp2 : sampleLinear.Produces [.nonterminal ()] [.terminal 0, .terminal 1] :=
      ContextFreeGrammar.produces_nonterminal_iff.mpr
        ⟨⟨(), [.terminal 0, .terminal 1]⟩, by simp [sampleLinear], rfl, rfl⟩
    have hd := hp1.trans_derives (ContextFreeGrammar.Derives.append (.refl _)
      (ContextFreeGrammar.Derives.append (ContextFreeGrammar.Produces.single hp2) (.refl _)))
    simpa using hd
  obtain ⟨g₁, hf₁, htal₁, hlang₁, hnum₁⟩ :=
    linear_to_talnf_unit_eps_free sampleLinear hlin hunit heps
  obtain ⟨g₂, hf₂, htal₂, hlang₂, hnum₂⟩ := linear_to_talnf_general sampleLinear hlin
  exact ⟨hlin, hmem, ⟨g₁, hf₁, htal₁, hlang₁.symm ▸ hmem, hnum₁⟩,
    ⟨g₂, hf₂, htal₂, hlang₂.symm ▸ hmem, hnum₂⟩⟩

/-! ### Witness for `LinIndex`, `SWDIndex`, and `LinDistIndex` (Theorems 3.1, 3.2, 4.1, 5.1) -/

/-- Sample 3-nonterminal TALNF grammar generating `{0^m 1^m | m ≥ 1}`. -/
abbrev sampleTALNF : ContextFreeGrammar (Fin 2) where
  NT := Fin 3
  initial := 0
  rules :=
    { ⟨0, [.terminal 0, .nonterminal 1]⟩,
      ⟨1, [.nonterminal 0, .terminal 1]⟩,
      ⟨0, [.terminal 0, .nonterminal 2]⟩,
      ⟨2, [.terminal 1]⟩ }

/-- Sparse 5-vertex graph with 5 edges (`m = 5 ≤ 1 * 5`) containing both a length-2 accepted
path `0 -0-> 1 -1-> 4` and a length-4 accepted path `0 -0-> 2 -0-> 3 -1-> 1 -1-> 4`. -/
@[expose] def sampleDiamondGraph : LabeledDigraph (Fin 5) (Fin 2) where
  edgeLabel u v :=
    if (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) then some 0
    else if (u = 1 ∧ v = 4) ∨ (u = 3 ∧ v = 1) then some 1
    else none

private theorem sampleTALNF_isTALNF : IsTALNF sampleTALNF := by
  rw [isTALNF_iff]
  intro r hr
  simp only [sampleTALNF, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl ⟨0, 1, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨0, 1, rfl⟩))
  · exact Or.inr (Or.inl ⟨0, 2, rfl⟩)
  · exact Or.inl ⟨1, rfl⟩

/-- Joint-hypothesis non-vacuity witness for Theorems 3.1, 3.2, 4.1, and 5.1 (`LinIndex`,
`SWDIndex`, and `LinDistIndex`) on a sparse 5-vertex graph (`m ≤ 1 * n`) with two distinct accepted
paths of lengths `2` and `4` from `0` to `4`, proving `spCFR = 2` and subcubic sparse bounds. -/
theorem linIndex_swd_and_linDist_nonvacuous :
    IsTALNF sampleTALNF ∧
    sampleDiamondGraph.numEdges ≤ 1 * Fintype.card (Fin 5) ∧
    (linIndexBuild sampleDiamondGraph sampleTALNF).matrix 0 0 4 = true ∧
    (linIndexBuild sampleDiamondGraph sampleTALNF).matrix 0 4 0 = false ∧
    (linDistIndexBuild sampleDiamondGraph sampleTALNF).queryDist 0 0 4 = (2 : ℕ∞) ∧
    spCFR sampleDiamondGraph sampleTALNF 0 4 = (2 : ℕ∞) ∧
    linIndexBuildSteps sampleDiamondGraph sampleTALNF ≤
      2 * (1 + 1) * numProductions sampleTALNF * (Fintype.card (Fin 5)) ^ 2 ∧
    linDistIndexBuildSteps sampleDiamondGraph sampleTALNF ≤
      2 * (1 + 1) * numProductions sampleTALNF * (Fintype.card (Fin 5)) ^ 2 := by
  have htal := sampleTALNF_isTALNF
  have hsparse : sampleDiamondGraph.numEdges ≤ 1 * Fintype.card (Fin 5) := by
    have hsub : sampleDiamondGraph.edges ⊆ {(0, 1), (0, 2), (2, 3), (1, 4), (3, 1)} := by
      intro ⟨u, v⟩ hmem
      rw [LabeledDigraph.mem_edges_iff] at hmem
      dsimp only [sampleDiamondGraph] at hmem
      split_ifs at hmem with h1 h2
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · simp at hmem
    have hc : ({(0, 1), (0, 2), (2, 3), (1, 4), (3, 1)} : Finset (Fin 5 × Fin 5)).card ≤ 5 := by
      decide
    have hle := (Finset.card_le_card hsub).trans hc
    rw [LabeledDigraph.numEdges_eq_card]
    simpa using hle
  have hpath2 : ∃ π : LabeledPath sampleDiamondGraph 0 4,
      π.trace ∈ nonterminalLanguage sampleTALNF 0 ∧ π.length = 2 := by
    have he1 : sampleDiamondGraph.edgeLabel 0 1 = some 0 := rfl
    have he2 : sampleDiamondGraph.edgeLabel 1 4 = some 1 := rfl
    refine ⟨LabeledPath.cons he1 (LabeledPath.cons he2 (.nil 4)), ?_, by simp⟩
    rw [LabeledPath.trace_cons, LabeledPath.trace_cons, LabeledPath.trace_nil,
      mem_nonterminalLanguage_iff]
    have hp1 : sampleTALNF.Produces [.nonterminal 0] ([.terminal 0] ++ [.nonterminal 2]) :=
      ContextFreeGrammar.produces_nonterminal_iff.mpr
        ⟨⟨0, [.terminal 0, .nonterminal 2]⟩, by simp [sampleTALNF], rfl, rfl⟩
    have hp2 : sampleTALNF.Produces [.nonterminal 2] [.terminal 1] :=
      ContextFreeGrammar.produces_nonterminal_iff.mpr
        ⟨⟨2, [.terminal 1]⟩, by simp [sampleTALNF], rfl, rfl⟩
    exact hp1.trans_derives (ContextFreeGrammar.Derives.append (.refl _)
      (ContextFreeGrammar.Produces.single hp2))
  have hsp_le : spCFR sampleDiamondGraph sampleTALNF 0 4 ≤ (2 : ℕ∞) := by
    obtain ⟨π, htr, hlen⟩ := hpath2
    rw [spCFR_eq_nonterminalDist]
    simpa [hlen] using nonterminalDist_le_of_path π htr
  have hsp_ge : (2 : ℕ∞) ≤ spCFR sampleDiamondGraph sampleTALNF 0 4 := by
    have hne : spCFR sampleDiamondGraph sampleTALNF 0 4 ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hsp_le
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [← hd]
    have hd' :
        nonterminalDist sampleDiamondGraph sampleTALNF sampleTALNF.initial 0 4 = (d : ℕ∞) := by
      rw [← spCFR_eq_nonterminalDist]; exact hd.symm
    obtain ⟨π, _, hlen⟩ := exists_path_of_nonterminalDist_eq hd'
    cases π with
    | @cons _ w _ a he rest =>
      cases rest with
      | nil _ =>
        dsimp only [sampleDiamondGraph] at he
        split_ifs at he with h1 h2
        · rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
        · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      | cons _ rest2 =>
        simp only [LabeledPath.length_cons] at hlen
        change ((2 : ℕ) : ℕ∞) ≤ (d : ℕ∞)
        exact WithTop.coe_le_coe.mpr (by omega)
  have hsp_eq : spCFR sampleDiamondGraph sampleTALNF 0 4 = (2 : ℕ∞) := le_antisymm hsp_le hsp_ge
  have hneg : (4, 0) ∉ nonterminalRel sampleDiamondGraph sampleTALNF 0 := by
    rw [mem_nonterminalRel_iff]
    rintro ⟨π, _⟩
    cases π with
    | @cons _ _ _ _ he _ =>
      dsimp only [sampleDiamondGraph] at he
      split_ifs at he with h1 h2
      · rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  have hm_pos : (linIndexBuild sampleDiamondGraph sampleTALNF).matrix 0 0 4 = true := by
    rw [linIndexBuild_correct sampleDiamondGraph sampleTALNF htal, mem_nonterminalRel_iff]
    obtain ⟨π, htr, -⟩ := hpath2
    exact ⟨π, htr⟩
  have hm_neg : (linIndexBuild sampleDiamondGraph sampleTALNF).matrix 0 4 0 = false := by
    cases h : (linIndexBuild sampleDiamondGraph sampleTALNF).matrix 0 4 0
    · rfl
    · exact absurd ((linIndexBuild_correct sampleDiamondGraph sampleTALNF htal 0 4 0).mp h) hneg
  have hdist_eq :
      (linDistIndexBuild sampleDiamondGraph sampleTALNF).queryDist 0 0 4 = (2 : ℕ∞) := by
    rw [linDistIndexBuild_queryDist_correct sampleDiamondGraph sampleTALNF htal 0 4, hsp_eq]
  have hn1 : 1 ≤ Fintype.card (Fin 5) := by decide
  exact ⟨htal, hsparse, hm_pos, hm_neg, hdist_eq, hsp_eq,
    linIndexBuild_sparse_bound sampleDiamondGraph sampleTALNF hsparse hn1,
    linDistIndexBuild_sparse_bound sampleDiamondGraph sampleTALNF hsparse hn1⟩

/-! ### Non-degenerate witness for Theorem 4.2 (`dynamicBidirectedDyck_theorem`) -/

/-- Joint-hypothesis non-vacuity witness for Theorem 4.2 (`dynamicBidirectedDyck_theorem`) on
`n = 4` vertices and `k = 2` parenthesis types: initially `(0, 1, 0)` and `(2, 1, 0)` merge
vertices `0` and `2`, and after deleting `(0, 1, 0)` and inserting `(2, 3, 1)`, vertices `0` and
`2` become disconnected while all preprocessing and worst-case update bounds hold. -/
theorem dynamicBidirectedDyck_nonvacuous :
    let E₀ : List (OpenEdge 4 2) := [(0, 1, 0), (2, 1, 0)]
    let ops : List (DyckUpdate 4 2) := [.insertOpen 2 3 1, .deleteOpen 0 1 0]
    let initRes := DynamicDyckIndex.init E₀
    let runRes := initRes.1.runUpdates ops
    initRes.1.query 0 2 = true ∧
    runRes.1.query 0 2 = false ∧
    (∀ s ∈ runRes.2, s ≤ dynDyckConst 2 * (4 * Nat.inverseAckermann 4)) := by
  let E₀ : List (OpenEdge 4 2) := [(0, 1, 0), (2, 1, 0)]
  let ops : List (DyckUpdate 4 2) := [.insertOpen 2 3 1, .deleteOpen 0 1 0]
  have hnd : E₀.Nodup := by decide
  have hn : 0 < 4 := by decide
  obtain ⟨hopen0, hv0, _⟩ := DynamicDyckIndex.init_spec (n := 4) (k := 2) hn hnd
  obtain ⟨-, -, -, hupd, -, hqF, -⟩ := dynamicBidirectedDyck_theorem hn hnd ops
  refine ⟨?_, ?_, hupd⟩
  · rw [(DynamicDyckIndex.init E₀).1.query_spec hv0 0 2, hopen0]
    have h01 : hasOpenOfEdgeList E₀ 0 1 0 = true :=
      (hasOpenOfEdgeList_eq_true_iff E₀ 0 1 0).mpr (by decide)
    have h21 : hasOpenOfEdgeList E₀ 2 1 0 = true :=
      (hasOpenOfEdgeList_eq_true_iff E₀ 2 1 0).mpr (by decide)
    exact .merge 0 h01 h21 (.refl 1)
  · cases hq : ((DynamicDyckIndex.init E₀).1.runUpdates ops).1.query 0 2
    · rfl
    · exfalso
      have hm := (hqF 0 2).mp hq
      have hno0 : ∀ (w : Fin 4) (i : Fin 2),
          applyDyckUpdates (hasOpenOfEdgeList E₀) ops 0 w i = false := by
        intro w i; revert w i; decide
      have hisol : ∀ a b : Fin 4,
          MergeClosure (fun x y i ↦ applyDyckUpdates (hasOpenOfEdgeList E₀) ops x y i = true) a b →
          (a = 0 ↔ b = 0) := by
        intro a b h
        induction h with
        | refl _ => exact Iff.rfl
        | symm _ ih => exact ih.symm
        | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
        | @merge u₁ u₂ w₁ w₂ i h1 h2 _ _ =>
          constructor
          · rintro rfl; rw [hno0 w₁ i] at h1; cases h1
          · rintro rfl; rw [hno0 w₂ i] at h2; cases h2
      have := (hisol 0 2 hm).mp rfl
      exact absurd this (by decide)

/-! ### Non-degenerate witness for Theorems 6.1 & 6.2 (`LowerBounds.lean`) -/

/-- Joint-hypothesis non-vacuity witness for Theorems 6.1 and 6.2: nontrivial `2 × 2` `BMM` and
`OMv` instances exercising `boolMatMul_iff_dyck1_cfr` and `boolMatVecMul_iff_dirReach`, together
with circuit-family inhabitation (`exists_monotone_circuit_dyck1`, `DynamicTCStructure`,
`OnlineOMvSolver`). -/
theorem lowerBounds_reductions_nonvacuous :
    let A : Fin 2 → Fin 2 → Bool := fun i j ↦ decide (i = 0 ∧ j = 1)
    let B : Fin 2 → Fin 2 → Bool := fun j k ↦ decide (j = 1 ∧ k = 1)
    let v : Fin 2 → Bool := fun j ↦ decide (j = 1)
    cfrQuery (bmmGraph A B) (dyckGrammar 1) (0, 0) (2, 1) ∧
    ¬ cfrQuery (bmmGraph A B) (dyckGrammar 1) (0, 1) (2, 0) ∧
    DirReach (omvGraphAdj A v) (omvSrc 2) (omvOut 0) ∧
    ¬ DirReach (omvGraphAdj A v) (omvSrc 2) (omvOut 1) ∧
    (∃ c : Cslib.Circuits.Circuit monotoneSig (2 * (6 * 6)) (6 * 6),
      c.ComputesOn monotoneInterp (ValidDyck1Encoding 6) (dyck1AllPairsFn 6)) ∧
    Nonempty (DynamicTCStructure 5) ∧
    Nonempty (OnlineOMvSolver 2) := by
  let A : Fin 2 → Fin 2 → Bool := fun i j ↦ decide (i = 0 ∧ j = 1)
  let B : Fin 2 → Fin 2 → Bool := fun j k ↦ decide (j = 1 ∧ k = 1)
  let v : Fin 2 → Bool := fun j ↦ decide (j = 1)
  refine ⟨?_, ?_, ?_, ?_, exists_monotone_circuit_dyck1 6,
    DynamicTCStructure.exists_of_nat 5, OnlineOMvSolver.exists_of_nat 2⟩
  · exact (boolMatMul_iff_dyck1_cfr A B 0 1).mp (by decide)
  · intro h
    have := (boolMatMul_iff_dyck1_cfr A B 1 0).mpr h
    exact absurd this (by decide)
  · exact (boolMatVecMul_iff_dirReach A v 0).mp (by decide)
  · intro h
    have := (boolMatVecMul_iff_dirReach A v 1).mpr h
    exact absurd this (by decide)

end

end Papers.arxiv_2602_23401
