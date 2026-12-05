module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjiang Bu, Haotian Zeng, Qingying
   Zhang, "The eigenvector centrality of hypergraphs", arXiv:2604.19466 (v1),
   https://arxiv.org/abs/2604.19466. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19466.Baselines
import Mathlib.Topology.Order.IntermediateValue

/-!
# Figure 1 and Table 1: Non-Uniform Sunflower Hypergraph Centrality Comparison

Formalizes the non-uniform sunflower hypergraph of Section 4.4 (Figure 1, `graph2.png`,
and Table 1, lines 465–503) of Changjiang Bu, Haotian Zeng, and Qingying Zhang, *The
eigenvector centrality of hypergraphs* (`arXiv:2604.19466v1`), indexing vertices `1..7` as
`0..6 : Fin 7`:

1. **Construction and structure** (`sunflowerHypergraph : Hypergraph (Fin 7)`): spanning vertex set,
   petals `{0, 1}`, `{0, 2, 3}`, `{0, 4, 5, 6}`, `cardinalitySet = {2, 3, 4}`, `maxRank = 4`,
   `lcmOrder = 6` (instantiating Example 3.2), and connectivity.
2. **Closed-form scores and strict rankings for all five centralities** (Table 1 and lines
   491–503): `degreeCentrality`, `hyperDegreeCentrality`, `vectorCentrality`,
   `cliqueExpansionCentrality`, and `hec`.
3. **Equitability of `hec` versus `vectorCentrality` and top-`k` Jaccard divergence** (lines
   500–502 and 617–629): every petal vertex attains `≤ 6 / 13` (`< 1 / 2`) of the hub score under
   `vectorCentrality` versus `> 4 / 5` under `hec`, and top-`4` sets diverge with Jaccard similarity
   `1 / 7`.

## Source correspondence
* `1126.tex`, Section 4.4, Figure 1 (`graph2.png`),
  Table 1, and lines 465–503.
-/

public section

namespace Papers.arxiv_2604_19466

open Finset Hypergraph Hypermatrix Matrix Relation

/-! ### 1. Construction and Structural Properties of `sunflowerHypergraph` (Figure 1) -/

section SunflowerConstruction

/-- The `2`-vertex petal `{0, 1}` (vertices `{1, 2}` in Figure 1). -/
def sunflowerEdge2 : Finset (Fin 7) := {0, 1}
lemma sunflowerEdge2_def : sunflowerEdge2 = ({0, 1} : Finset (Fin 7)) := by rfl
@[simp] theorem card_sunflowerEdge2 : #sunflowerEdge2 = 2 := by decide

/-- The `3`-vertex petal `{0, 2, 3}` (vertices `{1, 3, 4}` in Figure 1). -/
def sunflowerEdge3 : Finset (Fin 7) := {0, 2, 3}
lemma sunflowerEdge3_def : sunflowerEdge3 = ({0, 2, 3} : Finset (Fin 7)) := by rfl
@[simp] theorem card_sunflowerEdge3 : #sunflowerEdge3 = 3 := by decide

/-- The `4`-vertex petal `{0, 4, 5, 6}` (vertices `{1, 5, 6, 7}` in Figure 1). -/
def sunflowerEdge4 : Finset (Fin 7) := {0, 4, 5, 6}
lemma sunflowerEdge4_def : sunflowerEdge4 = ({0, 4, 5, 6} : Finset (Fin 7)) := by rfl
@[simp] theorem card_sunflowerEdge4 : #sunflowerEdge4 = 4 := by decide

/-- **Figure 1 non-uniform sunflower hypergraph** (`graph2.png`) on `Fin 7` with central hub `0`
and petals `{0, 1}`, `{0, 2, 3}`, and `{0, 4, 5, 6}`. -/
def sunflowerHypergraph : Hypergraph (Fin 7) where
  vertexSet := Set.univ
  edgeSet := {(sunflowerEdge2 : Set (Fin 7)), (sunflowerEdge3 : Set (Fin 7)),
    (sunflowerEdge4 : Set (Fin 7))}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

@[simp] theorem sunflowerHypergraph_vertexSet : V(sunflowerHypergraph) = Set.univ := by rfl
theorem sunflowerHypergraph_edgeSet : E(sunflowerHypergraph) =
    {(sunflowerEdge2 : Set (Fin 7)), (sunflowerEdge3 : Set (Fin 7)),
      (sunflowerEdge4 : Set (Fin 7))} := by rfl
theorem sunflowerHypergraph_edgeSet_nonempty : E(sunflowerHypergraph).Nonempty :=
  ⟨(sunflowerEdge2 : Set (Fin 7)), by simp [sunflowerHypergraph_edgeSet]⟩
theorem sunflowerHypergraph_edgeFinset :
    sunflowerHypergraph.edgeFinset = {sunflowerEdge2, sunflowerEdge3, sunflowerEdge4} := by
  ext e; simp [Hypergraph.mem_edgeFinset, sunflowerHypergraph_edgeSet]
@[simp] theorem card_sunflowerHypergraph_edgeFinset : #sunflowerHypergraph.edgeFinset = 3 := by
  rw [sunflowerHypergraph_edgeFinset]
  have h23 : sunflowerEdge2 ≠ sunflowerEdge3 := by decide
  have h24 : sunflowerEdge2 ≠ sunflowerEdge4 := by decide
  have h34 : sunflowerEdge3 ≠ sunflowerEdge4 := by decide
  simp [h23, h24, h34]
theorem sunflowerHypergraph_two_le_ncard : ∀ f ∈ E(sunflowerHypergraph), 2 ≤ f.ncard := by
  rw [sunflowerHypergraph_edgeSet]; rintro f (rfl | rfl | rfl) <;> simp [Set.ncard_coe_finset]
theorem sunflowerHypergraph_cardinalitySet : cardinalitySet sunflowerHypergraph = {2, 3, 4} := by
  rw [cardinalitySet_def, sunflowerHypergraph_edgeFinset]
  simp only [Finset.image_insert, Finset.image_singleton, card_sunflowerEdge2,
    card_sunflowerEdge3, card_sunflowerEdge4]

/-- Instantiation of Example 3.2 on the Figure 1 sunflower hypergraph: `maxRank = 4` and
`lcmOrder = 6`. -/
theorem sunflowerHypergraph_maxRank_and_lcmOrder :
    sunflowerHypergraph.maxRank = 4 ∧ lcmOrder sunflowerHypergraph = 6 :=
  lcmOrder_eq_six_of_cardinalitySet_two_three_four sunflowerHypergraph_cardinalitySet
@[simp] theorem maxRank_sunflowerHypergraph : sunflowerHypergraph.maxRank = 4 :=
  sunflowerHypergraph_maxRank_and_lcmOrder.1
@[simp] theorem lcmOrder_sunflowerHypergraph : lcmOrder sunflowerHypergraph = 6 :=
  sunflowerHypergraph_maxRank_and_lcmOrder.2

theorem sunflowerHypergraph_isConnected : sunflowerHypergraph.IsConnected := by
  have h0 : ∀ v : Fin 7, v = 0 ∨ sunflowerHypergraph.Adj 0 v := fun v ↦ by
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr ⟨sunflowerEdge2, by simp [sunflowerHypergraph_edgeSet], by decide, by decide⟩
    · exact Or.inr ⟨sunflowerEdge3, by simp [sunflowerHypergraph_edgeSet], by decide, by decide⟩
    · exact Or.inr ⟨sunflowerEdge3, by simp [sunflowerHypergraph_edgeSet], by decide, by decide⟩
    · exact Or.inr ⟨sunflowerEdge4, by simp [sunflowerHypergraph_edgeSet], by decide, by decide⟩
    · exact Or.inr ⟨sunflowerEdge4, by simp [sunflowerHypergraph_edgeSet], by decide, by decide⟩
    · exact Or.inr ⟨sunflowerEdge4, by simp [sunflowerHypergraph_edgeSet], by decide, by decide⟩
  have hrt0 : ∀ v : Fin 7, ReflTransGen sunflowerHypergraph.Adj 0 v ∧
      ReflTransGen sunflowerHypergraph.Adj v 0 := fun v ↦ by
    rcases h0 v with rfl | ⟨e, he, h0e, hve⟩
    · exact ⟨.refl, .refl⟩
    · exact ⟨.single ⟨e, he, h0e, hve⟩, .single ⟨e, he, hve, h0e⟩⟩
  rw [Hypergraph.isConnected_def]
  refine ⟨sunflowerHypergraph_vertexSet ▸ Set.univ_nonempty, fun u hu v hv ↦ ?_⟩
  exact (Hypergraph.vertReachable_def _ _ _).mpr ⟨hu, hv, (hrt0 u).2.trans (hrt0 v).1⟩

private lemma incEdgeFinset_sunflowerHypergraph (i : Fin 7) :
    sunflowerHypergraph.incEdgeFinset i =
      if i = 0 then {sunflowerEdge2, sunflowerEdge3, sunflowerEdge4}
      else if i = 1 then {sunflowerEdge2}
      else if i = 2 ∨ i = 3 then {sunflowerEdge3}
      else {sunflowerEdge4} := by
  have hflt : sunflowerHypergraph.incEdgeFinset i =
      ({sunflowerEdge2, sunflowerEdge3, sunflowerEdge4} : Finset (Finset (Fin 7))).filter
        fun e ↦ i ∈ e := by
    ext e; rw [Hypergraph.mem_incEdgeFinset, ← Hypergraph.mem_edgeFinset,
      sunflowerHypergraph_edgeFinset, Finset.mem_filter]
  rw [hflt, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  fin_cases i <;> simp [sunflowerEdge2_def, sunflowerEdge3_def, sunflowerEdge4_def]

end SunflowerConstruction

/-! ### 2. Exact Closed-Form Scores & Rankings for DC, HDC, and VC (Table 1) -/

section DegreeAndVectorCentralities

/-- **Table 1 (DC column)**: exact degree centrality vector `![6, 1, 2, 2, 3, 3, 3]`. -/
theorem degreeCentrality_sunflowerHypergraph :
    degreeCentrality sunflowerHypergraph = ![(6 : ℝ), 1, 2, 2, 3, 3, 3] := by
  funext i; rw [degreeCentrality_eq_card_biUnion_incEdgeFinset, incEdgeFinset_sunflowerHypergraph]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
    or_false, or_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    exact_mod_cast (by decide)

/-- **Table 1 (DC values and strict ranking, lines 483–486 & 491–493)**: larger petals strictly
exceed smaller petals under DC, with hub `0` strictly highest. -/
theorem degreeCentrality_sunflowerHypergraph_ranking :
    let dc := degreeCentrality sunflowerHypergraph
    dc 0 = 6 ∧ dc 1 = 1 ∧ dc 2 = 2 ∧ dc 3 = 2 ∧ dc 4 = 3 ∧ dc 5 = 3 ∧ dc 6 = 3 ∧
      dc 1 < dc 2 ∧ dc 2 = dc 3 ∧ dc 3 < dc 4 ∧ dc 4 = dc 5 ∧ dc 5 = dc 6 ∧ dc 6 < dc 0 := by
  dsimp only; rw [degreeCentrality_sunflowerHypergraph]; simp; norm_num

/-- **Table 1 (HDC column)**: exact hyper-degree centrality vector `![3, 1, 1, 1, 1, 1, 1]`. -/
theorem hyperDegreeCentrality_sunflowerHypergraph :
    hyperDegreeCentrality sunflowerHypergraph = ![(3 : ℝ), 1, 1, 1, 1, 1, 1] := by
  funext i; rw [hyperDegreeCentrality_eq_card_incEdgeFinset, incEdgeFinset_sunflowerHypergraph]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
    or_false, or_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    exact_mod_cast (by decide)

/-- **Table 1 (HDC values and petal tie, line 492)**: hub `0` has score `3`, and all six petal
vertices `1..6` receive identical score `1 < 3`. -/
theorem hyperDegreeCentrality_sunflowerHypergraph_ranking :
    let hdc := hyperDegreeCentrality sunflowerHypergraph
    hdc 0 = 3 ∧ ∀ i : Fin 7, i ≠ 0 → hdc i = 1 ∧ hdc i < hdc 0 := by
  dsimp only; rw [hyperDegreeCentrality_sunflowerHypergraph]
  refine ⟨by simp, fun i hi ↦ ?_⟩
  fin_cases i <;> simp_all [Fin.reduceFinMk]

/-- Every pair of hyperedges in `sunflowerHypergraph` intersects at hub vertex `0`. -/
theorem sunflowerHypergraph_pairwise_inter_nonempty :
    ∀ e₁ ∈ sunflowerHypergraph.edgeFinset, ∀ e₂ ∈ sunflowerHypergraph.edgeFinset,
      (e₁ ∩ e₂).Nonempty := by
  have hmem0 : ∀ e ∈ sunflowerHypergraph.edgeFinset, (0 : Fin 7) ∈ e := by
    rw [sunflowerHypergraph_edgeFinset]
    intro e he
    rcases Finset.mem_insert.mp he with rfl | h
    · decide
    · rcases Finset.mem_insert.mp h with rfl | h'
      · decide
      · rw [Finset.mem_singleton.mp h']; decide
  exact fun e₁ he₁ e₂ he₂ ↦ ⟨0, Finset.mem_inter.mpr ⟨hmem0 e₁ he₁, hmem0 e₂ he₂⟩⟩

/-- Each of the three petals of `sunflowerHypergraph` has equal hyperedge centrality
`3 ^ (-1 / 2) = 1 / √3`. -/
theorem hyperedgeCentrality_sunflowerHypergraph {e : Finset (Fin 7)}
    (he : e ∈ sunflowerHypergraph.edgeFinset) :
    hyperedgeCentrality sunflowerHypergraph e = (3 : ℝ) ^ (-(1 : ℝ) / 2) ∧
      hyperedgeCentrality sunflowerHypergraph e = 1 / Real.sqrt 3 := by
  refine ⟨?_, ?_⟩
  · simpa using hyperedgeCentrality_eq_of_pairwise_inter_nonempty
      sunflowerHypergraph_pairwise_inter_nonempty he
  · simpa using hyperedgeCentrality_eq_one_div_sqrt_of_pairwise_inter_nonempty
      sunflowerHypergraph_pairwise_inter_nonempty he

/-- **Table 1 (VC column)**: exact closed-form vector centrality scores in terms of
`w₀ = 3 ^ (-1 / 2) = 1 / √3`, with exact `13 : 6 : 4 : 3` ratios across vertex orbits. -/
theorem vectorCentrality_sunflowerHypergraph :
    let w₀ : ℝ := (3 : ℝ) ^ (-(1 : ℝ) / 2)
    vectorCentrality sunflowerHypergraph =
      ![(13 / 12) * w₀, (1 / 2) * w₀, (1 / 3) * w₀, (1 / 3) * w₀,
        (1 / 4) * w₀, (1 / 4) * w₀, (1 / 4) * w₀] := by
  intro w₀; funext i
  rw [vectorCentrality_eq_of_pairwise_inter_nonempty sunflowerHypergraph_pairwise_inter_nonempty,
    card_sunflowerHypergraph_edgeFinset, Nat.cast_ofNat, incEdgeFinset_sunflowerHypergraph]
  have h23 : sunflowerEdge2 ≠ sunflowerEdge3 := by decide
  have h24 : sunflowerEdge2 ≠ sunflowerEdge4 := by decide
  have h34 : sunflowerEdge3 ≠ sunflowerEdge4 := by decide
  fin_cases i <;> simp [w₀, h23, h24, h34] <;> ring

/-- **Table 1 (VC strict smaller-petal ranking and `13 : 6 : 4 : 3` ratios, lines 483–486 &
493)**: VC strictly favors smaller petals over larger petals. -/
theorem vectorCentrality_sunflowerHypergraph_ranking :
    let vc := vectorCentrality sunflowerHypergraph
    vc 1 / vc 0 = 6 / 13 ∧ vc 2 / vc 0 = 4 / 13 ∧ vc 4 / vc 0 = 3 / 13 ∧
      0 < vc 6 ∧ vc 6 = vc 5 ∧ vc 5 = vc 4 ∧ vc 4 < vc 3 ∧ vc 3 = vc 2 ∧
      vc 2 < vc 1 ∧ vc 1 < vc 0 := by
  dsimp only
  have hw₀ : 0 < ((3 : ℝ) ^ (-(1 : ℝ) / 2)) := Real.rpow_pos_of_pos (by norm_num) _
  have hw₀_ne : ((3 : ℝ) ^ (-(1 : ℝ) / 2)) ≠ 0 := hw₀.ne'
  rw [vectorCentrality_sunflowerHypergraph]
  refine ⟨by simp; field_simp [hw₀_ne]; norm_num, by simp; field_simp [hw₀_ne]; norm_num,
    by simp; field_simp [hw₀_ne]; norm_num, by simp; linarith, rfl, rfl, by simp; linarith, rfl,
    by simp; linarith, by simp; linarith⟩

end DegreeAndVectorCentralities

/-! ### 3. Exact Spectral Characterization & Reverse Petal Ordering for CC (Table 1) -/

section CliqueExpansionSunflower

private lemma neighborFinset_primalGraph_sunflowerHypergraph
    [DecidableRel sunflowerHypergraph.primalGraph.Adj] (i : Fin 7) :
    sunflowerHypergraph.primalGraph.neighborFinset i =
      if i = 0 then {1, 2, 3, 4, 5, 6}
      else if i = 1 then {0}
      else if i = 2 then {0, 3}
      else if i = 3 then {0, 2}
      else if i = 4 then {0, 5, 6}
      else if i = 5 then {0, 4, 6}
      else {0, 4, 5} := by
  ext j
  rw [SimpleGraph.mem_neighborFinset, Hypergraph.primalGraph_adj,
    show sunflowerHypergraph.Adj i j ↔
        (i ∈ sunflowerEdge2 ∧ j ∈ sunflowerEdge2) ∨
        (i ∈ sunflowerEdge3 ∧ j ∈ sunflowerEdge3) ∨
        (i ∈ sunflowerEdge4 ∧ j ∈ sunflowerEdge4) by
      change (∃ e ∈ E(sunflowerHypergraph), i ∈ e ∧ j ∈ e) ↔ _
      simp [sunflowerHypergraph_edgeSet],
    sunflowerEdge2_def, sunflowerEdge3_def, sunflowerEdge4_def]
  revert i j; decide

private noncomputable def ccCandidateVec (μ : ℝ) : Fin 7 → ℝ :=
  ![1, 1 / μ, 1 / (μ - 1), 1 / (μ - 1), 1 / (μ - 2), 1 / (μ - 2), 1 / (μ - 2)]

private lemma exists_root_ccCharPoly :
    ∃ μ ∈ Set.Ioo (67 / 20 : ℝ) (84 / 25),
      μ ^ 4 - 3 * μ ^ 3 - 4 * μ ^ 2 + 10 * μ - 2 = 0 ∧
      1 / μ + 2 / (μ - 1) + 3 / (μ - 2) = μ := by
  let p : ℝ → ℝ := fun x ↦ x ^ 4 - 3 * x ^ 3 - 4 * x ^ 2 + 10 * x - 2
  have hp_cont : ContinuousOn p (Set.Icc (67 / 20 : ℝ) (84 / 25)) :=
    (by fun_prop : Continuous p).continuousOn
  have hp_lo : p (67 / 20) < 0 := by norm_num [p]
  have hp_hi : 0 < p (84 / 25) := by norm_num [p]
  obtain ⟨μ, hμ_mem, hμ_zero⟩ := intermediate_value_Icc (by norm_num : (67 / 20 : ℝ) ≤ 84 / 25)
    hp_cont ⟨hp_lo.le, hp_hi.le⟩
  have hlt_lo : (67 / 20 : ℝ) < μ := lt_of_le_of_ne hμ_mem.1 fun h ↦ hp_lo.ne (h ▸ hμ_zero)
  have hlt_hi : μ < (84 / 25 : ℝ) := lt_of_le_of_ne hμ_mem.2 fun h ↦ hp_hi.ne' (h ▸ hμ_zero)
  have h0 : μ ≠ 0 := by linarith
  have h1 : μ - 1 ≠ 0 := by linarith
  have h2 : μ - 2 ≠ 0 := by linarith
  refine ⟨μ, ⟨hlt_lo, hlt_hi⟩, hμ_zero, ?_⟩
  have hrat : (1 / μ + 2 / (μ - 1) + 3 / (μ - 2) - μ) * (μ * (μ - 1) * (μ - 2)) = -p μ := by
    field_simp [h0, h1, h2]; simp only [p]; ring
  have hprod_ne : μ * (μ - 1) * (μ - 2) ≠ 0 := mul_ne_zero (mul_ne_zero h0 h1) h2
  linarith [mul_eq_zero.mp (hrat.trans (by simp [hμ_zero])) |>.resolve_right hprod_ne]

/-- **Spectral characterization of `cliqueExpansionCentrality sunflowerHypergraph` (Table 1, CC)**:
`μ = cliqueExpansionSpectralRadius sunflowerHypergraph` satisfies `3.35 < μ < 3.36` and
`μ = 1 / μ + 2 / (μ - 1) + 3 / (μ - 2)` (`μ ^ 4 - 3 μ ^ 3 - 4 μ ^ 2 + 10 μ - 2 = 0`), with exact
eigenvector ratios `1 : 1 / μ : 1 / (μ - 1) : 1 / (μ - 2)`. -/
theorem cliqueExpansionCentrality_sunflowerHypergraph_ratios :
    let μ := cliqueExpansionSpectralRadius sunflowerHypergraph
    let cc := cliqueExpansionCentrality sunflowerHypergraph
    (67 / 20 : ℝ) < μ ∧ μ < 84 / 25 ∧
      μ ^ 4 - 3 * μ ^ 3 - 4 * μ ^ 2 + 10 * μ - 2 = 0 ∧
      1 / μ + 2 / (μ - 1) + 3 / (μ - 2) = μ ∧
      cc 1 = cc 0 / μ ∧ cc 2 = cc 0 / (μ - 1) ∧ cc 3 = cc 2 ∧
      cc 4 = cc 0 / (μ - 2) ∧ cc 5 = cc 4 ∧ cc 6 = cc 4 := by
  classical
  dsimp only
  rw [cliqueExpansionSpectralRadius_def]
  obtain ⟨μ₀, ⟨hlo, hhi⟩, hpoly, hfrac⟩ := exists_root_ccCharPoly
  have hpos_v : ccCandidateVec μ₀ ∈ posOrthant (Fin 7) := mem_posOrthant.mpr fun i ↦ by
    fin_cases i <;> simp only [ccCandidateVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact zero_lt_one
    all_goals exact div_pos zero_lt_one (by linarith)
  have h0 : μ₀ ≠ 0 := by linarith
  have h1 : μ₀ - 1 ≠ 0 := by linarith
  have h2 : μ₀ - 2 ≠ 0 := by linarith
  have heig : sunflowerHypergraph.primalGraph.adjMatrix ℝ *ᵥ ccCandidateVec μ₀ =
      μ₀ • ccCandidateVec μ₀ := by
    funext i
    rw [SimpleGraph.adjMatrix_mulVec_apply, neighborFinset_primalGraph_sunflowerHypergraph,
      Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, ccCandidateVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    · simp; field_simp [h0, h1, h2] at hfrac ⊢; linarith
    · simp [h0]
    · simp; field_simp [h1]; ring
    · simp; field_simp [h1]; ring
    · simp; field_simp [h2]; ring
    · simp; field_simp [h2]; ring
    · simp; field_simp [h2]; ring
  obtain ⟨hμ_eq, c, hc_pos, hv_eq⟩ := exists_pos_smul_cliqueExpansionCentrality_of_mulVec
    sunflowerHypergraph sunflowerHypergraph_vertexSet sunflowerHypergraph_isConnected hpos_v heig
  subst hμ_eq
  set μ := sunflowerHypergraph.primalGraph.adjSpectralRadius
  set cc := cliqueExpansionCentrality sunflowerHypergraph
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc0 : 1 = c * cc 0 := by simpa [ccCandidateVec] using congrFun hv_eq (0 : Fin 7)
  have hcc_i : ∀ i : Fin 7, cc i = cc 0 * ccCandidateVec μ i := fun i ↦ by
    have hi : ccCandidateVec μ i = c * cc i := by simpa using congrFun hv_eq i
    apply mul_left_cancel₀ hc_ne
    calc c * cc i = ccCandidateVec μ i * 1 := by rw [← hi, mul_one]
      _ = ccCandidateVec μ i * (c * cc 0) := by rw [hc0]
      _ = c * (cc 0 * ccCandidateVec μ i) := by ring
  refine ⟨hlo, hhi, hpoly, hfrac, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ccCandidateVec, div_eq_mul_inv] using hcc_i (1 : Fin 7)
  · simpa [ccCandidateVec, div_eq_mul_inv] using hcc_i (2 : Fin 7)
  · rw [hcc_i 3, hcc_i 2]; rfl
  · simpa [ccCandidateVec, div_eq_mul_inv] using hcc_i (4 : Fin 7)
  · rw [hcc_i 5, hcc_i 4]; rfl
  · rw [hcc_i 6, hcc_i 4]; rfl

/-- **Table 1 (CC reverse petal ranking, lines 483–486 & 493)**: CC assigns strictly higher scores
to vertices in larger petals (`0 < cc 1 < cc 2 = cc 3 < cc 4 = cc 5 = cc 6 < cc 0`), opposite to
HEC and VC. -/
theorem cliqueExpansionCentrality_sunflowerHypergraph_ranking :
    let cc := cliqueExpansionCentrality sunflowerHypergraph
    0 < cc 1 ∧ cc 1 < cc 2 ∧ cc 2 = cc 3 ∧ cc 3 < cc 4 ∧ cc 4 = cc 5 ∧ cc 5 = cc 6 ∧
      cc 6 < cc 0 := by
  dsimp only
  obtain ⟨hlo, hhi, -, -, h1, h2, h3, h4, h5, h6⟩ :=
    cliqueExpansionCentrality_sunflowerHypergraph_ratios
  set μ := cliqueExpansionSpectralRadius sunflowerHypergraph
  set cc := cliqueExpansionCentrality sunflowerHypergraph
  have hcc0 : 0 < cc 0 :=
    (mem_posOrthant.mp (cliqueExpansionCentrality_mem_posOrthant sunflowerHypergraph)) 0
  have hlt12 : cc 0 / μ < cc 0 / (μ - 1) := div_lt_div_of_pos_left hcc0 (by linarith) (by linarith)
  have hlt24 : cc 0 / (μ - 1) < cc 0 / (μ - 2) :=
    div_lt_div_of_pos_left hcc0 (by linarith) (by linarith)
  have hlt40 : cc 0 / (μ - 2) < cc 0 := div_lt_self hcc0 (by linarith)
  exact ⟨h1 ▸ div_pos hcc0 (by linarith), by rwa [h1, h2], h3.symm, by rwa [h3, h2, h4],
    h5.symm, h5.trans h6.symm, by rwa [h6, h4]⟩

end CliqueExpansionSunflower

/-! ### 4. Exact Spectral Characterization & Smaller-Petal Ranking for HEC (Table 1) -/

section HECSunflower

private noncomputable def hecCandidateVec (lam : ℝ) : Fin 7 → ℝ :=
  ![1, lam ^ (-(1 : ℝ) / 6), lam ^ (-(1 : ℝ) / 3), lam ^ (-(1 : ℝ) / 3),
    lam ^ (-(1 : ℝ) / 2), lam ^ (-(1 : ℝ) / 2), lam ^ (-(1 : ℝ) / 2)]

private lemma exists_root_hecCharPoly :
    ∃ lam ∈ Set.Ioo (73 / 50 : ℝ) (147 / 100), lam ^ 4 = lam ^ 2 + lam + 1 := by
  let q : ℝ → ℝ := fun x ↦ x ^ 4 - x ^ 2 - x - 1
  have hq_cont : ContinuousOn q (Set.Icc (73 / 50 : ℝ) (147 / 100)) :=
    (by fun_prop : Continuous q).continuousOn
  have hq_lo : q (73 / 50) < 0 := by norm_num [q]
  have hq_hi : 0 < q (147 / 100) := by norm_num [q]
  obtain ⟨lam, hmem, hzero⟩ := intermediate_value_Icc (by norm_num : (73 / 50 : ℝ) ≤ 147 / 100)
    hq_cont ⟨hq_lo.le, hq_hi.le⟩
  exact ⟨lam, ⟨lt_of_le_of_ne hmem.1 fun h ↦ hq_lo.ne (h ▸ hzero),
    lt_of_le_of_ne hmem.2 fun h ↦ hq_hi.ne' (h ▸ hzero)⟩, by simp only [q] at hzero; linarith⟩

private lemma incEdgesOfCard_sunflowerHypergraph (k : ℕ) (i : Fin 7) :
    incEdgesOfCard sunflowerHypergraph k i =
      if k = 2 then (if i = 0 ∨ i = 1 then {sunflowerEdge2} else ∅)
      else if k = 3 then (if i = 0 ∨ i = 2 ∨ i = 3 then {sunflowerEdge3} else ∅)
      else if k = 4 then (if i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 6 then {sunflowerEdge4} else ∅)
      else ∅ := by
  rw [incEdgesOfCard_def, incEdgeFinset_sunflowerHypergraph]
  rcases eq_or_ne k 2 with rfl | hk2
  · fin_cases i <;> simp [Fin.reduceFinMk, Finset.filter_insert, Finset.filter_singleton]
  · rcases eq_or_ne k 3 with rfl | hk3
    · fin_cases i <;> simp [Fin.reduceFinMk, Finset.filter_insert, Finset.filter_singleton]
    · rcases eq_or_ne k 4 with rfl | hk4
      · fin_cases i <;> simp [Fin.reduceFinMk, Finset.filter_insert, Finset.filter_singleton]
      · fin_cases i <;> simp [Fin.reduceFinMk, Finset.filter_insert, Finset.filter_singleton,
          hk2, hk3, hk4, hk2.symm, hk3.symm, hk4.symm]

private lemma rpow_pow_identities {lam : ℝ} (hlam : 0 < lam) :
    (lam ^ (-(1 : ℝ) / 6)) ^ 6 = 1 / lam ∧
      (lam ^ (-(1 : ℝ) / 3)) ^ 6 = 1 / lam ^ 2 ∧
      (lam ^ (-(1 : ℝ) / 3)) ^ 3 = 1 / lam ∧
      (lam ^ (-(1 : ℝ) / 2)) ^ 6 = 1 / lam ^ 3 ∧
      (lam ^ (-(1 : ℝ) / 2)) ^ 4 = 1 / lam ^ 2 := by
  have hp : ∀ (a : ℝ) (n : ℕ) (b : ℝ), a * (n : ℝ) = b → (lam ^ a) ^ n = lam ^ b := fun a n b h ↦ by
    rw [← Real.rpow_natCast (lam ^ a) n, ← Real.rpow_mul hlam.le, h]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hp _ 6 (-1) (by norm_num), Real.rpow_neg_one, one_div]
  · rw [hp _ 6 (-2) (by norm_num), show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hlam.le, Real.rpow_natCast, one_div]
  · rw [hp _ 3 (-1) (by norm_num), Real.rpow_neg_one, one_div]
  · rw [hp _ 6 (-3) (by norm_num), show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hlam.le, Real.rpow_natCast, one_div]
  · rw [hp _ 4 (-2) (by norm_num), show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hlam.le, Real.rpow_natCast, one_div]

private lemma satisfiesLiftedCentralityEq_hecCandidateVec {lam : ℝ} (hlam : 0 < lam)
    (hpoly : lam ^ 4 = lam ^ 2 + lam + 1) :
    SatisfiesLiftedCentralityEq sunflowerHypergraph lam (hecCandidateVec lam) := by
  obtain ⟨hp16_6, hp13_6, hp13_3, hp12_6, hp12_4⟩ := rpow_pow_identities hlam
  have hne : lam ≠ 0 := hlam.ne'
  have hsq3 : (lam ^ (-(1 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3)) ^ 3 = 1 / lam ^ 2 := by
    rw [← hp13_6]; ring
  have hcb4 : (lam ^ (-(1 : ℝ) / 2) * (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2))) ^ 2 =
      1 / lam ^ 3 := by rw [← hp12_6]; ring
  have hsq4 : (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) ^ 2 = 1 / lam ^ 2 := by
    rw [← hp12_4]; ring
  rw [satisfiesLiftedCentralityEq_iff_two_three_four sunflowerHypergraph_cardinalitySet]
  intro i
  rw [incEdgesOfCard_sunflowerHypergraph 2 i, incEdgesOfCard_sunflowerHypergraph 3 i,
    incEdgesOfCard_sunflowerHypergraph 4 i]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  have he2_0 : sunflowerEdge2.erase 0 = {1} := by decide
  have he2_1 : sunflowerEdge2.erase 1 = {0} := by decide
  have he3_0 : sunflowerEdge3.erase 0 = {2, 3} := by decide
  have he3_2 : sunflowerEdge3.erase 2 = {0, 3} := by decide
  have he3_3 : sunflowerEdge3.erase 3 = {0, 2} := by decide
  have he4_0 : sunflowerEdge4.erase 0 = {4, 5, 6} := by decide
  have he4_4 : sunflowerEdge4.erase 4 = {0, 5, 6} := by decide
  have he4_5 : sunflowerEdge4.erase 5 = {0, 4, 6} := by decide
  have he4_6 : sunflowerEdge4.erase 6 = {0, 4, 5} := by decide
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, true_or, ↓reduceIte, Finset.sum_singleton,
      edgeComplementProd_def, he2_0, he3_0, he4_0, hecCandidateVec, Matrix.cons_val_zero, one_pow]
    simp only [Finset.prod_insert (by decide : (2 : Fin 7) ∉ ({3} : Finset (Fin 7))),
      Finset.prod_insert (by decide : (4 : Fin 7) ∉ ({5, 6} : Finset (Fin 7))),
      Finset.prod_insert (by decide : (5 : Fin 7) ∉ ({6} : Finset (Fin 7))),
      Finset.prod_singleton, Matrix.cons_val_one, Matrix.cons_val, hp16_6, hsq3, hcb4]
    field_simp [hne]; linarith
  · simp [edgeComplementProd_def, he2_1, hecCandidateVec, hp16_6, one_div]
  · simp [Fin.reduceFinMk, edgeComplementProd_def, he3_2, hecCandidateVec, hp13_6, hp13_3]
    field_simp [hne]
  · simp [Fin.reduceFinMk, edgeComplementProd_def, he3_3, hecCandidateVec, hp13_6, hp13_3]
    field_simp [hne]
  · simp [Fin.reduceFinMk, edgeComplementProd_def, he4_4, hecCandidateVec, hp12_6, hsq4]
    field_simp [hne]
  · simp [Fin.reduceFinMk, edgeComplementProd_def, he4_5, hecCandidateVec, hp12_6, hsq4]
    field_simp [hne]
  · simp [Fin.reduceFinMk, edgeComplementProd_def, he4_6, hecCandidateVec, hp12_6, hsq4]
    field_simp [hne]

/-- **Spectral characterization and exact geometric-progression ratios of `hec sunflowerHypergraph`
(Table 1, HEC)**: `λ₀ = (adjacencyTensor sunflowerHypergraph).spectralRadius` satisfies
`λ₀ ^ 4 = λ₀ ^ 2 + λ₀ + 1` with `1.46 < λ₀ < 1.47`, and `hec sunflowerHypergraph` has exact
ratios `1 : λ₀ ^ (-1 / 6) : λ₀ ^ (-1 / 3) : λ₀ ^ (-1 / 2)`. -/
theorem hec_sunflowerHypergraph_spectralRadius_and_ratios :
    let lam₀ := (adjacencyTensor sunflowerHypergraph).spectralRadius
    let y := hec sunflowerHypergraph
    (73 / 50 : ℝ) < lam₀ ∧ lam₀ < 147 / 100 ∧ lam₀ ^ 4 = lam₀ ^ 2 + lam₀ + 1 ∧
      y 1 / y 0 = lam₀ ^ (-(1 : ℝ) / 6) ∧ y 2 = y 3 ∧ y 2 / y 0 = lam₀ ^ (-(1 : ℝ) / 3) ∧
      y 4 = y 5 ∧ y 5 = y 6 ∧ y 4 / y 0 = lam₀ ^ (-(1 : ℝ) / 2) := by
  dsimp only
  obtain ⟨lam, ⟨hlo, hhi⟩, hpoly⟩ := exists_root_hecCharPoly
  have hlam_pos : 0 < lam := by linarith
  have hy_pos : hecCandidateVec lam ∈ posOrthant (Fin 7) := mem_posOrthant.mpr fun i ↦ by
    fin_cases i <;> simp [hecCandidateVec, Fin.reduceFinMk, Real.rpow_pos_of_pos hlam_pos]
  have hy_ne : hecCandidateVec lam ≠ 0 := fun h0 ↦ by
    have h00 : (1 : ℝ) = 0 := by simpa [hecCandidateVec] using congrFun h0 (0 : Fin 7)
    norm_num at h00
  have hy_lifted := satisfiesLiftedCentralityEq_hecCandidateVec hlam_pos hpoly
  have hy_eig : (adjacencyTensor sunflowerHypergraph).IsEigenvector lam (hecCandidateVec lam) :=
    (satisfiesLiftedCentralityEq_iff_isEigenvector sunflowerHypergraph_two_le_ncard hlam_pos.ne'
      hy_ne).mp hy_lifted
  have hlam_eq : lam = (adjacencyTensor sunflowerHypergraph).spectralRadius :=
    eq_spectralRadius_of_isNonneg_of_isEigenvector_of_mem_posOrthant (Nat.succ_pos _)
      (isNonneg_adjacencyTensor sunflowerHypergraph) hy_pos hy_eig
  subst hlam_eq
  set lam₀ := (adjacencyTensor sunflowerHypergraph).spectralRadius
  have hIrr : (adjacencyTensor sunflowerHypergraph).IsWeaklyIrreducible :=
    (isWeaklyIrreducible_adjacencyTensor_iff sunflowerHypergraph_vertexSet
      sunflowerHypergraph_two_le_ncard).mpr sunflowerHypergraph_isConnected
  obtain ⟨c, hc_pos, hc_eq⟩ := exists_pos_smul_perronEigenvector_of_isEigenvector_of_mem_posOrthant
    (two_le_lcmOrder_succ sunflowerHypergraph_two_le_ncard)
    (isNonneg_adjacencyTensor sunflowerHypergraph) hIrr hy_pos hy_eig
  rw [← hec_eq_perronEigenvector sunflowerHypergraph_two_le_ncard] at hc_eq
  set y := hec sunflowerHypergraph
  have hy0_pos : 0 < y 0 := (mem_posOrthant.mp (hec_mem_posOrthant sunflowerHypergraph)) 0
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc0 : 1 = c * y 0 := by simpa [hecCandidateVec] using congrFun hc_eq (0 : Fin 7)
  have hy_i : ∀ i : Fin 7, y i = y 0 * hecCandidateVec lam₀ i := fun i ↦ by
    have hi : hecCandidateVec lam₀ i = c * y i := by simpa using congrFun hc_eq i
    apply mul_left_cancel₀ hc_ne
    calc c * y i = hecCandidateVec lam₀ i * 1 := by rw [← hi, mul_one]
      _ = hecCandidateVec lam₀ i * (c * y 0) := by rw [hc0]
      _ = c * (y 0 * hecCandidateVec lam₀ i) := by ring
  refine ⟨hlo, hhi, hpoly, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hy_i (1 : Fin 7), mul_div_cancel_left₀ _ hy0_pos.ne']; rfl
  · rw [hy_i (2 : Fin 7), hy_i (3 : Fin 7)]; rfl
  · rw [hy_i (2 : Fin 7), mul_div_cancel_left₀ _ hy0_pos.ne']; rfl
  · rw [hy_i (4 : Fin 7), hy_i (5 : Fin 7)]; rfl
  · rw [hy_i (5 : Fin 7), hy_i (6 : Fin 7)]; rfl
  · rw [hy_i (4 : Fin 7), mul_div_cancel_left₀ _ hy0_pos.ne']; rfl

/-- **Table 1 (HEC strict smaller-petal preference, lines 483–486 & 491–496)**:
`0 < hec H 6 = hec H 5 = hec H 4 < hec H 3 = hec H 2 < hec H 1 < hec H 0`. -/
theorem hec_sunflowerHypergraph_ranking :
    let y := hec sunflowerHypergraph
    0 < y 6 ∧ y 6 = y 5 ∧ y 5 = y 4 ∧ y 4 < y 3 ∧ y 3 = y 2 ∧ y 2 < y 1 ∧ y 1 < y 0 := by
  dsimp only
  obtain ⟨hlo, -, -, hr1, h23, hr2, h45, h56, hr4⟩ :=
    hec_sunflowerHypergraph_spectralRadius_and_ratios
  set lam₀ := (adjacencyTensor sunflowerHypergraph).spectralRadius
  set y := hec sunflowerHypergraph
  have h1_lt : 1 < lam₀ := by linarith
  have hy_pos := mem_posOrthant.mp (hec_mem_posOrthant sunflowerHypergraph)
  have hy0 : 0 < y 0 := hy_pos 0
  have hy1 : y 1 = y 0 * lam₀ ^ (-(1 : ℝ) / 6) := by rw [← hr1, (mul_div_cancel₀ _ hy0.ne')]
  have hy2 : y 2 = y 0 * lam₀ ^ (-(1 : ℝ) / 3) := by rw [← hr2, (mul_div_cancel₀ _ hy0.ne')]
  have hy4 : y 4 = y 0 * lam₀ ^ (-(1 : ℝ) / 2) := by rw [← hr4, (mul_div_cancel₀ _ hy0.ne')]
  have hlt_42 : y 4 < y 2 := by
    rw [hy4, hy2]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt h1_lt (by norm_num)) hy0
  have hlt_21 : y 2 < y 1 := by
    rw [hy2, hy1]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt h1_lt (by norm_num)) hy0
  have hlt_10 : y 1 < y 0 := by
    rw [hy1]; simpa using mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt h1_lt
      (by norm_num : -(1 : ℝ) / 6 < 0)) hy0
  exact ⟨hy_pos 6, h56.symm, h45.symm, h23 ▸ hlt_42, h23.symm, hlt_21, hlt_10⟩

end HECSunflower

/-! ### 5. Equitability of HEC vs VC & Top-`k` Jaccard Divergence (Lines 500–502, 617–629) -/

section EquitabilityAndJaccardDivergence

/-- **Equitability of HEC versus VC** (Section 4.4, lines 500–502): for every petal vertex
`i ≠ 0` of `sunflowerHypergraph`, `vectorCentrality` assigns `i` at most `6 / 13` (`< 1 / 2`) of
the hub score, whereas `hec` assigns `i` strictly more than `4 / 5` of the hub score. -/
theorem sunflowerHypergraph_hec_more_equitable_than_vc {i : Fin 7} (hi : i ≠ 0) :
    vectorCentrality sunflowerHypergraph i / vectorCentrality sunflowerHypergraph 0 ≤ 6 / 13 ∧
      4 / 5 < hec sunflowerHypergraph i / hec sunflowerHypergraph 0 := by
  obtain ⟨hr_vc1, hr_vc2, hr_vc4, -, hvc65, hvc54, -, hvc32, -, -⟩ :=
    vectorCentrality_sunflowerHypergraph_ranking
  obtain ⟨hlo, hhi, -, -, -, -, -, -, hr4⟩ := hec_sunflowerHypergraph_spectralRadius_and_ratios
  obtain ⟨-, hy65, hy54, hy43, hy32, hy21, -⟩ := hec_sunflowerHypergraph_ranking
  set lam₀ := (adjacencyTensor sunflowerHypergraph).spectralRadius
  have hvc_le : vectorCentrality sunflowerHypergraph i /
      vectorCentrality sunflowerHypergraph 0 ≤ 6 / 13 := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hvc32, hvc65,
      hvc54] at hi ⊢ <;> first | contradiction | linarith
  have hlam_pos : 0 < lam₀ := by linarith
  have hrpow_pos : 0 < lam₀ ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hlam_pos _
  have h45_lt_rpow : (4 / 5 : ℝ) < lam₀ ^ (-(1 : ℝ) / 2) := by
    refine (sq_lt_sq₀ (by norm_num) hrpow_pos.le).mp ?_
    have hsq : (lam₀ ^ (-(1 : ℝ) / 2)) ^ 2 = 1 / lam₀ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam_pos.le,
        show -(1 : ℝ) / 2 * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, one_div]
    rw [hsq]; linarith [one_div_lt_one_div_of_lt hlam_pos hhi,
      show (4 / 5 : ℝ) ^ 2 < 1 / (147 / 100 : ℝ) by norm_num]
  have hy0_pos : 0 < hec sunflowerHypergraph 0 :=
    (mem_posOrthant.mp (hec_mem_posOrthant sunflowerHypergraph)) 0
  have hy4_le : hec sunflowerHypergraph 4 ≤ hec sunflowerHypergraph i := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢ <;>
      first | contradiction | linarith
  exact ⟨hvc_le, lt_of_lt_of_le (hr4.symm ▸ h45_lt_rpow)
    (div_le_div_of_nonneg_right hy4_le hy0_pos.le)⟩

private lemma isTopK_of_petal_decreasing {f : Fin 7 → ℝ}
    (h65 : f 6 = f 5) (h54 : f 5 = f 4) (h43 : f 4 < f 3)
    (h32 : f 3 = f 2) (h21 : f 2 < f 1) (h10 : f 1 < f 0) :
    (∀ S : Finset (Fin 7), IsTopKVertexSet f 2 S ↔ S = {0, 1}) ∧
      (∀ S : Finset (Fin 7), IsTopKVertexSet f 4 S ↔ S = {0, 1, 2, 3}) := by
  refine ⟨fun S ↦ isTopKVertexSet_iff_eq_of_strict (by decide) fun u hu v hv ↦ ?_,
    fun S ↦ isTopKVertexSet_iff_eq_of_strict (by decide) fun u hu v hv ↦ ?_⟩
  · fin_cases u <;> fin_cases v <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hu hv ⊢ <;>
      first | contradiction | linarith
  · fin_cases u <;> fin_cases v <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hu hv ⊢ <;>
      first | contradiction | linarith

private lemma isTop4_of_petal_increasing {f : Fin 7 → ℝ}
    (h12 : f 1 < f 2) (h23 : f 2 = f 3) (h34 : f 3 < f 4)
    (h45 : f 4 = f 5) (h56 : f 5 = f 6) (h60 : f 6 < f 0) :
    ∀ S : Finset (Fin 7), IsTopKVertexSet f 4 S ↔ S = {0, 4, 5, 6} := by
  refine fun S ↦ isTopKVertexSet_iff_eq_of_strict (by decide) fun u hu v hv ↦ ?_
  fin_cases u <;> fin_cases v <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hu hv ⊢ <;>
    first | contradiction | linarith

/-- **Top-`2` consensus and top-`4` Jaccard divergence** across centralities on Figure 1:
for `k = 2`, `{0, 1}` is the unique top-`2` set of both `hec` and `vectorCentrality`; for `k = 4`,
the unique top-`4` set of `hec` and `vectorCentrality` is `{0, 1, 2, 3}`, whereas the unique
top-`4` set of `cliqueExpansionCentrality` and `degreeCentrality` is `{0, 4, 5, 6}`, yielding a
top-`4` Jaccard overlap of `1 / 7`. -/
theorem sunflowerHypergraph_topK_and_jaccard_divergence :
    (∀ S : Finset (Fin 7), IsTopKVertexSet (hec sunflowerHypergraph) 2 S ↔ S = {0, 1}) ∧
    (∀ S : Finset (Fin 7),
      IsTopKVertexSet (vectorCentrality sunflowerHypergraph) 2 S ↔ S = {0, 1}) ∧
    (∀ S : Finset (Fin 7), IsTopKVertexSet (hec sunflowerHypergraph) 4 S ↔ S = {0, 1, 2, 3}) ∧
    (∀ S : Finset (Fin 7),
      IsTopKVertexSet (vectorCentrality sunflowerHypergraph) 4 S ↔ S = {0, 1, 2, 3}) ∧
    (∀ S : Finset (Fin 7),
      IsTopKVertexSet (cliqueExpansionCentrality sunflowerHypergraph) 4 S ↔ S = {0, 4, 5, 6}) ∧
    (∀ S : Finset (Fin 7),
      IsTopKVertexSet (degreeCentrality sunflowerHypergraph) 4 S ↔ S = {0, 4, 5, 6}) ∧
    Finset.jaccardSimilarity ({0, 1, 2, 3} : Finset (Fin 7)) {0, 4, 5, 6} = 1 / 7 := by
  obtain ⟨-, hy65, hy54, hy43, hy32, hy21, hy10⟩ := hec_sunflowerHypergraph_ranking
  obtain ⟨-, -, -, -, hvc65, hvc54, hvc43, hvc32, hvc21, hvc10⟩ :=
    vectorCentrality_sunflowerHypergraph_ranking
  obtain ⟨-, hcc12, hcc23, hcc34, hcc45, hcc56, hcc60⟩ :=
    cliqueExpansionCentrality_sunflowerHypergraph_ranking
  obtain ⟨-, -, -, -, -, -, -, hdc12, hdc23, hdc34, hdc45, hdc56, hdc60⟩ :=
    degreeCentrality_sunflowerHypergraph_ranking
  obtain ⟨hy2, hy4⟩ := isTopK_of_petal_decreasing hy65 hy54 hy43 hy32 hy21 hy10
  obtain ⟨hvc2, hvc4⟩ := isTopK_of_petal_decreasing hvc65 hvc54 hvc43 hvc32 hvc21 hvc10
  refine ⟨hy2, hvc2, hy4, hvc4, isTop4_of_petal_increasing hcc12 hcc23 hcc34 hcc45 hcc56 hcc60,
    isTop4_of_petal_increasing hdc12 hdc23 hdc34 hdc45 hdc56 hdc60, ?_⟩
  rw [Finset.jaccardSimilarity_eq_div_union ⟨0, by decide⟩,
    show #( ({0, 1, 2, 3} : Finset (Fin 7)) ∩ {0, 4, 5, 6} ) = 1 by decide,
    show #( ({0, 1, 2, 3} : Finset (Fin 7)) ∪ {0, 4, 5, 6} ) = 7 by decide]
  norm_num

end EquitabilityAndJaccardDivergence

end Papers.arxiv_2604_19466
