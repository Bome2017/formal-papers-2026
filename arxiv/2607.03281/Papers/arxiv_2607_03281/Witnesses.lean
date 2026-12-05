module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kaibel, Petra Mutzel,
   "Optimality-Preserving Data Reduction for Maximum k-Cut (Full Version)", arXiv:2607.03281,
   https://arxiv.org/abs/2607.03281. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03281.CliqueReduction
public import Papers.arxiv_2607_03281.SeparatorAndContraction
public import Papers.arxiv_2607_03281.StructuredCutSetsCriteria
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Witnesses and Non-Necessity Counterexample

Constructs concrete, non-degenerate finite weighted graphs (`k ≥ 3`, signed and positive weights,
nontrivial separators and matchings) witnessing the joint hypotheses of the main data-reduction
and data-separation theorems of Michael Kaibel and Petra Mutzel,
*Optimality-Preserving Data Reduction for Maximum k-Cut (Full Version)* (`arXiv:2607.03281`),
together with a verified `k = 4` counterexample showing that the matching criterion of
`theorem:two_layer_sufficient_matching` is sufficient but not necessary for `k > 3`.

## Main results

* `witness_low_degree_reduction`: concrete `k = 3` witness for Section 4 low-degree removal.
* `witness_same_neighbourhood_clique`: concrete `k = 3` witness for `theorem:max_cut_cliques`.
* `witness_two_vertex_separator`: concrete `k = 3` signed-weight witness for
  `theorem:two_vertex_cut`.
* `witness_negative_dominating_edge`: concrete `k = 3` witness for `theorem:dominating_mc`.
* `witness_small_overlap_separation`: concrete `k = 3` witness for Section 5.1 cut-vertex
  separation.
* `witness_scs_matching_and_reconstructor`: concrete `k = 3` witness where
  `theorem:two_layer_sufficient` fails (`|V_C| = 4 > 3`, `|C| = 3`), yet
  `theorem:two_layer_sufficient_matching`, `corollary:two_layer_reconstructor`, and the
  verified Word-RAM `O(k^{2.5})` execution theorem all hold.
* `witness_no_big_two_layer_separators`: concrete `k = 3` witness for
  `theorem:no_big_two_layer_separators`.
* `witness_known_solution_degree_criterion`: concrete `k = 3` witness for Section 5.3 overcoming
  the `|∂_G(V₁)| = |∂_G(V₂)| = k` barrier.
* `matching_criterion_not_necessary_k4`: verified `k = 4` witness proving the Section 5.2.2
  remark that `theorem:two_layer_sufficient_matching` is not necessary for `k > 3`.
-/

public section

namespace Papers.arxiv_2607_03281

/-! ### Helper Constructor for Concrete Graphs on `Fin n` -/

private def mkFinGraph {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hirr : ∀ i, adj i i = false)
    (wt : Fin n → Fin n → ℝ) (hwtsym : ∀ i j, wt i j = wt j i) : WeightedGraph (Fin n) :=
  let gr : SimpleGraph (Fin n) :=
    { Adj := fun i j => adj i j = true
      symm := ⟨fun i j h => by rw [hsym]; exact h⟩
      loopless := ⟨fun i h => by rw [hirr] at h; exact Bool.false_ne_true h⟩ }
  { verts := Finset.univ
    graph := gr
    adj_mem_verts := fun {_ _} _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    weight := Sym2.lift ⟨fun i j => if adj i j then wt i j else 0,
      fun i j => by dsimp only; rw [hsym, hwtsym]⟩
    weight_eq_zero_of_not_mem := fun e h => by
      induction e using Sym2.ind with
      | _ i j =>
        have hf : adj i j = false := Bool.eq_false_iff.mpr h
        change (if adj i j then wt i j else 0) = 0
        simp [hf] }

private lemma mkFinGraph_weight {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hirr : ∀ i, adj i i = false)
    (wt : Fin n → Fin n → ℝ) (hwtsym : ∀ i j, wt i j = wt j i)
    {i j : Fin n} (hadj : adj i j = true) :
    (mkFinGraph adj hsym hirr wt hwtsym).weight s(i, j) = wt i j := by
  change (if adj i j then wt i j else 0) = wt i j
  simp [hadj]

/-! ### Witness 1: Low-Degree Vertex Reduction (Section 4, `k = 3`) -/

private def lowDegAdj : Fin 4 → Fin 4 → Bool
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 2, 3 | 3, 2 => true
  | _, _ => false

private def lowDegWt : Fin 4 → Fin 4 → ℝ
  | 0, 1 | 1, 0 => 3
  | 0, 2 | 2, 0 => 5
  | 1, 2 | 2, 1 => 2
  | 1, 3 | 3, 1 => 4
  | 2, 3 | 3, 2 => 1
  | _, _ => 0

private def lowDegGraph : WeightedGraph (Fin 4) :=
  mkFinGraph lowDegAdj (by decide) (by decide) lowDegWt
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Non-degenerate `k = 3` witness for Section 4 low-degree vertex removal: vertex `0` has
degree `2 < 3` with positive incident edge weights `3` and `5`. -/
theorem witness_low_degree_reduction :
    ∃ (G : WeightedGraph (Fin 4)) (v : Fin 4) (hdeg : G.degree v < 3),
      (lowDegreeReduction (k := 3) G v hdeg).IsReduction ∧
      (lowDegreeReduction (k := 3) G v hdeg).IsOptimalityPreserving := by
  have hnbr : lowDegGraph.neighborFinset 0 = {1, 2} := by
    ext x
    rw [WeightedGraph.mem_neighborFinset]
    change lowDegAdj 0 x = true ↔ x ∈ ({1, 2} : Finset (Fin 4))
    fin_cases x <;> decide
  have hdeg : lowDegGraph.degree 0 < 3 := by
    rw [WeightedGraph.degree_eq, hnbr]
    decide
  have hpos : ∀ e ∈ lowDegGraph.incidentEdges 0, 0 ≤ lowDegGraph.weight e := by
    intro e he
    rw [WeightedGraph.mem_incidentEdges] at he
    rcases he with ⟨heE, _⟩
    induction e using Sym2.ind with
    | _ a b =>
      change lowDegAdj a b = true at heE
      fin_cases a <;> fin_cases b <;>
        first
        | exact False.elim (Bool.false_ne_true heE)
        | (rw [lowDegGraph, mkFinGraph_weight _ _ _ _ _ heE]; norm_num [lowDegWt])
  exact ⟨lowDegGraph, 0, hdeg,
    lowDegreeReduction_isReduction lowDegGraph (Finset.mem_univ 0) hdeg,
    lowDegreeReduction_isOptimalityPreserving lowDegGraph (Finset.mem_univ 0) hdeg hpos⟩

/-! ### Witness 2: Same Neighbourhood Clique Reduction (`theorem:max_cut_cliques`, `k = 3`) -/

private def cliqueAdj : Fin 5 → Fin 5 → Bool := fun i j => i != j

private def cliqueWt : Fin 5 → Fin 5 → ℝ
  | 3, 4 | 4, 3 => 5
  | i, j => if i = j then 0 else 2

private def cliqueGraph : WeightedGraph (Fin 5) :=
  mkFinGraph cliqueAdj (by decide) (by decide) cliqueWt
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [cliqueWt])

/-- Non-degenerate `k = 3` witness for `theorem:max_cut_cliques`: clique `V_C = {0, 1, 2}` of
size `3` with uniform incident weight `2`, external neighborhood `N(V_C) = {3, 4}` of size
`2 = ⌈5 / 3⌉`, and non-unit external edge weight `w({3, 4}) = 5`. -/
theorem witness_same_neighbourhood_clique :
    ∃ (G : WeightedGraph (Fin 5)) (VC : Finset (Fin 5)) (c : ℝ) (hk : 0 < 3)
      (hcard : (G.neighborhood VC).card ≤ (VC.card + (G.neighborhood VC).card + 3 - 1) / 3),
      0 < c ∧
      (cliqueReduction (k := 3) G VC c hk hcard).IsReduction ∧
      (cliqueReduction (k := 3) G VC c hk hcard).IsOptimalityPreserving := by
  let VC : Finset (Fin 5) := {0, 1, 2}
  have hN : cliqueGraph.neighborhood VC = {3, 4} := by
    ext x
    rw [WeightedGraph.mem_neighborhood_iff]
    fin_cases x <;> constructor <;> intro h
    · exact False.elim (h.1 (by decide))
    · simp at h
    · exact False.elim (h.1 (by decide))
    · simp at h
    · exact False.elim (h.1 (by decide))
    · simp at h
    · simp
    · exact ⟨by decide, 0, by decide, by change cliqueAdj 0 3 = true; decide⟩
    · simp
    · exact ⟨by decide, 0, by decide, by change cliqueAdj 0 4 = true; decide⟩
  have hcard : (cliqueGraph.neighborhood VC).card ≤
      (VC.card + (cliqueGraph.neighborhood VC).card + 3 - 1) / 3 := by
    rw [hN]; decide
  have hclique : cliqueGraph.graph.IsClique (VC : Set (Fin 5)) := by
    intro a _ b _ hab
    exact bne_iff_ne.mpr hab
  have hweight : ∀ v ∈ VC, ∀ e ∈ cliqueGraph.incidentEdges v, cliqueGraph.weight e = 2 := by
    intro v hv e he
    rw [WeightedGraph.mem_incidentEdges] at he
    rcases he with ⟨heE, hve⟩
    induction e using Sym2.ind with
    | _ a b =>
      change cliqueAdj a b = true at heE
      have hvab : v = a ∨ v = b := by simpa [Sym2.mem_iff] using hve
      rw [cliqueGraph, mkFinGraph_weight _ _ _ _ _ heE]
      have hab : a ≠ b := bne_iff_ne.mp heE
      fin_cases v
      all_goals try (exfalso; revert hv; decide)
      all_goals
        rcases hvab with rfl | rfl
        · fin_cases b <;> first | exact False.elim (hab rfl) | norm_num [cliqueWt]
        · fin_cases a <;> first | exact False.elim (hab rfl) | norm_num [cliqueWt]
  have hsameN : ∀ v ∈ VC, cliqueGraph.neighborFinset v \ VC = cliqueGraph.neighborhood VC := by
    intro v hv
    rw [hN]
    ext x
    rw [Finset.mem_sdiff, WeightedGraph.mem_neighborFinset]
    change (cliqueAdj v x = true ∧ x ∉ VC) ↔ x ∈ ({3, 4} : Finset (Fin 5))
    fin_cases v
    all_goals try (exfalso; revert hv; decide)
    all_goals (fin_cases x <;> decide)
  exact ⟨cliqueGraph, VC, 2, by decide, hcard, by norm_num,
    cliqueReduction_isReduction cliqueGraph (Finset.subset_univ VC) ⟨0, by decide⟩ 2 _ hcard,
    same_neighbourhood_clique_isOptimalityPreserving cliqueGraph (Finset.subset_univ VC)
      hclique (by norm_num) hweight hsameN (by decide) hcard⟩

/-! ### Witness 3: Two-Vertex-Separator Reduction (`theorem:two_vertex_cut`, `k = 3`) -/

private def sepAdj : Fin 5 → Fin 5 → Bool
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1
  | 0, 3 | 3, 0 | 1, 4 | 4, 1 | 3, 4 | 4, 3 => true
  | _, _ => false

private def sepWt : Fin 5 → Fin 5 → ℝ
  | 0, 1 | 1, 0 => 2
  | 0, 2 | 2, 0 => 5
  | 1, 2 | 2, 1 => -3
  | 0, 3 | 3, 0 => 3
  | 1, 4 | 4, 1 => 4
  | 3, 4 | 4, 3 => 2
  | _, _ => 0

private def sepGraph : WeightedGraph (Fin 5) :=
  mkFinGraph sepAdj (by decide) (by decide) sepWt
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Non-degenerate signed-weight `k = 3` witness for `theorem:two_vertex_cut`: `V' = {0, 1, 2}`
has boundary `{0, 1}` and signed internal weights `(2, 5, -3)`, giving `w₁(p') = 2`,
`w₁(p'') = 7`, and updated separator edge weight `w'({0, 1}) = 5`. -/
theorem witness_two_vertex_separator :
    ∃ (G : WeightedGraph (Fin 5)) (V' : Finset (Fin 5)) (u v : Fin 5)
      (huv : u ≠ v) (hu : u ∈ V') (hv : v ∈ V')
      (p' p'' : KPartition (G.inducedSubgraph V').verts 3)
      (hp'' : p'' ⟨u, by rw [WeightedGraph.inducedSubgraph_verts]; exact hu⟩ ≠
        p'' ⟨v, by rw [WeightedGraph.inducedSubgraph_verts]; exact hv⟩),
      (twoVertexSeparatorReduction G V' u v huv hu hv p' p'' hp'').IsReduction ∧
      (twoVertexSeparatorReduction G V' u v huv hu hv p' p'' hp'').IsOptimalityPreserving := by
  let V' : Finset (Fin 5) := {0, 1, 2}
  have hV'sub : V' ⊆ sepGraph.verts := Finset.subset_univ V'
  have hbnd : sepGraph.boundary V' = {0, 1} := by
    ext x
    rw [WeightedGraph.mem_boundary_iff]
    fin_cases x <;> constructor <;> intro h
    · simp
    · exact ⟨by decide, 3, by decide, by change sepAdj 0 3 = true; decide⟩
    · simp
    · exact ⟨by decide, 4, by decide, by change sepAdj 1 4 = true; decide⟩
    · rcases h with ⟨_, w, hw, hadj⟩
      change sepAdj 2 w = true at hadj
      fin_cases w <;>
        first | exact False.elim (hw (by decide)) | exact False.elim (Bool.false_ne_true hadj)
    · simp at h
    · exact False.elim ((by decide : (3 : Fin 5) ∉ V') h.1)
    · simp at h
    · exact False.elim ((by decide : (4 : Fin 5) ∉ V') h.1)
    · simp at h
  let H := sepGraph.inducedSubgraph V'
  have hHv : H.verts = V' := sepGraph.inducedSubgraph_verts V'
  have h0H : (0 : Fin 5) ∈ H.verts := hHv ▸ (by decide : (0 : Fin 5) ∈ V')
  have h1H : (1 : Fin 5) ∈ H.verts := hHv ▸ (by decide : (1 : Fin 5) ∈ V')
  have h2H : (2 : Fin 5) ∈ H.verts := hHv ▸ (by decide : (2 : Fin 5) ∈ V')
  have hE : H.edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [WeightedGraph.s_mem_edgeFinset, WeightedGraph.inducedSubgraph_adj]
      fin_cases a <;> fin_cases b <;>
        simp [V', sepGraph, mkFinGraph, sepAdj]
  have hw01 : H.weight s(0, 1) = 2 := by
    rw [WeightedGraph.inducedSubgraph_weight_of_adj (by decide) (by decide)
      (by change sepAdj 0 1 = true; decide)]
    exact mkFinGraph_weight _ _ _ _ _ (by decide)
  have hw02 : H.weight s(0, 2) = 5 := by
    rw [WeightedGraph.inducedSubgraph_weight_of_adj (by decide) (by decide)
      (by change sepAdj 0 2 = true; decide)]
    exact mkFinGraph_weight _ _ _ _ _ (by decide)
  have hw12 : H.weight s(1, 2) = -3 := by
    rw [WeightedGraph.inducedSubgraph_weight_of_adj (by decide) (by decide)
      (by change sepAdj 1 2 = true; decide)]
    exact mkFinGraph_weight _ _ _ _ _ (by decide)
  have hcut_formula : ∀ q : KPartition H.verts 3,
      H.cutWeight q =
        (if q ⟨0, h0H⟩ ≠ q ⟨1, h1H⟩ then (2 : ℝ) else 0) +
        (if q ⟨0, h0H⟩ ≠ q ⟨2, h2H⟩ then (5 : ℝ) else 0) +
        (if q ⟨1, h1H⟩ ≠ q ⟨2, h2H⟩ then (-3 : ℝ) else 0) := by
    intro q
    classical
    have hfilt : H.cutEdges q = H.edgeFinset.filter (H.IsCutEdge q) := by
      ext e
      rw [Finset.mem_filter, WeightedGraph.mem_cutEdges]
      exact ⟨fun h => ⟨H.cutEdges_subset_edgeFinset q (WeightedGraph.mem_cutEdges.mpr h), h⟩,
        fun h => h.2⟩
    rw [WeightedGraph.cutWeight_eq, hfilt, Finset.sum_filter, hE]
    have h01_ne_02 : (s(0, 1) : Sym2 (Fin 5)) ≠ s(0, 2) := by decide
    have h01_ne_12 : (s(0, 1) : Sym2 (Fin 5)) ≠ s(1, 2) := by decide
    have h02_ne_12 : (s(0, 2) : Sym2 (Fin 5)) ≠ s(1, 2) := by decide
    rw [Finset.sum_insert (by simp [h01_ne_02, h01_ne_12]),
      Finset.sum_insert (by simp [h02_ne_12]), Finset.sum_singleton]
    have h1 : H.IsCutEdge q s(0, 1) ↔ q ⟨0, h0H⟩ ≠ q ⟨1, h1H⟩ := by
      rw [WeightedGraph.isCutEdge_mk_iff (u := ⟨0, h0H⟩) (v := ⟨1, h1H⟩)]
      exact and_iff_right (by
        rw [WeightedGraph.inducedSubgraph_adj]
        exact ⟨by dsimp; decide, by dsimp; decide, by change sepAdj 0 1 = true; decide⟩)
    have h2 : H.IsCutEdge q s(0, 2) ↔ q ⟨0, h0H⟩ ≠ q ⟨2, h2H⟩ := by
      rw [WeightedGraph.isCutEdge_mk_iff (u := ⟨0, h0H⟩) (v := ⟨2, h2H⟩)]
      exact and_iff_right (by
        rw [WeightedGraph.inducedSubgraph_adj]
        exact ⟨by dsimp; decide, by dsimp; decide, by change sepAdj 0 2 = true; decide⟩)
    have h3 : H.IsCutEdge q s(1, 2) ↔ q ⟨1, h1H⟩ ≠ q ⟨2, h2H⟩ := by
      rw [WeightedGraph.isCutEdge_mk_iff (u := ⟨1, h1H⟩) (v := ⟨2, h2H⟩)]
      exact and_iff_right (by
        rw [WeightedGraph.inducedSubgraph_adj]
        exact ⟨by dsimp; decide, by dsimp; decide, by change sepAdj 1 2 = true; decide⟩)
    simp only [h1, h2, h3, hw01, hw02, hw12]
    ring
  let p' : KPartition H.verts 3 := fun x => if x.1 = 2 then 1 else 0
  let p'' : KPartition H.verts 3 := fun x => if x.1 = 0 then 0 else 1
  have hp'_val : H.cutWeight p' = 2 := by
    rw [hcut_formula]; simp [p']; norm_num
  have hp''_val : H.cutWeight p'' = 7 := by
    rw [hcut_formula]; simp [p'']; norm_num
  have hp'_opt : ∀ q : KPartition H.verts 3,
      q ⟨0, h0H⟩ = q ⟨1, h1H⟩ → H.cutWeight q ≤ H.cutWeight p' := by
    intro q hEq
    rw [hcut_formula, hp'_val, hEq]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    split_ifs <;> norm_num
  have hp''_opt : ∀ q : KPartition H.verts 3,
      q ⟨0, h0H⟩ ≠ q ⟨1, h1H⟩ → H.cutWeight q ≤ H.cutWeight p'' := by
    intro q _
    rw [hcut_formula, hp''_val]
    split_ifs <;> norm_num
  have hp''_ne : p'' ⟨0, h0H⟩ ≠ p'' ⟨1, h1H⟩ := by simp [p'']
  refine ⟨sepGraph, V', 0, 1, by decide, by decide, by decide, p', p'', hp''_ne, ?_, ?_⟩
  · exact twoVertexSeparatorReduction_isReduction sepGraph (by decide) hV'sub (by decide)
      (by decide) ⟨2, Finset.mem_sdiff.mpr ⟨by decide, by decide⟩⟩ p' p'' hp''_ne
  · exact two_vertex_separator_isOptimalityPreserving sepGraph hV'sub (by decide) hbnd
      p' p'' (by simp [p']) (fun q hq => hp'_opt q hq) hp''_ne
      (fun q hq => hp''_opt q hq)

/-! ### Witness 4: Negative Dominating Edge Contraction (`theorem:dominating_mc`, `k = 3`) -/

private def domAdj : Fin 4 → Fin 4 → Bool
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 => true
  | _, _ => false

private def domWt : Fin 4 → Fin 4 → ℝ
  | 0, 1 | 1, 0 => 4
  | 0, 2 | 2, 0 => -5
  | 0, 3 | 3, 0 => 2
  | 1, 2 | 2, 1 => -3
  | 2, 3 | 3, 2 => 1
  | _, _ => 0

private def domGraph : WeightedGraph (Fin 4) :=
  mkFinGraph domAdj (by decide) (by decide) domWt
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Non-degenerate `k = 3` witness for `theorem:dominating_mc`: across `S = {0, 1}`, edge `{0, 2}`
has weight `-5 < 0` satisfying `-w({0, 2}) = 5 ≥ |2| + |-3| = ∑_{e' ∈ δ(S) \ {{0, 2}}} |w(e')|`. -/
theorem witness_negative_dominating_edge :
    ∃ (G : WeightedGraph (Fin 4)) (u v : Fin 4) (hu : u ∈ G.verts) (huv : u ≠ v),
      G.weight s(u, v) < 0 ∧
      (contractEdgeReduction (k := 3) G u v hu huv).IsReduction ∧
      (contractEdgeReduction (k := 3) G u v hu huv).IsOptimalityPreserving := by
  let S : Finset (Fin 4) := {0, 1}
  have hcut : (domGraph.cutSet S).erase s(0, 2) = {s(0, 3), s(1, 2)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_erase, WeightedGraph.s_mem_cutSet_iff]
      fin_cases a <;> fin_cases b <;>
        simp [S, domGraph, mkFinGraph, domAdj]
  have hw02 : domGraph.weight s(0, 2) = -5 := mkFinGraph_weight _ _ _ _ _ (by decide)
  have hw03 : domGraph.weight s(0, 3) = 2 := mkFinGraph_weight _ _ _ _ _ (by decide)
  have hw12 : domGraph.weight s(1, 2) = -3 := mkFinGraph_weight _ _ _ _ _ (by decide)
  have hdom : -domGraph.weight s(0, 2) ≥
      ∑ e' ∈ (domGraph.cutSet S).erase s(0, 2), |domGraph.weight e'| := by
    rw [hcut, Finset.sum_pair (by decide : (s(0, 3) : Sym2 (Fin 4)) ≠ s(1, 2)),
      hw02, hw03, hw12]
    norm_num
  refine ⟨domGraph, 0, 2, Finset.mem_univ 0, by decide, by rw [hw02]; norm_num,
    contractEdgeReduction_isReduction domGraph (Finset.mem_univ 0) (Finset.mem_univ 2) (by decide),
    negative_dominating_edge_isOptimalityPreserving domGraph
      (by decide : (0 : Fin 4) ∈ S) (by decide : (2 : Fin 4) ∉ S)
      (by change domAdj 0 2 = true; decide) hdom⟩

/-! ### Witness 5: Separating Biconnected Components (Section 5.1, `k = 3`) -/

private def bowtieAdj : Fin 5 → Fin 5 → Bool
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1
  | 2, 3 | 3, 2 | 2, 4 | 4, 2 | 3, 4 | 4, 3 => true
  | _, _ => false

private def bowtieGraph : WeightedGraph (Fin 5) :=
  mkFinGraph bowtieAdj (by decide) (by decide) (fun _ _ => 1) (fun _ _ => rfl)

/-- Non-degenerate `k = 3` witness for Section 5.1 cut-vertex separation: two triangles `{0, 1, 2}`
and `{2, 3, 4}` overlapping at the single cut vertex `2`. -/
theorem witness_small_overlap_separation :
    ∃ (G₁ G₂ : WeightedGraph (Fin 5)) (hover : (G₁.verts ∩ G₂.verts).card ≤ 1),
      G₁.verts.card = 3 ∧ G₂.verts.card = 3 ∧ (G₁.verts ∩ G₂.verts).card = 1 ∧
      (smallOverlapSeparation (k := 3) G₁ G₂ hover).IsOptimalityPreserving := by
  let G₁ := bowtieGraph.inducedSubgraph ({0, 1, 2} : Finset (Fin 5))
  let G₂ := bowtieGraph.inducedSubgraph ({2, 3, 4} : Finset (Fin 5))
  have hover_eq : (G₁.verts ∩ G₂.verts).card = 1 := by
    rw [WeightedGraph.inducedSubgraph_verts, WeightedGraph.inducedSubgraph_verts]
    decide
  have hover : (G₁.verts ∩ G₂.verts).card ≤ 1 := le_of_eq hover_eq
  exact ⟨G₁, G₂, hover,
    by rw [WeightedGraph.inducedSubgraph_verts]; decide,
    by rw [WeightedGraph.inducedSubgraph_verts]; decide,
    hover_eq,
    smallOverlapSeparation_isOptimalityPreserving G₁ G₂ hover⟩

/-! ### Witness 6: Matching Criterion, `ReconstructSCS`, and Word-RAM Execution (`k = 3`) -/

private def scsAdj : Fin 6 → Fin 6 → Bool
  | 0, 1 | 1, 0 | 1, 2 | 2, 1
  | 3, 4 | 4, 3 | 4, 5 | 5, 4
  | 1, 3 | 3, 1 | 1, 4 | 4, 1 | 2, 4 | 4, 2 => true
  | _, _ => false

private def scsWt : Fin 6 → Fin 6 → ℝ
  | 0, 1 | 1, 0 => 4
  | 1, 2 | 2, 1 => 2
  | 3, 4 | 4, 3 => 5
  | 4, 5 | 5, 4 => 3
  | 1, 3 | 3, 1 => 2
  | 1, 4 | 4, 1 => 3
  | 2, 4 | 4, 2 => 1
  | _, _ => 0

private def scsGraph : WeightedGraph (Fin 6) :=
  mkFinGraph scsAdj (by decide) (by decide) scsWt
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl)

private local instance instDecidableRelScsGraphAdj : DecidableRel scsGraph.graph.Adj :=
  fun i j => inferInstanceAs (Decidable (scsAdj i j = true))

/-- Non-degenerate `k = 3` witness strictly separating `theorem:two_layer_sufficient_matching`
from `theorem:two_layer_sufficient`: `|V_C| = 4 > 3` and `|C| = 3 ≥ 3`, yet the bipartite
complement has matching `M = {(2, 3)}` of size `1 ≥ 2(4 - 3) - 1 = 1`. Also witnesses
`corollary:two_layer_reconstructor` and `reconstructSCS_wordRAM_matching_exec` with concrete
`w = 64`. -/
theorem witness_scs_matching_and_reconstructor :
    ∃ (G : WeightedGraph (Fin 6)) (_ : DecidableRel G.graph.Adj)
      (V₁ V₂ : Finset (Fin 6)) (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
      (hrec : ∀ (p₁ : KPartition V₁ 3) (p₂ : KPartition V₂ 3),
        ∃ π : Equiv.Perm (Fin 3), ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 →
          p₁ v ≠ π (p₂ w)),
      3 < (G.edgeInducedSubgraph (G.cutSet V₁)).verts.card ∧
      3 ≤ (G.cutSet V₁).card ∧
      (scsSeparation (k := 3) G V₁ V₂ hdisj hunion hrec).IsOptimalityPreserving ∧
      (∃ (p₁ : KPartition (G.inducedSubgraph V₁).verts 3)
        (p₂ : KPartition (G.inducedSubgraph V₂).verts 3)
        (p : KPartition G.verts 3),
        reconstructSCS G V₁ V₂ hunion
          (p₁.restrictSub (le_of_eq (G.inducedSubgraph_verts V₁).symm))
          (p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm)) = some p ∧
        G.IsOptimalKCut p ∧
        ∃ steps : ℕ,
          let inst := colorRelationDenseInstance G V₁ V₂
            (p₁.restrictSub (le_of_eq (G.inducedSubgraph_verts V₁).symm))
            (p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm))
          Cslib.WordRAM.ExecutesList 64
            Cslib.Algorithms.WordRAM.HopcroftKarp.denseMatchingProgram
            (.init inst.encode) inst.matchingWords steps ∧
          steps ≤ Cslib.Algorithms.WordRAM.HopcroftKarp.denseTime 3 3 3) := by
  let V₁ : Finset (Fin 6) := {0, 1, 2}
  let V₂ : Finset (Fin 6) := {3, 4, 5}
  have hdisj : Disjoint V₁ V₂ := by decide
  have hunion : V₁ ∪ V₂ = scsGraph.verts := by decide
  have hL : scsGraph.boundary V₁ = {1, 2} := by
    ext x
    rw [WeightedGraph.mem_boundary_iff]
    fin_cases x <;> constructor <;> intro h
    · rcases h with ⟨_, w, hw, hadj⟩
      change scsAdj 0 w = true at hadj
      fin_cases w <;>
        first | exact False.elim (hw (by decide)) | exact False.elim (Bool.false_ne_true hadj)
    · simp at h
    · simp
    · exact ⟨by decide, 3, by decide, by change scsAdj 1 3 = true; decide⟩
    · simp
    · exact ⟨by decide, 4, by decide, by change scsAdj 2 4 = true; decide⟩
    all_goals
      first
      | exact False.elim ((by decide : _ ∉ V₁) h.1)
      | simp at h
  have hR : scsGraph.boundary V₂ = {3, 4} := by
    ext x
    rw [WeightedGraph.mem_boundary_iff]
    fin_cases x <;> constructor <;> intro h
    · exact False.elim ((by decide : (0 : Fin 6) ∉ V₂) h.1)
    · simp at h
    · exact False.elim ((by decide : (1 : Fin 6) ∉ V₂) h.1)
    · simp at h
    · exact False.elim ((by decide : (2 : Fin 6) ∉ V₂) h.1)
    · simp at h
    · simp
    · exact ⟨by decide, 1, by decide, by change scsAdj 3 1 = true; decide⟩
    · simp
    · exact ⟨by decide, 1, by decide, by change scsAdj 4 1 = true; decide⟩
    · rcases h with ⟨_, w, hw, hadj⟩
      change scsAdj 5 w = true at hadj
      fin_cases w <;>
        first | exact False.elim (hw (by decide)) | exact False.elim (Bool.false_ne_true hadj)
    · simp at h
  have hVC : (scsGraph.edgeInducedSubgraph (scsGraph.cutSet V₁)).verts = {1, 2, 3, 4} := by
    rw [edgeInducedSubgraph_cutSet_verts hdisj hunion, hL, hR]
    decide
  have hC : scsGraph.cutSet V₁ = {s(1, 3), s(1, 4), s(2, 4)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [WeightedGraph.s_mem_cutSet_iff]
      fin_cases a <;> fin_cases b <;>
        simp [V₁, scsGraph, mkFinGraph, scsAdj]
  have hpos : ∀ e ∈ scsGraph.cutSet V₁, 0 ≤ scsGraph.weight e := by
    intro e he
    rw [hC] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      (rw [scsGraph, mkFinGraph_weight _ _ _ _ _ (by decide)]; norm_num [scsWt])
  let M : Finset (Fin 6 × Fin 6) := {(2, 3)}
  have hM : IsBipartiteComplementMatching scsGraph
      (scsGraph.boundary V₁) (scsGraph.boundary V₂) M := by
    rw [isBipartiteComplementMatching_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [M, Finset.mem_singleton] at hp
      subst hp
      rw [hL, hR]
      exact ⟨by decide, by decide, by change scsAdj 2 3 ≠ true; decide⟩
    · intro u v₁ v₂ h1 h2
      simp only [M, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      rw [h1.2, h2.2]
    · intro u₁ u₂ v h1 h2
      simp only [M, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      rw [h1.1, h2.1]
  have hcard : 2 * ((scsGraph.edgeInducedSubgraph (scsGraph.cutSet V₁)).verts.card : ℤ) -
      2 * (3 : ℤ) - 1 ≤ (M.card : ℤ) := by
    rw [hVC]; decide
  have hrec := exists_perm_cut_all_of_matching (k := 3) scsGraph hdisj hunion hM hcard
  have hsep := scs_sufficient_matching_isOptimalityPreserving (k := 3) scsGraph hdisj hunion
    hpos hM hcard
  let p₁ : KPartition (scsGraph.inducedSubgraph V₁).verts 3 := fun x =>
    if x.1 = 1 then 1 else 0
  let p₂ : KPartition (scsGraph.inducedSubgraph V₂).verts 3 := fun x =>
    if x.1 = 4 then 1 else 0
  have hopt₁ : (scsGraph.inducedSubgraph V₁).IsOptimalKCut p₁ := by
    apply WeightedGraph.isOptimalKCut_of_cutEdges_eq_edgeFinset
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [WeightedGraph.s_mem_edgeFinset, WeightedGraph.inducedSubgraph_adj] at he
        rw [WeightedGraph.inducedSubgraph_weight_of_adj he.1 he.2.1 he.2.2]
        have hab : scsAdj a b = true := he.2.2
        rw [scsGraph, mkFinGraph_weight _ _ _ _ _ hab]
        rcases he with ⟨ha1, hb1, _⟩
        simp only [V₁, Finset.mem_insert, Finset.mem_singleton] at ha1 hb1
        rcases ha1 with rfl | rfl | rfl <;> rcases hb1 with rfl | rfl | rfl <;>
          first | exact False.elim (Bool.false_ne_true hab) | norm_num [scsWt]
    · ext e
      refine ⟨fun h => (scsGraph.inducedSubgraph V₁).cutEdges_subset_edgeFinset p₁ h, fun he => ?_⟩
      rw [WeightedGraph.mem_cutEdges]
      induction e using Sym2.ind with
      | _ a b =>
        rw [WeightedGraph.s_mem_edgeFinset, WeightedGraph.inducedSubgraph_adj] at he
        have ha : a ∈ (scsGraph.inducedSubgraph V₁).verts := by
          rw [WeightedGraph.inducedSubgraph_verts]; exact he.1
        have hb : b ∈ (scsGraph.inducedSubgraph V₁).verts := by
          rw [WeightedGraph.inducedSubgraph_verts]; exact he.2.1
        rw [WeightedGraph.isCutEdge_mk_iff (u := ⟨a, ha⟩) (v := ⟨b, hb⟩)]
        refine ⟨(WeightedGraph.inducedSubgraph_adj).mpr he, ?_⟩
        have hab : scsAdj a b = true := he.2.2
        rcases he with ⟨ha1, hb1, _⟩
        simp only [V₁, Finset.mem_insert, Finset.mem_singleton] at ha1 hb1
        rcases ha1 with rfl | rfl | rfl <;> rcases hb1 with rfl | rfl | rfl <;>
          first | exact False.elim (Bool.false_ne_true hab) | simp [p₁]
  have hopt₂ : (scsGraph.inducedSubgraph V₂).IsOptimalKCut p₂ := by
    apply WeightedGraph.isOptimalKCut_of_cutEdges_eq_edgeFinset
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [WeightedGraph.s_mem_edgeFinset, WeightedGraph.inducedSubgraph_adj] at he
        rw [WeightedGraph.inducedSubgraph_weight_of_adj he.1 he.2.1 he.2.2]
        have hab : scsAdj a b = true := he.2.2
        rw [scsGraph, mkFinGraph_weight _ _ _ _ _ hab]
        rcases he with ⟨ha2, hb2, _⟩
        simp only [V₂, Finset.mem_insert, Finset.mem_singleton] at ha2 hb2
        rcases ha2 with rfl | rfl | rfl <;> rcases hb2 with rfl | rfl | rfl <;>
          first | exact False.elim (Bool.false_ne_true hab) | norm_num [scsWt]
    · ext e
      refine ⟨fun h => (scsGraph.inducedSubgraph V₂).cutEdges_subset_edgeFinset p₂ h, fun he => ?_⟩
      rw [WeightedGraph.mem_cutEdges]
      induction e using Sym2.ind with
      | _ a b =>
        rw [WeightedGraph.s_mem_edgeFinset, WeightedGraph.inducedSubgraph_adj] at he
        have ha : a ∈ (scsGraph.inducedSubgraph V₂).verts := by
          rw [WeightedGraph.inducedSubgraph_verts]; exact he.1
        have hb : b ∈ (scsGraph.inducedSubgraph V₂).verts := by
          rw [WeightedGraph.inducedSubgraph_verts]; exact he.2.1
        rw [WeightedGraph.isCutEdge_mk_iff (u := ⟨a, ha⟩) (v := ⟨b, hb⟩)]
        refine ⟨(WeightedGraph.inducedSubgraph_adj).mpr he, ?_⟩
        have hab : scsAdj a b = true := he.2.2
        rcases he with ⟨ha2, hb2, _⟩
        simp only [V₂, Finset.mem_insert, Finset.mem_singleton] at ha2 hb2
        rcases ha2 with rfl | rfl | rfl <;> rcases hb2 with rfl | rfl | rfl <;>
          first | exact False.elim (Bool.false_ne_true hab) | simp [p₂]
  let p₁' := p₁.restrictSub (le_of_eq (scsGraph.inducedSubgraph_verts V₁).symm)
  let p₂' := p₂.restrictSub (le_of_eq (scsGraph.inducedSubgraph_verts V₂).symm)
  have hsome : (reconstructSCS scsGraph V₁ V₂ hunion p₁' p₂').isSome := by
    rw [reconstructSCS_isSome_iff scsGraph hdisj hunion p₁' p₂',
      exists_cut_all_iff_exists_perm scsGraph hdisj hunion p₁' p₂']
    exact hrec p₁' p₂'
  let p := (reconstructSCS scsGraph V₁ V₂ hunion p₁' p₂').get hsome
  have hp_eq : reconstructSCS scsGraph V₁ V₂ hunion p₁' p₂' = some p := (Option.some_get hsome).symm
  have hp_opt : scsGraph.IsOptimalKCut p :=
    reconstructSCS_isOptimalKCut scsGraph hdisj hunion hpos p₁ p₂ hopt₁ hopt₂ hp_eq
  have hw64 : Cslib.WordRAM.Fits 64
      (colorRelationDenseInstance scsGraph V₁ V₂ p₁' p₂').wordBound := by
    rw [colorRelationDenseInstance_wordBound]
    unfold Cslib.WordRAM.Fits
    norm_num
  obtain ⟨steps, hexec, hsteps, _⟩ :=
    reconstructSCS_wordRAM_matching_exec scsGraph V₁ V₂ p₁' p₂' hw64
  refine ⟨scsGraph, instDecidableRelScsGraphAdj, V₁, V₂, hdisj, hunion, hrec, ?_, ?_, hsep,
    p₁, p₂, p, hp_eq, hp_opt, steps, hexec, hsteps⟩
  · rw [hVC]; decide
  · rw [hC]; decide

/-! ### Witness 7: Necessity Barrier (`theorem:no_big_two_layer_separators`, `k = 3`) -/

private def bigSepAdj : Fin 6 → Fin 6 → Bool
  | 0, 3 | 3, 0 | 1, 4 | 4, 1 | 2, 5 | 5, 2 => true
  | _, _ => false

private def bigSepGraph : WeightedGraph (Fin 6) :=
  mkFinGraph bigSepAdj (by decide) (by decide) (fun _ _ => 1) (fun _ _ => rfl)

/-- Non-degenerate `k = 3` witness for `theorem:no_big_two_layer_separators`: a 3-edge matching
cut set with `|∂_G(V₁)| = 3 ≥ 3` admits partitions `(p₁, p₂)` that cannot be recombined to cut
all cut edges. -/
theorem witness_no_big_two_layer_separators :
    ∃ (G : WeightedGraph (Fin 6)) (V₁ V₂ : Finset (Fin 6))
      (hV₁ : V₁ ⊆ G.verts) (hV₂ : V₂ ⊆ G.verts)
      (p₁ : KPartition V₁ 3) (p₂ : KPartition V₂ 3),
      ¬ ∃ p : KPartition G.verts 3,
        (p.restrictSub hV₁).Equiv p₁ ∧
        (p.restrictSub hV₂).Equiv p₂ ∧
        G.cutSet V₁ ⊆ G.cutEdges p := by
  let V₁ : Finset (Fin 6) := {0, 1, 2}
  let V₂ : Finset (Fin 6) := {3, 4, 5}
  have hL : bigSepGraph.boundary V₁ = V₁ := by
    ext x
    rw [WeightedGraph.mem_boundary_iff]
    fin_cases x <;> constructor <;> intro h
    · decide
    · exact ⟨by decide, 3, by decide, by change bigSepAdj 0 3 = true; decide⟩
    · decide
    · exact ⟨by decide, 4, by decide, by change bigSepAdj 1 4 = true; decide⟩
    · decide
    · exact ⟨by decide, 5, by decide, by change bigSepAdj 2 5 = true; decide⟩
    all_goals
      first
      | exact False.elim ((by decide : _ ∉ V₁) h.1)
      | exact False.elim ((by decide : _ ∉ V₁) h)
  have hmax : 3 ≤ max (bigSepGraph.boundary V₁).card (bigSepGraph.boundary V₂).card :=
    le_trans (by rw [hL]; decide) (le_max_left _ _)
  obtain ⟨p₁, p₂, hno⟩ := no_big_two_layer_separators (k := 3) bigSepGraph
    (by decide : Disjoint V₁ V₂) (by decide : V₁ ∪ V₂ = bigSepGraph.verts) (by decide) hmax
  refine ⟨bigSepGraph, V₁, V₂, Finset.subset_univ _, Finset.subset_univ _, p₁, p₂, ?_⟩
  rintro ⟨p, h1, h2, h3⟩
  exact hno p h1 h2 h3

/-! ### Witness 8: Known-Solution Degree Criterion (Section 5.3, `k = 3`) -/

private def knownAdj : Fin 6 → Fin 6 → Bool
  | 0, 1 | 1, 0 | 1, 2 | 2, 1
  | 3, 5 | 5, 3 | 4, 5 | 5, 4
  | 0, 3 | 3, 0 | 2, 3 | 3, 2 | 0, 4 | 4, 0 | 1, 5 | 5, 1 => true
  | _, _ => false

private def knownGraph : WeightedGraph (Fin 6) :=
  mkFinGraph knownAdj (by decide) (by decide) (fun _ _ => 1) (fun _ _ => rfl)

/-- Non-degenerate `k = 3` witness for Section 5.3: `|∂_G(V₁)| = |∂_G(V₂)| = 3 = k` (so unknown-
solution separation is impossible by `theorem:no_big_two_layer_separators`), yet with the known
optimal 3-partition `p₂ = (0, 0, 1)` on `V₂ = {3, 4, 5}`, contracting same-color boundary vertices
yields contracted degrees `2 ≤ 3 - 1` and `1 ≤ 3 - 2`, making deletion of `V₂` optimality-
preserving. -/
theorem witness_known_solution_degree_criterion :
    ∃ (G : WeightedGraph (Fin 6)) (V₁ V₂ : Finset (Fin 6))
      (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
      (p₂ : KPartition (G.inducedSubgraph V₂).verts 3)
      (hrec : ∀ p₁ : KPartition V₁ 3, ∃ π : Equiv.Perm (Fin 3),
        ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 →
          p₁ v ≠ π (p₂ ⟨w.1, by rw [WeightedGraph.inducedSubgraph_verts]; exact w.2⟩)),
      (G.boundary V₁).card = 3 ∧
      (G.boundary V₂).card = 3 ∧
      (knownSolutionReduction G V₁ V₂ hdisj hunion p₂ hrec).IsReduction ∧
      (knownSolutionReduction G V₁ V₂ hdisj hunion p₂ hrec).IsOptimalityPreserving := by
  let V₁ : Finset (Fin 6) := {0, 1, 2}
  let V₂ : Finset (Fin 6) := {3, 4, 5}
  have hdisj : Disjoint V₁ V₂ := by decide
  have hunion : V₁ ∪ V₂ = knownGraph.verts := by decide
  have hL : knownGraph.boundary V₁ = V₁ := by
    ext x
    rw [WeightedGraph.mem_boundary_iff]
    fin_cases x <;> constructor <;> intro h
    · decide
    · exact ⟨by decide, 3, by decide, by change knownAdj 0 3 = true; decide⟩
    · decide
    · exact ⟨by decide, 5, by decide, by change knownAdj 1 5 = true; decide⟩
    · decide
    · exact ⟨by decide, 3, by decide, by change knownAdj 2 3 = true; decide⟩
    all_goals
      first
      | exact False.elim ((by decide : _ ∉ V₁) h.1)
      | exact False.elim ((by decide : _ ∉ V₁) h)
  have hR : knownGraph.boundary V₂ = V₂ := by
    ext x
    rw [WeightedGraph.mem_boundary_iff]
    fin_cases x <;> constructor <;> intro h
    · exact False.elim ((by decide : (0 : Fin 6) ∉ V₂) h.1)
    · exact False.elim ((by decide : (0 : Fin 6) ∉ V₂) h)
    · exact False.elim ((by decide : (1 : Fin 6) ∉ V₂) h.1)
    · exact False.elim ((by decide : (1 : Fin 6) ∉ V₂) h)
    · exact False.elim ((by decide : (2 : Fin 6) ∉ V₂) h.1)
    · exact False.elim ((by decide : (2 : Fin 6) ∉ V₂) h)
    · decide
    · exact ⟨by decide, 0, by decide, by change knownAdj 3 0 = true; decide⟩
    · decide
    · exact ⟨by decide, 0, by decide, by change knownAdj 4 0 = true; decide⟩
    · decide
    · exact ⟨by decide, 1, by decide, by change knownAdj 5 1 = true; decide⟩
  let p₂ : KPartition (knownGraph.inducedSubgraph V₂).verts 3 := fun x =>
    if x.1 = 5 then 1 else 0
  have hopt₂ : (knownGraph.inducedSubgraph V₂).IsOptimalKCut p₂ := by
    apply WeightedGraph.isOptimalKCut_of_cutEdges_eq_edgeFinset
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [WeightedGraph.s_mem_edgeFinset, WeightedGraph.inducedSubgraph_adj] at he
        rw [WeightedGraph.inducedSubgraph_weight_of_adj he.1 he.2.1 he.2.2,
          knownGraph, mkFinGraph_weight _ _ _ _ _ he.2.2]
        norm_num
    · ext e
      refine ⟨fun h => (knownGraph.inducedSubgraph V₂).cutEdges_subset_edgeFinset p₂ h,
        fun he => ?_⟩
      rw [WeightedGraph.mem_cutEdges]
      induction e using Sym2.ind with
      | _ a b =>
        rw [WeightedGraph.s_mem_edgeFinset, WeightedGraph.inducedSubgraph_adj] at he
        have ha : a ∈ (knownGraph.inducedSubgraph V₂).verts := by
          rw [WeightedGraph.inducedSubgraph_verts]; exact he.1
        have hb : b ∈ (knownGraph.inducedSubgraph V₂).verts := by
          rw [WeightedGraph.inducedSubgraph_verts]; exact he.2.1
        rw [WeightedGraph.isCutEdge_mk_iff (u := ⟨a, ha⟩) (v := ⟨b, hb⟩)]
        refine ⟨(WeightedGraph.inducedSubgraph_adj).mpr he, ?_⟩
        have hab : knownAdj a b = true := he.2.2
        fin_cases a <;> fin_cases b <;>
          first
          | exact False.elim (Bool.false_ne_true hab)
          | exact False.elim ((by decide : _ ∉ V₂) he.1)
          | exact False.elim ((by decide : _ ∉ V₂) he.2.1)
          | simp [p₂]
  have hpos : ∀ e ∈ knownGraph.cutSet V₁, 0 ≤ knownGraph.weight e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [WeightedGraph.s_mem_cutSet_iff] at he
      rw [knownGraph, mkFinGraph_weight _ _ _ _ _ he.1]
      norm_num
  let p₂' := p₂.restrictSub (le_of_eq (knownGraph.inducedSubgraph_verts V₂).symm)
  let B : Finset (Fin 3) :=
    (knownGraph.boundary V₂).attach.image
      (fun w => p₂' ⟨w.1, knownGraph.boundary_subset V₂ w.2⟩)
  have hB : B = {0, 1} := by
    ext c
    simp only [B, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, hR,
      Finset.mem_insert, Finset.mem_singleton]
    fin_cases c <;> constructor <;> intro h
    · left; rfl
    · exact ⟨3, by decide, by simp [p₂', p₂]⟩
    · right; rfl
    · exact ⟨5, by decide, by simp [p₂', p₂]⟩
    · rcases h with ⟨w, hw, hpw⟩
      fin_cases w <;>
        first
        | exact False.elim ((by decide : _ ∉ V₂) hw)
        | (simp [p₂', p₂] at hpw)
    · simp at h
  have hN0 : contractedColorNeighbors knownGraph V₁ V₂ p₂' 0 = {0, 2} := by
    ext u
    rw [mem_contractedColorNeighbors, hL, hR]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    fin_cases u <;> constructor <;> intro h
    · left; rfl
    · exact ⟨by decide, ⟨3, by decide⟩, by decide,
        by simp [p₂', p₂], by change knownAdj 0 3 = true; decide⟩
    · rcases h with ⟨_, ⟨w, hw⟩, _, hpw, hadj⟩
      change knownAdj 1 w = true at hadj
      fin_cases w <;>
        first
        | exact False.elim ((by decide : _ ∉ V₂) hw)
        | exact False.elim (Bool.false_ne_true hadj)
        | (simp [p₂', p₂] at hpw)
    · simp at h
    · right; rfl
    · exact ⟨by decide, ⟨3, by decide⟩, by decide,
        by simp [p₂', p₂], by change knownAdj 2 3 = true; decide⟩
    all_goals first | exact False.elim ((by decide : _ ∉ V₁) h.1) | simp at h
  have hN1 : contractedColorNeighbors knownGraph V₁ V₂ p₂' 1 = {1} := by
    ext u
    rw [mem_contractedColorNeighbors, hL, hR]
    simp only [Finset.mem_singleton]
    fin_cases u <;> constructor <;> intro h
    · rcases h with ⟨_, ⟨w, hw⟩, _, hpw, hadj⟩
      change knownAdj 0 w = true at hadj
      fin_cases w <;>
        first
        | exact False.elim ((by decide : _ ∉ V₂) hw)
        | exact False.elim (Bool.false_ne_true hadj)
        | (simp [p₂', p₂] at hpw)
    · simp at h
    · rfl
    · exact ⟨by decide, ⟨5, by decide⟩, by decide,
        by simp [p₂', p₂], by change knownAdj 1 5 = true; decide⟩
    · rcases h with ⟨_, ⟨w, hw⟩, _, hpw, hadj⟩
      change knownAdj 2 w = true at hadj
      fin_cases w <;>
        first
        | exact False.elim ((by decide : _ ∉ V₂) hw)
        | exact False.elim (Bool.false_ne_true hadj)
        | (simp [p₂', p₂] at hpw)
    · simp at h
    all_goals first | exact False.elim ((by decide : _ ∉ V₁) h.1) | simp at h
  let ord : Fin 2 ≃ B :=
    { toFun := fun i => ⟨⟨i.1, by omega⟩, by rw [hB]; fin_cases i <;> decide⟩
      invFun := fun ⟨c, hc⟩ => ⟨c.1, by
        rw [hB] at hc
        fin_cases c <;> simp at hc ⊢⟩
      left_inv := fun i => by ext; rfl
      right_inv := fun c => by ext; rfl }
  have hdeg : ∀ i : Fin 2,
      (contractedColorNeighbors knownGraph V₁ V₂ p₂' (ord i).1).card + i.1 < 3 := by
    intro i
    fin_cases i
    · change (contractedColorNeighbors knownGraph V₁ V₂ p₂' 0).card + 0 < 3
      rw [hN0]; decide
    · change (contractedColorNeighbors knownGraph V₁ V₂ p₂' 1).card + 1 < 3
      rw [hN1]; decide
  have hopt_red :=
    known_solution_degree_criterion_isOptimalityPreserving knownGraph hdisj hunion hpos p₂ hopt₂
      ord hdeg
  refine ⟨knownGraph, V₁, V₂, hdisj, hunion, p₂,
    exists_perm_of_known_solution_degrees knownGraph hdisj hunion p₂' ord hdeg,
    by rw [hL]; decide, by rw [hR]; decide,
    knownSolutionReduction_isReduction knownGraph hdisj hunion ⟨3, by decide⟩ p₂ _, hopt_red⟩

/-! ### Non-Necessity Counterexample for `theorem:two_layer_sufficient_matching` (`k = 4`) -/

private def ceAdj : Fin 6 → Fin 6 → Bool
  | 0, 3 | 3, 0 | 0, 4 | 4, 0 | 0, 5 | 5, 0 | 1, 3 | 3, 1 | 2, 3 | 3, 2 => true
  | _, _ => false

private def ceGraph : WeightedGraph (Fin 6) :=
  mkFinGraph ceAdj (by decide) (by decide) (fun _ _ => 1) (fun _ _ => rfl)

/-- **Section 5.2.2 Remark (`k = 4` Non-Necessity of `theorem:two_layer_sufficient_matching`)**:
For `k = 4`, the positive bipartite cut set `C = {{0, 3}, {0, 4}, {0, 5}, {1, 3}, {2, 3}}` on
`V₁ = {0, 1, 2}` and `V₂ = {3, 4, 5}` satisfies `|V_C| = 6 > 4`, `|C| = 5 ≥ 4`, and every matching
`M` in `Ḡ[C][∂(V₁), ∂(V₂)]` has `|M| ≤ 2 < 2(|V_C| - 4) - 1 = 3` (because `0` and `3` are
isolated in the bipartite complement). Nevertheless, every pair of `4`-partitions `(p₁, p₂)`
admits a colour permutation cutting all edges of `C`, so separating `G` at `C` is
optimality-preserving. -/
theorem matching_criterion_not_necessary_k4 :
    ∃ (G : WeightedGraph (Fin 6)) (V₁ V₂ : Finset (Fin 6))
      (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
      (hrec : ∀ (p₁ : KPartition V₁ 4) (p₂ : KPartition V₂ 4),
        ∃ π : Equiv.Perm (Fin 4), ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 →
          p₁ v ≠ π (p₂ w)),
      4 < (G.edgeInducedSubgraph (G.cutSet V₁)).verts.card ∧
      4 ≤ (G.cutSet V₁).card ∧
      (∀ M : Finset (Fin 6 × Fin 6),
        IsBipartiteComplementMatching G (G.boundary V₁) (G.boundary V₂) M →
        (M.card : ℤ) < 2 * ((G.edgeInducedSubgraph (G.cutSet V₁)).verts.card : ℤ) -
          2 * (4 : ℤ) - 1) ∧
      (scsSeparation (k := 4) G V₁ V₂ hdisj hunion hrec).IsOptimalityPreserving := by
  let V₁ : Finset (Fin 6) := {0, 1, 2}
  let V₂ : Finset (Fin 6) := {3, 4, 5}
  have hdisj : Disjoint V₁ V₂ := by decide
  have hunion : V₁ ∪ V₂ = ceGraph.verts := by decide
  have hL : ceGraph.boundary V₁ = V₁ := by
    ext x
    rw [WeightedGraph.mem_boundary_iff]
    fin_cases x <;> constructor <;> intro h
    · decide
    · exact ⟨by decide, 3, by decide, by change ceAdj 0 3 = true; decide⟩
    · decide
    · exact ⟨by decide, 3, by decide, by change ceAdj 1 3 = true; decide⟩
    · decide
    · exact ⟨by decide, 3, by decide, by change ceAdj 2 3 = true; decide⟩
    all_goals
      first
      | exact False.elim ((by decide : _ ∉ V₁) h.1)
      | exact False.elim ((by decide : _ ∉ V₁) h)
  have hR : ceGraph.boundary V₂ = V₂ := by
    ext x
    rw [WeightedGraph.mem_boundary_iff]
    fin_cases x <;> constructor <;> intro h
    · exact False.elim ((by decide : (0 : Fin 6) ∉ V₂) h.1)
    · exact False.elim ((by decide : (0 : Fin 6) ∉ V₂) h)
    · exact False.elim ((by decide : (1 : Fin 6) ∉ V₂) h.1)
    · exact False.elim ((by decide : (1 : Fin 6) ∉ V₂) h)
    · exact False.elim ((by decide : (2 : Fin 6) ∉ V₂) h.1)
    · exact False.elim ((by decide : (2 : Fin 6) ∉ V₂) h)
    · decide
    · exact ⟨by decide, 0, by decide, by change ceAdj 3 0 = true; decide⟩
    · decide
    · exact ⟨by decide, 0, by decide, by change ceAdj 4 0 = true; decide⟩
    · decide
    · exact ⟨by decide, 0, by decide, by change ceAdj 5 0 = true; decide⟩
  have hVC : (ceGraph.edgeInducedSubgraph (ceGraph.cutSet V₁)).verts = Finset.univ := by
    rw [edgeInducedSubgraph_cutSet_verts hdisj hunion, hL, hR]
    decide
  have hC : ceGraph.cutSet V₁ = {s(0, 3), s(0, 4), s(0, 5), s(1, 3), s(2, 3)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [WeightedGraph.s_mem_cutSet_iff]
      fin_cases a <;> fin_cases b <;>
        simp [V₁, ceGraph, mkFinGraph, ceAdj]
  have hpos : ∀ e ∈ ceGraph.cutSet V₁, 0 ≤ ceGraph.weight e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [WeightedGraph.s_mem_cutSet_iff] at he
      rw [ceGraph, mkFinGraph_weight _ _ _ _ _ he.1]
      norm_num
  have hMlt : ∀ M : Finset (Fin 6 × Fin 6),
      IsBipartiteComplementMatching ceGraph (ceGraph.boundary V₁) (ceGraph.boundary V₂) M →
      (M.card : ℤ) < 2 * ((ceGraph.edgeInducedSubgraph (ceGraph.cutSet V₁)).verts.card : ℤ) -
        2 * (4 : ℤ) - 1 := by
    intro M hM
    rw [isBipartiteComplementMatching_iff] at hM
    have hsub : M.image Prod.fst ⊆ ({1, 2} : Finset (Fin 6)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨a, b⟩, hab, rfl⟩
      rcases hM.1 (a, b) hab with ⟨haL, hbR, hnadj⟩
      rw [hL] at haL; rw [hR] at hbR
      simp only [V₁, Finset.mem_insert, Finset.mem_singleton] at haL
      simp only [V₂, Finset.mem_insert, Finset.mem_singleton] at hbR
      rcases haL with rfl | rfl | rfl
      · rcases hbR with rfl | rfl | rfl <;>
          exact False.elim (hnadj (by change ceAdj _ _ = true; decide))
      · dsimp; decide
      · dsimp; decide
    have hcard_eq : (M.image Prod.fst).card = M.card :=
      Finset.card_image_of_injOn (fun ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 hEq => by
        dsimp only at hEq
        subst hEq
        exact Prod.ext rfl (hM.2.1 u₁ v₁ v₂ h1 h2))
    have hle2 : M.card ≤ 2 := by
      rw [← hcard_eq]
      exact (Finset.card_le_card hsub).trans (by decide)
    rw [hVC]
    have h6 : (Finset.univ : Finset (Fin 6)).card = 6 := by decide
    omega
  have hrec : ∀ (p₁ : KPartition V₁ 4) (p₂ : KPartition V₂ 4),
      ∃ π : Equiv.Perm (Fin 4), ∀ (v : V₁) (w : V₂), ceGraph.graph.Adj v.1 w.1 →
        p₁ v ≠ π (p₂ w) := by
    intro p₁ p₂
    let c0 := p₁ ⟨0, by decide⟩
    let c1 := p₁ ⟨1, by decide⟩
    let c2 := p₁ ⟨2, by decide⟩
    let d3 := p₂ ⟨3, by decide⟩
    let d4 := p₂ ⟨4, by decide⟩
    let d5 := p₂ ⟨5, by decide⟩
    let Sleft : Finset (Fin 4) := {c0, c1, c2}
    have hSleft_lt : Sleft.card < (Finset.univ : Finset (Fin 4)).card := by
      have hle : Sleft.card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (by simp)) 1)
      have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
      omega
    have hne_c3 : (Finset.univ \ Sleft).Nonempty :=
      Finset.sdiff_nonempty.mpr (fun h => by have := Finset.card_le_card h; omega)
    let t3 : Fin 4 := hne_c3.choose
    have ht3_not_mem : t3 ∉ Sleft := (Finset.mem_sdiff.mp hne_c3.choose_spec).2
    have ht3_ne0 : t3 ≠ c0 := fun h => ht3_not_mem (h ▸ by simp [Sleft])
    have ht3_ne1 : t3 ≠ c1 := fun h => ht3_not_mem (h ▸ by simp [Sleft])
    have ht3_ne2 : t3 ≠ c2 := fun h => ht3_not_mem (h ▸ by simp [Sleft])
    let restSrc : Finset (Fin 4) := ({d4, d5} : Finset (Fin 4)).erase d3
    let restTgt : Finset (Fin 4) := Finset.univ \ {c0, t3}
    have hsrc_le : restSrc.card ≤ restTgt.card := by
      have hs : restSrc.card ≤ 2 :=
        (Finset.card_erase_le).trans ((Finset.card_insert_le _ _).trans (by simp))
      have ht : restTgt.card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_pair ht3_ne0.symm]
      omega
    obtain ⟨ρ, hρ⟩ := exists_perm_mapsTo_of_card_le hsrc_le
    let dom : Finset (Fin 4) := insert d3 restSrc
    let f : Fin 4 → Fin 4 := fun x => if x = d3 then t3 else ρ x
    have hfinj : Set.InjOn f dom := by
      intro x hx y hy hEq
      have hx' : x ∈ dom := Finset.mem_coe.mp hx
      have hy' : y ∈ dom := Finset.mem_coe.mp hy
      simp only [f] at hEq
      split_ifs at hEq with hxd hyd hyd
      · exact hxd.trans hyd.symm
      · have hyR : y ∈ restSrc := (Finset.mem_insert.mp hy').resolve_left hyd
        have hmem := hρ y hyR
        exact False.elim ((Finset.mem_sdiff.mp hmem).2 (by simp [← hEq]))
      · have hxR : x ∈ restSrc := (Finset.mem_insert.mp hx').resolve_left hxd
        have hmem := hρ x hxR
        exact False.elim ((Finset.mem_sdiff.mp hmem).2 (by simp [hEq]))
      · exact ρ.injective hEq
    obtain ⟨π, hπ⟩ := exists_perm_extending_injOn hfinj
    refine ⟨π, fun v w hadj => ?_⟩
    have hπd3 : π d3 = t3 := by
      rw [hπ d3 (Finset.mem_insert_self _ _)]
      simp [f]
    have hπ_ne0 : ∀ d ∈ ({d4, d5} : Finset (Fin 4)), π d ≠ c0 := by
      intro d hd
      by_cases hdd3 : d = d3
      · rw [hdd3, hπd3]; exact ht3_ne0
      · have hdR : d ∈ restSrc := Finset.mem_erase.mpr ⟨hdd3, hd⟩
        rw [hπ d (Finset.mem_insert_of_mem hdR)]
        simp only [f, hdd3, ↓reduceIte]
        intro hEq
        exact (Finset.mem_sdiff.mp (hρ d hdR)).2 (by simp [hEq])
    rcases v with ⟨v, hv⟩
    rcases w with ⟨w, hw⟩
    change ceAdj v w = true at hadj
    simp only [V₁, Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [V₂, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · change c0 ≠ π d3; rw [hπd3]; exact ht3_ne0.symm
    · change c0 ≠ π d4; exact (hπ_ne0 d4 (by simp)).symm
    · change c0 ≠ π d5; exact (hπ_ne0 d5 (by simp)).symm
    · change c1 ≠ π d3; rw [hπd3]; exact ht3_ne1.symm
    · exact False.elim (Bool.false_ne_true hadj)
    · exact False.elim (Bool.false_ne_true hadj)
    · change c2 ≠ π d3; rw [hπd3]; exact ht3_ne2.symm
    · exact False.elim (Bool.false_ne_true hadj)
    · exact False.elim (Bool.false_ne_true hadj)
  refine ⟨ceGraph, V₁, V₂, hdisj, hunion, hrec, ?_, ?_, hMlt,
    scsSeparation_isOptimalityPreserving ceGraph hdisj hunion hpos hrec⟩
  · rw [hVC]; decide
  · rw [hC]; decide

end Papers.arxiv_2607_03281
