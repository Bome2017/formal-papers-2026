module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lujia Wang, Huan Zhou, "A planar signed
   graph with circular chromatic number five", arXiv:2610.34118,
   https://arxiv.org/abs/2610.34118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34118.Defs
public import Papers.arxiv_2610_34118.Fillings
public import Papers.arxiv_2610_34118.FiveColoring
public import Papers.arxiv_2610_34118.Gadget
public import Papers.arxiv_2610_34118.Graphs
public import Papers.arxiv_2610_34118.Planarity

/-!
# Main Results: Theorem 1.1 and Supremum Bounds

This module combines the lower-bound machinery (`Fillings.lean`, `Gadget.lean`), the planarity and
triangulation proof (`Planarity.lean`), and the explicit circular $5$-coloring and $6$-coloring
upper bounds (`FiveColoring.lean`) to establish Theorem 1.1 and the
Section 3 supremum bound $5 \le \chi_c(\mathcal{SP}) \le 6$ of Wang and Zhou.

## Main declarations

* `Papers.arxiv_2610_34118.five_le_of_isCircularColoring_G85`: no circular $r$-coloring of
  $G_{85}$ exists for $r < 5$.
* `Papers.arxiv_2610_34118.circChromaticNum_G85_eq_five`: $\chi_c(G_{85}) = 5$.
* `Papers.arxiv_2610_34118.exists_planar_signed_triangulation_circChromaticNum_five`:
  **Theorem 1.1**, both in the paper's convention and bridged to
  `PaperLib`'s `SignedGraph.circChromaticNum`.
* `Papers.arxiv_2610_34118.planarSignedSup_bounds`: Section 3 supremum bound
  $5 \le \chi_c(\mathcal{SP}) \le 6$.
-/

public section

namespace Papers.arxiv_2610_34118

/-! ### 1. Lower Bound and Exact Circular Chromatic Number of $G_{85}$ -/

/-- Every circular $r$-coloring of $G_{85}$ satisfies $5 \le r$ (Section 2.4 lower bound). -/
theorem five_le_of_isCircularColoring_G85 {r : ℝ} {φ : Fin 85 → AddCircle r}
    (hφ : IsCircularColoring G85 r φ) : 5 ≤ r := by
  have hr4 : 4 ≤ r := four_le_of_allNeg_K4 hφ embedK4
    (fun i j hij ↦ embedK4_adj (TMinus_adj.mpr hij))
    (fun i j hij ↦ by rw [embedK4_edgeSign (TMinus_adj.mpr hij), TMinus_edgeSign])
  by_contra hlt
  push Not at hlt
  have huv : G85.ground.Adj gU gV := embedK4_adj (TMinus_adj.mpr (by decide : tmU ≠ tmV))
  have hvx : G85.ground.Adj gV gX := embedK4_adj (TMinus_adj.mpr (by decide : tmV ≠ tmW))
  have hxu : G85.ground.Adj gX gU := embedK4_adj (TMinus_adj.mpr (by decide : tmW ≠ tmU))
  obtain ⟨hs_uv, hs_vx, hs_xu⟩ := G85_frame_outer_edges_short hφ hr4 hlt huv hvx hxu
  have hlong := TMinus_embed_exactly_one_long hφ hr4 hlt embedK4
    (fun _ _ h ↦ embedK4_adj h) (fun _ _ h ↦ embedK4_edgeSign h) huv hvx hxu
  rcases hlong with ⟨hl, _, _⟩ | ⟨_, hl, _⟩ | ⟨_, _, hl⟩
  · exact (isLongEdge_def G85 r φ huv).mp hl hs_uv
  · exact (isLongEdge_def G85 r φ hvx).mp hl hs_vx
  · exact (isLongEdge_def G85 r φ hxu).mp hl hs_xu

/-- No circular $r$-coloring of $G_{85}$ exists for $r < 5$. -/
theorem not_hasCircularColoring_G85_of_lt_five {r : ℝ} (hr : r < 5) :
    ¬ HasCircularColoring G85 r := by
  intro h
  obtain ⟨φ, hφ⟩ := (hasCircularColoring_def G85 r).mp h
  linarith [five_le_of_isCircularColoring_G85 hφ]

/-- Lower bound $5 \le \chi_c(G_{85})$. -/
theorem five_le_circChromaticNum_G85 : 5 ≤ circChromaticNum G85 :=
  le_circChromaticNum_of_forall_not_hasCircularColoring isCircularColorable_G85
    fun _ hr ↦ not_hasCircularColoring_G85_of_lt_five hr

/-- Exact circular chromatic number $\chi_c(G_{85}) = 5$. -/
theorem circChromaticNum_G85_eq_five : circChromaticNum G85 = 5 :=
  le_antisymm circChromaticNum_G85_le_five five_le_circChromaticNum_G85

/-- Exact circular chromatic number of $-G_{85}$ under `PaperLib`'s
`SignedGraph.circChromaticNum` (NWZ2021 sign convention). -/
theorem paperLib_circChromaticNum_neg_G85 :
    (toSignedMultigraph (-G85)).circChromaticNum = 5 := by
  rw [← circChromaticNum_eq_paperLib, circChromaticNum_G85_eq_five]

/-! ### 2. Theorem 1.1 -/

/-- **Theorem 1.1**: There exists a simple plane signed triangulation
$(G, \sigma)$ on $85$ vertices with circular chromatic number exactly $5$ (stated with straight-line
and topological planarity, maximal planarity, and both the paper's CNS2026 convention and
`PaperLib`'s NWZ2021 convention). -/
theorem exists_planar_signed_triangulation_circChromaticNum_five :
    ∃ (S : SimpleGraph.SignedGraph (Fin 85)),
      S.ground.IsStraightLinePlanar ∧
      S.ground.IsTopologicallyPlanar ∧
      S.ground.IsMaximalPlanarGraph ∧
      circChromaticNum S = 5 ∧
      (toSignedMultigraph (-S)).circChromaticNum = 5 :=
  ⟨G85, isStraightLinePlanar_G85, isTopologicallyPlanar_G85, isMaximalPlanarGraph_G85,
    circChromaticNum_G85_eq_five, paperLib_circChromaticNum_neg_G85⟩

/-! ### 3. Section 3 Supremum Bounds for $\mathcal{SP}$ -/

/-- The set of circular chromatic numbers attained by finite simple planar signed graphs
$\mathcal{SP}$ (indexed over canonical finite vertex sets `Fin n`). -/
def planarSignedCircChromaticSet : Set ℝ :=
  {c : ℝ | ∃ (n : ℕ) (S : SimpleGraph.SignedGraph (Fin n)),
    S.ground.IsTopologicallyPlanar ∧ circChromaticNum S = c}

theorem planarSignedCircChromaticSet_def :
    planarSignedCircChromaticSet =
      {c : ℝ | ∃ (n : ℕ) (S : SimpleGraph.SignedGraph (Fin n)),
        S.ground.IsTopologicallyPlanar ∧ circChromaticNum S = c} := by rfl

/-- The supremum $\chi_c(\mathcal{SP}) = \sup\{\chi_c(G, \sigma) : (G, \sigma) \in \mathcal{SP}\}$.
-/
noncomputable def planarSignedSup : ℝ :=
  sSup planarSignedCircChromaticSet

theorem planarSignedSup_def : planarSignedSup = sSup planarSignedCircChromaticSet := by rfl

/-- Every element of `planarSignedCircChromaticSet` is bounded above by $6$. -/
theorem planarSignedCircChromaticSet_bddAbove : BddAbove planarSignedCircChromaticSet := by
  refine ⟨6, ?_⟩
  rintro c ⟨n, S, hP, rfl⟩
  exact circChromaticNum_le_six_of_isTopologicallyPlanar S hP

/-- `5` belongs to `planarSignedCircChromaticSet`, witnessed by $G_{85}$. -/
theorem five_mem_planarSignedCircChromaticSet : (5 : ℝ) ∈ planarSignedCircChromaticSet :=
  ⟨85, G85, isTopologicallyPlanar_G85, circChromaticNum_G85_eq_five⟩

/-- **Section 3 Supremum Bound**: $5 \le \chi_c(\mathcal{SP}) \le 6$. -/
theorem planarSignedSup_bounds : 5 ≤ planarSignedSup ∧ planarSignedSup ≤ 6 := by
  rw [planarSignedSup_def]
  refine ⟨le_csSup planarSignedCircChromaticSet_bddAbove five_mem_planarSignedCircChromaticSet,
    csSup_le ⟨5, five_mem_planarSignedCircChromaticSet⟩ ?_⟩
  rintro c ⟨n, S, hP, rfl⟩
  exact circChromaticNum_le_six_of_isTopologicallyPlanar S hP

end Papers.arxiv_2610_34118
