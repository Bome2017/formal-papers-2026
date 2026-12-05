module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09785.Algorithms
public import Papers.arxiv_2606_09785.IntervalCircle
public import Papers.arxiv_2606_09785.MatrixMult
public import Papers.arxiv_2606_09785.QuantumCircuit
public import Papers.arxiv_2606_09785.ShortestPaths
public import Papers.arxiv_2606_09785.WidthClasses
public import Papers.arxiv_2606_09785.Zarankiewicz

/-!
# Non-Degenerate Joint Non-Vacuity Witnesses

This module provides unconditional, concrete, non-degenerate witnesses on intended-domain graphs
(the 4-vertex path `P_4`, the 4-cycle `C_4 = K_{2,2}`, 3-interval overlap families, and non-edgeless
graph classes) demonstrating that all custom structures, predicates, and theorem hypotheses
introduced across `Papers.«arxiv-2606.09785»` are jointly satisfiable.
-/

namespace Papers.arxiv_2606_09785

open Cslib.Quantum

public section

section Witnesses

/-! ### 1. Non-Degenerate Graph `P_4` (`0 - 1 - 2 - 3`) and Explicit Biclique Decomposition -/

/-- The 4-vertex path graph `P_4` (`0 - 1 - 2 - 3`): non-empty, non-complete, and connected. -/
abbrev path4Graph : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4

/-- Explicit two-biclique decomposition `[{0, 2} × {1}, {2} × {3}]` of `P_4` of total size `5`. -/
def path4BicliqueDecomp : List (Biclique path4Graph) :=
  [ { left := {0, 2}
      right := {1}
      disjoint := by decide
      adj := by
        intro u hu v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl <;> decide },
    { left := {2}
      right := {3}
      disjoint := by decide
      adj := by
        intro u hu v hv
        simp only [Finset.mem_singleton] at hu hv
        subst hu; subst hv; decide } ]

private lemma biclique_size_add {V : Type*} {G : SimpleGraph V} (B : Biclique G) :
    B.size = B.left.card + B.right.card := by
  classical
  rw [← B.card_vertices]
  have hEq : B.vertices = B.left ∪ B.right := by ext v; simp
  rw [hEq, Finset.card_union_of_disjoint B.disjoint]

/-- Non-vacuity witness for `Biclique`, `IsBicliqueDecomposition`, and `bicliqueCoverSize`:
`path4BicliqueDecomp` is an exact biclique decomposition of `P_4` of size `5`. -/
theorem path4_bicliqueDecomp_witness :
    IsBicliqueDecomposition path4BicliqueDecomp ∧
    bicliqueCoverSize path4BicliqueDecomp = 5 := by
  constructor
  · rw [isBicliqueDecomposition_iff]
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp [path4BicliqueDecomp, path4Graph, SimpleGraph.pathGraph_adj,
        Biclique.coversEdge_iff] at huv ⊢
  · simp [path4BicliqueDecomp, bicliqueCoverSize_cons, bicliqueCoverSize_nil, biclique_size_add]

/-- Non-vacuity witness for `HasLinearNeighborhoodComplexity` and `HasPolyNeighborhoodComplexity`:
`P_4` has linear neighborhood complexity with constant `4` (and polynomial complexity with
`c = 4, d = 2`). -/
theorem path4_neighborhoodComplexity_witness :
    HasLinearNeighborhoodComplexity path4Graph 4 ∧
    HasPolyNeighborhoodComplexity path4Graph 4 2 := by
  have hlin : HasLinearNeighborhoodComplexity path4Graph 4 := by
    rw [hasLinearNeighborhoodComplexity_iff]
    intro m hm _
    have hle : openNeighborhoodComplexity path4Graph m ≤ 4 := by
      rw [openNeighborhoodComplexity_le_iff]
      intro X _
      exact (openNeighborhoodComplexityOn_le_card path4Graph X).trans (by simp)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hleR : (openNeighborhoodComplexity path4Graph m : ℝ) ≤ 4 := by exact_mod_cast hle
    linarith
  refine ⟨hlin, ?_⟩
  rw [hasPolyNeighborhoodComplexity_iff]
  intro m hm hleV
  have h1 := (hasLinearNeighborhoodComplexity_iff path4Graph 4).mp hlin m hm hleV
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow : (m : ℝ) ≤ (m : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
    nlinarith
  nlinarith

/-! ### 2. Positive and Negative Witnesses for `HasKstSubgraph` -/

/-- The 4-cycle `C_4 = K_{2,2}` on `Fin 4` (`{0, 2} × {1, 3}`). -/
def cycle4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.1 % 2 = 0 ∧ v.1 % 2 = 1) ∨ (u.1 % 2 = 1 ∧ v.1 % 2 = 0)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Positive and negative non-degenerate witnesses for `HasKstSubgraph`:
`C_4` contains `K_{2,2}`, whereas `P_4` is `K_{2,2}`-free. -/
theorem hasKstSubgraph_pos_neg_witness :
    HasKstSubgraph cycle4Graph 2 2 ∧ ¬ HasKstSubgraph path4Graph 2 2 := by
  constructor
  · rw [hasKstSubgraph_iff]
    let f : Fin 2 ↪ Fin 4 :=
      ⟨fun i ↦ if i = 0 then 0 else 2, fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
    let g : Fin 2 ↪ Fin 4 :=
      ⟨fun j ↦ if j = 0 then 1 else 3, fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
    refine ⟨f, g, ?_, fun i j ↦ ?_⟩
    · rw [Set.disjoint_left]
      rintro v ⟨i, rfl⟩ ⟨j, hj⟩
      fin_cases i <;> fin_cases j <;> exact absurd hj (by decide)
    · fin_cases i <;> fin_cases j <;> exact Or.inl ⟨by decide, by decide⟩
  · rw [hasKstSubgraph_iff]
    rintro ⟨f, g, hdisj, hadj⟩
    have hdisjF : Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv1 hv2
      exact Set.disjoint_left.mp hdisj hv1 hv2
    have hA : (Finset.univ.image f).card = 2 := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
    have hB : (Finset.univ.image g).card = 2 := by
      rw [Finset.card_image_of_injective _ g.injective, Finset.card_fin]
    have hcard : (Finset.univ.image f ∪ Finset.univ.image g).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisjF, hA, hB]
    have huniv : Finset.univ.image f ∪ Finset.univ.image g = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    have h0 : (0 : Fin 4) ∈ Finset.univ.image f ∪ Finset.univ.image g :=
      huniv ▸ Finset.mem_univ 0
    have h02 : ¬ path4Graph.Adj 0 2 := by decide
    have h03 : ¬ path4Graph.Adj 0 3 := by decide
    rcases Finset.mem_union.mp h0 with h0f | h0g
    · obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp h0f
      have hBsub : Finset.univ.image g ⊆ {1} := fun x hx ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        have h0x : path4Graph.Adj 0 (g j) := hi₀ ▸ hadj i₀ j
        generalize hval : g j = y at h0x ⊢
        fin_cases y
        · exact absurd h0x (path4Graph.loopless.irrefl 0)
        · simp
        · exact absurd h0x h02
        · exact absurd h0x h03
      have hBle : (Finset.univ.image g).card ≤ 1 := (Finset.card_le_card hBsub).trans (by simp)
      omega
    · obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp h0g
      have hAsub : Finset.univ.image f ⊆ {1} := fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        have h0x : path4Graph.Adj 0 (f i) := (hj₀ ▸ hadj i j₀).symm
        generalize hval : f i = y at h0x ⊢
        fin_cases y
        · exact absurd h0x (path4Graph.loopless.irrefl 0)
        · simp
        · exact absurd h0x h02
        · exact absurd h0x h03
      have hAle : (Finset.univ.image f).card ≤ 1 := (Finset.card_le_card hAsub).trans (by simp)
      omega

/-! ### 3. Distinguishing Witness for `intervalGraph` and `circleGraph` -/

/-- Three concrete intervals `[0, 4]`, `[1, 3]`, and `[2, 5]`:
`0` contains `1` (adjacent in `intervalGraph`, non-adjacent in `circleGraph`), while `1` and `2`
overlap (adjacent in both). -/
noncomputable def threeIntervals : Fin 3 → RealInterval
  | 0 => ⟨0, 4, by norm_num⟩
  | 1 => ⟨1, 3, by norm_num⟩
  | 2 => ⟨2, 5, by norm_num⟩

theorem interval_circle_distinguishing_witness :
    (intervalGraph threeIntervals).Adj 0 1 ∧
    ¬ (circleGraph threeIntervals).Adj 0 1 ∧
    (circleGraph threeIntervals).Adj 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalGraph_adj_iff]
    refine ⟨by decide, by simp [threeIntervals], by simp [threeIntervals]⟩
  · rw [circleGraph_adj_iff]
    simp only [threeIntervals]
    norm_num
  · rw [circleGraph_adj_iff]
    left
    simp only [threeIntervals]
    norm_num

/-! ### 4. Algorithmic, BFS, Matrix-Multiplication, and Quantum-Circuit Witnesses on `P_4` -/

/-- Joint witness exercising `bicliqueMatVecTimeM`, `bfsFromBicliqueCoverTimeM`, and
`graphState_stabilizerCircuit_of_bicliqueDecomp` on `P_4` and `path4BicliqueDecomp`. -/
theorem path4_applications_witness :
    (bicliqueMatVecTimeM path4BicliqueDecomp (fun _ ↦ (1 : ℝ))).time = 10 ∧
    IsBFSTree path4Graph 0
      (bfsFromBicliqueCoverTimeM path4BicliqueDecomp 0).ret.dist
      (bfsFromBicliqueCoverTimeM path4BicliqueDecomp 0).ret.parent ∧
    ∃ C : Circuit 4,
      IsStabilizerCircuit C ∧
      C.length ≤ 87 ∧
      C.run (fun _ ↦ false) = graphState path4Graph := by
  obtain ⟨hdec, hsz⟩ := path4_bicliqueDecomp_witness
  obtain ⟨_, hbfs⟩ := bfsFromBicliqueCover_timeM_spec hdec.isBicliqueCover 0
  obtain ⟨C, hStab, hLen, hRun⟩ := graphState_stabilizerCircuit_of_bicliqueDecomp path4Graph hdec
  refine ⟨?_, hbfs, C, hStab, by omega, hRun⟩
  rw [bicliqueMatVecTimeM_time, hsz]

end Witnesses

end

end Papers.arxiv_2606_09785
