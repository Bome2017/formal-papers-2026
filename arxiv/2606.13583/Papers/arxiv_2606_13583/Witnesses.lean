module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Ronitt Rubinfeld, "Testing
   Bipartiteness in Logarithmic Rounds", arXiv:2606.13583, https://arxiv.org/abs/2606.13583.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2606_13583.AdjacencyListModel
public import Papers.arxiv_2606_13583.AdjacencyListTester
public import Papers.arxiv_2606_13583.Analysis
public import Papers.arxiv_2606_13583.BirthdayParadox
public import Papers.arxiv_2606_13583.Defs
public import Papers.arxiv_2606_13583.GoemansWilliamson
public import Papers.arxiv_2606_13583.RandomWalkAlgorithm
public import Papers.arxiv_2606_13583.Streaming
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Witnesses

This module constructs concrete, non-degenerate graph, oracle, edge-stream, and distribution
instances (`K_3` on `Fin 3` and `C_4` on `Fin 4`) witnessing joint satisfiability of the hypotheses
of the main theorems of Fei and Rubinfeld, *"Testing Bipartiteness in Logarithmic Rounds"*
(`arXiv:2606.13583`):

- `triangleGraph` (`K_3` on `Fin 3`): 2-regular non-bipartite graph with `maxCutVal = 2 / 3`,
  `IsFarFromBipartite triangleGraph (1 / 3)`, an explicit valid adjacency-list oracle
  `triangleOracle`, and an explicit edge stream `triangleStream`.
- `cycleFourGraph` (`C_4` on `Fin 4`): 2-regular bipartite graph with `maxCutVal = 1`, an explicit
  valid adjacency-list oracle `cycleFourOracle`, and an explicit edge stream `cycleFourStream`.
- Joint-hypothesis witness theorems instantiating `thm_main_informal`, `thm_streaming`, `thm_main`,
  `thm_SDP`, `goemans_williamson_near_bipartite`, and `birthday_cross_collision`.
-/

public section

namespace Papers.arxiv_2606_13583

open Finset BigOperators Cslib.WeightedCut

section ConcreteGraphs

/-- The complete graph `K_3` on `Fin 3` (`u ≠ v`), a non-degenerate non-bipartite 2-regular
graph. -/
def triangleGraph : SimpleGraph (Fin 3) where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

instance instDecidableRelTriangleGraph : DecidableRel triangleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v))

theorem triangleGraph_degree (v : Fin 3) : triangleGraph.degree v = 2 := by
  fin_cases v <;> decide

theorem triangleGraph_edgeFinset_card : triangleGraph.edgeFinset.card = 3 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges triangleGraph
  have hdeg : ∑ v : Fin 3, triangleGraph.degree v = 6 := by
    simp [triangleGraph_degree]
  omega

theorem triangleGraph_totalDoubledWeight :
    totalDoubledWeight (simpleGraphAdj triangleGraph) = 6 := by
  rw [totalDoubledWeight_simpleGraphAdj, triangleGraph_edgeFinset_card]

theorem triangleGraph_maxCutVal : maxCutVal (simpleGraphAdj triangleGraph) = 2 / 3 := by
  have hcut_le : ∀ f : Fin 3 → Bool, cutFrac (simpleGraphAdj triangleGraph) f ≤ 2 / 3 := by
    intro f
    have hE := triangleGraph_totalDoubledWeight
    have hcw : cutFrac (simpleGraphAdj triangleGraph) f =
        (2 * ((Cslib.WeightedCut.cutWeight (simpleGraphAdj triangleGraph)
          (Finset.univ.filter fun u ↦ f u = true) : ℕ) : ℝ)) / 6 := by
      rw [cutFrac_eq_cutWeight_div (isMultigraph_simpleGraphAdj triangleGraph) f, hE]
      norm_num
    rw [hcw]
    have hnat : Cslib.WeightedCut.cutWeight (simpleGraphAdj triangleGraph)
        (Finset.univ.filter fun u ↦ f u = true) ≤ 2 := by
      simp only [Cslib.WeightedCut.cutWeight, simpleGraphAdj_apply]
      have hcard_le :
          (Finset.univ.filter fun u : Fin 3 ↦ f u = true).card *
            (Finset.univ \ Finset.univ.filter fun u : Fin 3 ↦ f u = true).card ≤ 2 := by
        set c := (Finset.univ.filter fun u : Fin 3 ↦ f u = true).card
        have hc : c ≤ 3 := by
          calc c ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (subset_univ _)
            _ = 3 := by simp
        have hsdiff :
            (Finset.univ \ Finset.univ.filter fun u : Fin 3 ↦ f u = true).card = 3 - c := by
          rw [Finset.card_sdiff_of_subset (subset_univ _)]
          simp [c]
        rw [hsdiff]
        interval_cases c <;> omega
      refine le_trans ?_ hcard_le
      calc ∑ u ∈ Finset.univ.filter fun u : Fin 3 ↦ f u = true,
            ∑ v ∈ Finset.univ \ Finset.univ.filter fun u : Fin 3 ↦ f u = true,
              (if triangleGraph.Adj u v then 1 else 0)
          ≤ ∑ _u ∈ Finset.univ.filter fun u : Fin 3 ↦ f u = true,
            ∑ _v ∈ Finset.univ \ Finset.univ.filter fun u : Fin 3 ↦ f u = true, 1 :=
              sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ by split_ifs <;> omega
        _ = (Finset.univ.filter fun u : Fin 3 ↦ f u = true).card *
            (Finset.univ \ Finset.univ.filter fun u : Fin 3 ↦ f u = true).card := by
              simp [sum_const]
    have hreal : ((Cslib.WeightedCut.cutWeight (simpleGraphAdj triangleGraph)
        (Finset.univ.filter fun u ↦ f u = true) : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hnat
    linarith
  have hcut_att : cutFrac (simpleGraphAdj triangleGraph) (fun u ↦ decide (u = 0)) = 2 / 3 := by
    rw [cutFrac_eq_cutWeight_div (isMultigraph_simpleGraphAdj triangleGraph),
      triangleGraph_totalDoubledWeight]
    have hcw : Cslib.WeightedCut.cutWeight (simpleGraphAdj triangleGraph)
        (Finset.univ.filter fun u : Fin 3 ↦ decide (u = 0) = true) = 2 := by
      simp only [Cslib.WeightedCut.cutWeight, simpleGraphAdj_apply]
      have hset : (Finset.univ.filter fun u : Fin 3 ↦ decide (u = 0) = true) = {0} := by
        ext u; fin_cases u <;> simp
      have hcomp : (Finset.univ \ ({0} : Finset (Fin 3))) = {1, 2} := by
        ext u; fin_cases u <;> simp
      rw [hset, hcomp]
      simp [triangleGraph]
    rw [hcw]
    norm_num
  refine le_antisymm ?_ (hcut_att.symm.le.trans (cutFrac_le_maxCutVal _ _))
  obtain ⟨f, hf⟩ := exists_cutFrac_eq_maxCutVal (simpleGraphAdj triangleGraph)
  rw [← hf]
  exact hcut_le f

theorem triangleGraph_isFar : IsFarFromBipartite triangleGraph (1 / 3) := by
  rw [far_from_bipartite_iff_maxCutVal_le triangleGraph
        (by rw [triangleGraph_edgeFinset_card]; omega),
    triangleGraph_maxCutVal]
  norm_num

/-- Explicit adjacency-list oracle for `triangleGraph` (`K_3`). -/
def triangleOracle : (q : AdjListQuery 3) → adjListSpec 3 q
  | Sum.inl _ => 2
  | Sum.inr (v, i) =>
      if i = 1 then some (v + 1)
      else if i = 2 then some (v + 2)
      else none

theorem triangleOracle_valid : IsValidAdjListOracle triangleGraph triangleOracle where
  deg_eq v := by rw [triangleGraph_degree v]; rfl
  nbr_out_of_range v i hi := by
    rw [triangleGraph_degree v] at hi
    have h1 : i ≠ 1 := fun h ↦ hi (by omega)
    have h2 : i ≠ 2 := fun h ↦ hi (by omega)
    simp [triangleOracle, h1, h2]
  nbr_bijection v := by
    have hd : triangleGraph.degree v = 2 := triangleGraph_degree v
    let toN : Fin (triangleGraph.degree v) → triangleGraph.neighborSet v := fun j ↦
      if j.val = 0 then ⟨v + 1, by fin_cases v <;> decide⟩
      else ⟨v + 2, by fin_cases v <;> decide⟩
    let ofN : triangleGraph.neighborSet v → Fin (triangleGraph.degree v) := fun u ↦
      if u.val = v + 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    refine ⟨⟨toN, ofN, ?_, ?_⟩, ?_⟩
    · intro j
      rcases j with ⟨k, hk⟩
      have hk2 : k < 2 := by omega
      interval_cases k
      · ext; simp [toN, ofN]
      · ext
        have hne : v + 2 ≠ v + 1 := by fin_cases v <;> decide
        simp [toN, ofN, hne]
    · intro u
      rcases u with ⟨w, hw⟩
      have hadj : triangleGraph.Adj v w := hw
      ext
      fin_cases v <;> fin_cases w <;> simp_all [toN, ofN, triangleGraph]
    · intro j
      rcases j with ⟨k, hk⟩
      have hk2 : k < 2 := by omega
      interval_cases k <;> simp [triangleOracle, toN]

/-- Explicit edge stream for `triangleGraph` (`K_3`). -/
def triangleStream : List (Fin 3 × Fin 3) :=
  [(0, 1), (1, 2), (2, 0)]

theorem triangleStream_isEdgeStreamOf :
    IsEdgeStreamOf (simpleGraphAdj triangleGraph) triangleStream where
  loopless_stream e he := by
    simp only [triangleStream, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  adj_eq_count u v := by
    rw [simpleGraphAdj_apply]
    fin_cases u <;> fin_cases v <;> decide

/-- The 4-cycle `C_4` on `Fin 4`, a non-degenerate bipartite 2-regular graph. -/
def cycleFourGraph : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

instance instDecidableRelCycleFourGraph : DecidableRel cycleFourGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val))

theorem cycleFourGraph_degree (v : Fin 4) : cycleFourGraph.degree v = 2 := by
  fin_cases v <;> decide

theorem cycleFourGraph_edgeFinset_card : cycleFourGraph.edgeFinset.card = 4 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges cycleFourGraph
  have hdeg : ∑ v : Fin 4, cycleFourGraph.degree v = 8 := by
    simp [cycleFourGraph_degree]
  omega

theorem cycleFourGraph_isBipartite : cycleFourGraph.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v : Fin 4 ↦ ⟨v.val % 2, Nat.mod_lt _ (by norm_num)⟩)
    fun {u v} h ↦ by fin_cases u <;> fin_cases v <;> simp_all [cycleFourGraph]⟩

theorem cycleFourGraph_maxCutVal : maxCutVal (simpleGraphAdj cycleFourGraph) = 1 := by
  have hE : 0 < totalDoubledWeight (simpleGraphAdj cycleFourGraph) := by
    rw [totalDoubledWeight_simpleGraphAdj, cycleFourGraph_edgeFinset_card]; omega
  exact (maxCutVal_eq_one_iff_isBipartite hE).mpr
    ((isBipartiteMultigraph_simpleGraphAdj_iff cycleFourGraph).mpr cycleFourGraph_isBipartite)

/-- Explicit adjacency-list oracle for `cycleFourGraph` (`C_4`). -/
def cycleFourOracle : (q : AdjListQuery 4) → adjListSpec 4 q
  | Sum.inl _ => 2
  | Sum.inr (v, i) =>
      if i = 1 then some (v + 1)
      else if i = 2 then some (v + 3)
      else none

theorem cycleFourOracle_valid : IsValidAdjListOracle cycleFourGraph cycleFourOracle where
  deg_eq v := by rw [cycleFourGraph_degree v]; rfl
  nbr_out_of_range v i hi := by
    rw [cycleFourGraph_degree v] at hi
    have h1 : i ≠ 1 := fun h ↦ hi (by omega)
    have h2 : i ≠ 2 := fun h ↦ hi (by omega)
    simp [cycleFourOracle, h1, h2]
  nbr_bijection v := by
    have hd : cycleFourGraph.degree v = 2 := cycleFourGraph_degree v
    let toN : Fin (cycleFourGraph.degree v) → cycleFourGraph.neighborSet v := fun j ↦
      if j.val = 0 then ⟨v + 1, by fin_cases v <;> decide⟩
      else ⟨v + 3, by fin_cases v <;> decide⟩
    let ofN : cycleFourGraph.neighborSet v → Fin (cycleFourGraph.degree v) := fun u ↦
      if u.val = v + 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    refine ⟨⟨toN, ofN, ?_, ?_⟩, ?_⟩
    · intro j
      rcases j with ⟨k, hk⟩
      have hk2 : k < 2 := by omega
      interval_cases k
      · ext; simp [toN, ofN]
      · ext
        have hne : v + 3 ≠ v + 1 := by fin_cases v <;> decide
        simp [toN, ofN, hne]
    · intro u
      rcases u with ⟨w, hw⟩
      have hadj : cycleFourGraph.Adj v w := hw
      ext
      fin_cases v <;> fin_cases w <;> simp_all [toN, ofN, cycleFourGraph]
    · intro j
      rcases j with ⟨k, hk⟩
      have hk2 : k < 2 := by omega
      interval_cases k <;> simp [cycleFourOracle, toN]

/-- Explicit edge stream for `cycleFourGraph` (`C_4`). -/
def cycleFourStream : List (Fin 4 × Fin 4) :=
  [(0, 1), (1, 2), (2, 3), (3, 0)]

theorem cycleFourStream_isEdgeStreamOf :
    IsEdgeStreamOf (simpleGraphAdj cycleFourGraph) cycleFourStream where
  loopless_stream e he := by
    simp only [cycleFourStream, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  adj_eq_count u v := by
    rw [simpleGraphAdj_apply]
    fin_cases u <;> fin_cases v <;> decide

end ConcreteGraphs

section MainTheoremWitnesses

/-- Joint non-vacuity witness for Theorem 1.3 (`thm_main_informal`) at `\varepsilon = 1 / 3`,
simultaneously exercising both a non-degenerate yes-instance (`C_4` on `Fin 4`) and a
non-degenerate no-instance (`K_3` on `Fin 3`) against concrete valid adjacency-list oracles. -/
theorem witness_thm_main_informal :
    ∃ (C_w C_l C_q : ℕ),
      (evalAdjList cycleFourOracle (adjListBipTester 4 (by omega) (1 / 3)) true).toReal = 1 ∧
      (2 / 3 : ℝ) ≤
        (evalAdjList triangleOracle (adjListBipTester 3 (by omega) (1 / 3)) false).toReal ∧
      (adjListBipTester 4 (by omega) (1 / 3)).IsQueryBounded
        (C_q * ⌈Real.sqrt (4 : ℕ) * Real.logb 2 (4 : ℕ)⌉₊) ∧
      (adjListBipTester 3 (by omega) (1 / 3)).IsQueryBounded
        (C_q * ⌈Real.sqrt (3 : ℕ) * Real.logb 2 (3 : ℕ)⌉₊) ∧
      0 < C_w + C_l + C_q := by
  obtain ⟨C_w, C_l, C_q, hspec⟩ :=
    thm_main_informal (ε := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  have h4 := hspec 4 (by omega)
  have h3 := hspec 3 (by omega)
  have hacc4 : (evalAdjList cycleFourOracle
      (adjListBipTester 4 (by omega) (1 / 3)) true).toReal = 1 :=
    h4.2.2.2.2 cycleFourGraph (fun v ↦ by rw [cycleFourGraph_degree]; omega)
      cycleFourOracle cycleFourOracle_valid cycleFourGraph_isBipartite
  have hrej3 : (2 / 3 : ℝ) ≤ (evalAdjList triangleOracle
      (adjListBipTester 3 (by omega) (1 / 3)) false).toReal :=
    ((isAdjListBipTester_iff _ _).mp h3.2.2.2.1 triangleGraph
      (fun v ↦ by rw [triangleGraph_degree]; omega)
      triangleOracle triangleOracle_valid).2 triangleGraph_isFar
  have hpos : 0 < C_w + C_l + C_q := by
    have h4l := h4.2.1
    have hlog4 : (1 : ℝ) ≤ Real.logb 2 (4 : ℕ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    have hceil_pos : 0 < ⌈(200 : ℝ) * ((1 / 3 : ℝ) / 2)⁻¹ ^ 8 * Real.logb 2 (4 : ℕ)⌉₊ :=
      Nat.ceil_pos.mpr (by positivity)
    have hCl_pos : 0 < C_l := by
      by_contra h0
      have hCl0 : C_l = 0 := by omega
      rw [hCl0, zero_mul] at h4l
      omega
    omega
  exact ⟨C_w, C_l, C_q, hacc4, hrej3, h4.2.2.1, h3.2.2.1, hpos⟩

/-- Joint non-vacuity witness for Theorem 1.6 (`thm_streaming`) at `\varepsilon = 1 / 3` and
`c = 2`, exercising both the bipartite stream `C_4` (accepted with probability `1`) and the
non-bipartite stream `K_3` (rejected with probability at least `2 / 3`). -/
theorem witness_thm_streaming :
    ∃ (σ₄ σ₃ : Type)
      (μ₄ : Cslib.Streaming.MultiPass.Randomized σ₄ (Fin 4 × Fin 4) Bool)
      (μ₃ : Cslib.Streaming.MultiPass.Randomized σ₃ (Fin 3 × Fin 3) Bool)
      (p₄ b₄ p₃ b₃ : ℕ),
      μ₄.SpaceLE p₄ (4 ^ 2) b₄ ∧
      μ₃.SpaceLE p₃ (3 ^ 2) b₃ ∧
      (μ₄.map (fun alg ↦ alg.run p₄ cycleFourStream) true).toReal = 1 ∧
      (2 / 3 : ℝ) ≤ (μ₃.map (fun alg ↦ alg.run p₃ triangleStream) false).toReal := by
  obtain ⟨_, _, hspec⟩ := thm_streaming (ε := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 2
  obtain ⟨σ₄, μ₄, p₄, b₄, _, _, hsp₄, _, hacc₄⟩ := hspec 4 (by omega)
  obtain ⟨σ₃, μ₃, p₃, b₃, _, _, hsp₃, hsol₃, _⟩ := hspec 3 (by omega)
  refine ⟨σ₄, σ₃, μ₄, μ₃, p₄, b₄, p₃, b₃, hsp₄, hsp₃, ?_, ?_⟩
  · exact hacc₄ (simpleGraphAdj cycleFourGraph) cycleFourStream cycleFourStream_isEdgeStreamOf
      (by decide) (by decide) (by rw [cycleFourGraph_maxCutVal])
  · exact ((solvesMaxCutGap_iff μ₃ p₃ (3 ^ 2) 1 (1 - 1 / 3)).mp hsol₃
      (simpleGraphAdj triangleGraph) triangleStream triangleStream_isEdgeStreamOf
      (by decide) (by decide)).2 (by rw [triangleGraph_maxCutVal]; norm_num)

/-- The optimal `BasicSDP` matrix for `K_3`: `1` on the diagonal and `-1/2` off the diagonal
(corresponding to three unit vectors at `120°` in `ℝ²`), achieving objective `3 / 4`. -/
noncomputable def triangleSDPMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 : ℝ) else -(1 / 2 : ℝ)

theorem triangleSDPMatrix_feasible : IsBasicSDPFeasible triangleSDPMatrix where
  posSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, triangleSDPMatrix, Matrix.of_apply]
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, triangleSDPMatrix, Matrix.of_apply]
      norm_num
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 2 - x 0)]
  diag_le_one i := by simp [triangleSDPMatrix]

theorem triangleSDPMatrix_objective :
    sdpObjective (simpleGraphAdj triangleGraph) triangleSDPMatrix = 3 / 4 := by
  rw [sdpObjective_eq, triangleGraph_totalDoubledWeight]
  have htr : (adjMatrix (simpleGraphAdj triangleGraph) * triangleSDPMatrix).trace =
      ∑ i : Fin 3, ∑ j : Fin 3,
        adjMatrix (simpleGraphAdj triangleGraph) i j * triangleSDPMatrix j i := rfl
  rw [htr]
  simp only [adjMatrix_apply, simpleGraphAdj_apply]
  simp only [triangleGraph, triangleSDPMatrix, Matrix.of_apply, Fin.sum_univ_three]
  norm_num

/-- Joint non-vacuity witness for Theorem 2.3 (`thm_main`), Theorem 2.2 (`goemans_williamson`),
and Proposition 2.2 (`bipTest_accept_of_bipartite`) on `C_4` and `K_3`. -/
theorem witness_thm_main_and_gw :
    (∀ m : ℕ, ∀ ε : ℝ,
      (bipTest (simpleGraphAdj cycleFourGraph)
        (by rw [totalDoubledWeight_simpleGraphAdj, cycleFourGraph_edgeFinset_card]; omega)
        m ε true).toReal = 1) ∧
    (2 / 3 : ℝ) <
      (bipTest (simpleGraphAdj triangleGraph)
        (by rw [triangleGraph_totalDoubledWeight]; omega)
        (4 * ⌈(200 : ℝ) * (1 / 4 : ℝ)⁻¹ ^ 8 * Real.logb 2 (Fintype.card (Fin 3))⌉₊)
        ((1 / 4 : ℝ) ^ 4 / 9) false).toReal ∧
    (1 - Real.sqrt (1 / 4 : ℝ) ≤ maxCutVal (simpleGraphAdj triangleGraph)) := by
  have hE₄ : 0 < totalDoubledWeight (simpleGraphAdj cycleFourGraph) := by
    rw [totalDoubledWeight_simpleGraphAdj, cycleFourGraph_edgeFinset_card]; omega
  have hE₃ : 0 < totalDoubledWeight (simpleGraphAdj triangleGraph) := by
    rw [triangleGraph_totalDoubledWeight]; omega
  refine ⟨fun m ε ↦ bipTest_accept_of_bipartite (isMultigraph_simpleGraphAdj cycleFourGraph) hE₄
    ((isBipartiteMultigraph_simpleGraphAdj_iff cycleFourGraph).mpr cycleFourGraph_isBipartite) m ε,
    ?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hmc := thm_main (isMultigraph_simpleGraphAdj triangleGraph) hE₃ (by simp)
      (ε := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hle
    rw [triangleGraph_maxCutVal] at hmc
    norm_num at hmc
  · refine goemans_williamson_near_bipartite (isMultigraph_simpleGraphAdj triangleGraph) hE₃
      (ε := (1 / 4 : ℝ)) (by norm_num) ?_
    have hle := sdpObjective_le_basicSDPOpt (simpleGraphAdj triangleGraph)
      triangleSDPMatrix_feasible
    rw [triangleSDPMatrix_objective] at hle
    linarith

/-- Joint non-vacuity witness for Lemma A.1 (`birthday_cross_collision`) on two distinct
overlapping distributions on `Fin 3`. -/
theorem witness_birthday_cross_collision :
    let p₀ : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    let p₁ : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
    ∃ (hp0 : ∀ i, 0 ≤ p₀ i) (hp1 : ∀ i, 0 ≤ p₁ i)
      (hs0 : ∑ i, p₀ i = 1) (hs1 : ∑ i, p₁ i = 1),
      (1 / 2 : ℝ) ≤ ((Cslib.Probability.PMF.iid
        (pairMixturePMF p₀ p₁ hp0 hp1 hs0 hs1)
        (64 * ⌈(4 * (1 / 2 : ℝ))⁻¹ * Real.log (2 / (1 / 2 : ℝ)) * Real.sqrt 3⌉₊)).toOuterMeasure
        {x | HasCrossCollision x}).toReal := by
  let p₀ : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  let p₁ : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
  have hp0 : ∀ i : Fin 3, 0 ≤ p₀ i := fun i ↦ by fin_cases i <;> norm_num [p₀]
  have hp1 : ∀ i : Fin 3, 0 ≤ p₁ i := fun i ↦ by fin_cases i <;> norm_num [p₁]
  have hs0 : ∑ i : Fin 3, p₀ i = 1 := by simp [Fin.sum_univ_three, p₀]; norm_num
  have hs1 : ∑ i : Fin 3, p₁ i = 1 := by simp [Fin.sum_univ_three, p₁]; norm_num
  have hl1 : ∑ i : Fin 3, |p₀ i - p₁ i| ≤ 2 - (1 / 2 : ℝ) := by
    simp [Fin.sum_univ_three, p₀, p₁]; norm_num
  refine ⟨hp0, hp1, hs0, hs1, ?_⟩
  have h := birthday_cross_collision (n := 3) (ε := (1 / 2 : ℝ)) (δ := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp0 hp1 hs0 hs1 hl1
  dsimp only at h
  simp only [Nat.cast_ofNat] at h
  linarith

end MainTheoremWitnesses

end Papers.arxiv_2606_13583
