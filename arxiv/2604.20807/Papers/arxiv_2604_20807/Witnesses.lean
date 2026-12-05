module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Abdulaziz, Thomas Ammer, Christoph
   Madlener, "Formal Primal-Dual Algorithm Analysis", arXiv:2604.20807,
   https://arxiv.org/abs/2604.20807. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20807.NaiveMatching
public import Papers.arxiv_2604_20807.HungarianMethod
public import Papers.arxiv_2604_20807.OnlineMatching
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Joint-Hypothesis Witnesses (`arXiv:2604.20807`)

Instantiates every headline theorem and algorithm of *Formal Primal-Dual Algorithm Analysis*
(`arXiv:2604.20807`) on concrete, non-degenerate 4-vertex bipartite graphs (`|L| = |R| = 2`) with
distinct positive real weights, verifying joint non-vacuity of all hypotheses:

* `sampleGraph`: complete bipartite `K_{2,2}` on `Fin 4` (`L = {0, 1}`, `R = {2, 3}`) with
  asymmetric edge weights `w(0,2) = 5`, `w(0,3) = 2`, `w(1,2) = 3`, `w(1,3) = 1`, where the
  unique max-weight matching (`{0,2}, {1,3}`, weight `6`) differs from the unique min-weight
  perfect matching (`{0,3}, {1,2}`, weight `5`, certified by an mp-feasible potential with a
  negative component `-1`).
* `infeasibleGraph`: 4-vertex bipartite graph (`L = {0, 1}`, `R = {2, 3}`) with edges `{0,2}`
  and `{1,2}` (equal side sizes `|L| = |R| = 2`, no perfect matching), exercising the
  `dualUnbounded` infeasibility branch of Algorithm 2.
* `triTwoGraph`: asymmetric upper-triangular 4-vertex bipartite graph with edges `{0,2}`,
  `{0,3}`, `{1,2}` and arrival order `[2, 3]`, witnessing Theorem 6 (`RANKING`) on a non-complete
  instance with max-cardinality matching of size `2`.
-/

public section

namespace Papers.arxiv_2604_20807

section ConcreteInstances

/-- Left vertex partition `{0, 1} ⊆ Fin 4`. -/
def sampleL : Finset (Fin 4) := {0, 1}

/-- Right vertex partition `{2, 3} ⊆ Fin 4`. -/
def sampleR : Finset (Fin 4) := {2, 3}

/-- Complete bipartite graph `K_{2,2}` on `Fin 4` between `sampleL = {0, 1}` and
`sampleR = {2, 3}`. -/
def sampleGraph : SimpleGraph (Fin 4) where
  Adj u v := (u ∈ sampleL ∧ v ∈ sampleR) ∨ (u ∈ sampleR ∧ v ∈ sampleL)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hu, hv⟩ ↦ .inr ⟨hv, hu⟩) (fun ⟨hu, hv⟩ ↦ .inl ⟨hv, hu⟩)⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp [sampleL, sampleR] at h⟩

private def sampleWeightInt : Fin 4 → Fin 4 → ℤ
  | 0, 2 | 2, 0 => 5
  | 0, 3 | 3, 0 => 2
  | 1, 2 | 2, 1 => 3
  | 1, 3 | 3, 1 => 1
  | _, _ => 0

private def sampleWeightAux (u v : Fin 4) : ℝ :=
  (sampleWeightInt u v : ℝ)

private theorem sampleWeightAux_symm (u v : Fin 4) :
    sampleWeightAux u v = sampleWeightAux v u := by
  fin_cases u <;> fin_cases v <;> rfl

/-- Asymmetric positive edge weights on `sampleGraph`:
`w(0,2) = 5`, `w(0,3) = 2`, `w(1,2) = 3`, `w(1,3) = 1`. -/
def sampleWeight : Sym2 (Fin 4) → ℝ :=
  Sym2.lift ⟨sampleWeightAux, sampleWeightAux_symm⟩

theorem isBipartition_sampleGraph : IsBipartition sampleGraph sampleL sampleR := by
  refine ⟨?_, ?_, fun u v h ↦ h⟩
  · decide
  · decide

/-- Bipartite graph on `Fin 4` with `|L| = |R| = 2` and edges `{0,2}, {1,2}` (no perfect
matching, since vertex `3` is isolated). -/
def infeasibleGraph : SimpleGraph (Fin 4) where
  Adj u v := (u ∈ sampleL ∧ v = 2) ∨ (u = 2 ∧ v ∈ sampleL)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hu, hv⟩ ↦ .inr ⟨hv, hu⟩) (fun ⟨hu, hv⟩ ↦ .inl ⟨hv, hu⟩)⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp [sampleL] at h⟩

theorem isBipartition_infeasibleGraph : IsBipartition infeasibleGraph sampleL sampleR := by
  refine ⟨by decide, by decide, fun u v h ↦ ?_⟩
  rcases h with ⟨hu, rfl⟩ | ⟨rfl, hv⟩
  · exact Or.inl ⟨hu, by decide⟩
  · exact Or.inr ⟨by decide, hv⟩

/-- Asymmetric `2 + 2` upper-triangular bipartite graph on `Fin 4` with edges `{0,2}, {0,3},
{1,2}`. -/
def triTwoGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (u = 1 ∧ v = 2) ∨
      ((u = 2 ∨ u = 3) ∧ v = 0) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, hv⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hv, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inl ⟨rfl, hu⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩

theorem isBipartition_triTwoGraph : IsBipartition triTwoGraph sampleL sampleR := by
  refine ⟨by decide, by decide, fun u v h ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp [triTwoGraph, sampleL, sampleR] at h ⊢

end ConcreteInstances

section HeadlineWitnesses

/-- Joint non-vacuity witness for **Lemma 1 (`isMaxWeightMatching_of_feasible_potential`)**:
on `sampleGraph` with `sampleWeight`, matching `M = {s(0,2), s(1,3)}` and feasible potential
`π = ![2, 0, 3, 1]` satisfy all four hypotheses and certify max weight `6`. -/
theorem witness_lemma1_maxWeightMatching :
    let M : Finset (Sym2 (Fin 4)) := {s(0, 2), s(1, 3)}
    let π : Fin 4 → ℝ := ![2, 0, 3, 1]
    IsMatching sampleGraph M ∧
      IsFeasiblePotential sampleGraph sampleWeight π ∧
      (∀ e ∈ M, IsTight sampleWeight π e) ∧
      (∀ v : Fin 4, π v ≠ 0 → v ∈ matchedVertices M) ∧
      IsMaxWeightMatching sampleGraph sampleWeight M ∧
      matchingWeight sampleWeight M = 6 := by
  intro M π
  have hM : IsMatching sampleGraph M := by
    refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne x hx₁ hx₂ ↦ ?_⟩
    · rcases Finset.mem_insert.mp he with rfl | he'
      · exact Or.inl ⟨by decide, by decide⟩
      · rw [Finset.mem_singleton.mp he']
        exact Or.inl ⟨by decide, by decide⟩
    · rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · exact hne rfl
      · rw [Finset.mem_singleton.mp h₂'] at hx₂
        fin_cases x <;> simp [Sym2.mem_iff] at hx₁ hx₂
      · rw [Finset.mem_singleton.mp h₁'] at hx₁
        fin_cases x <;> simp [Sym2.mem_iff] at hx₁ hx₂
      · rw [Finset.mem_singleton.mp h₁', Finset.mem_singleton.mp h₂'] at hne
        exact hne rfl
  have hπ : IsFeasiblePotential sampleGraph sampleWeight π := by
    refine ⟨fun v ↦ by fin_cases v <;> norm_num [π], fun e he ↦ ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : sampleGraph.Adj u v := he
      fin_cases u <;> fin_cases v <;>
        simp [sampleGraph, sampleL, sampleR] at hadj <;>
        norm_num [sampleWeight, sampleWeightAux, sampleWeightInt, π]
  have htight : ∀ e ∈ M, IsTight sampleWeight π e := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · rw [isTight_mk_iff]
      norm_num [sampleWeight, sampleWeightAux, sampleWeightInt, π]
    · rw [Finset.mem_singleton.mp he', isTight_mk_iff]
      norm_num [sampleWeight, sampleWeightAux, sampleWeightInt, π]
  have hcover : ∀ v : Fin 4, π v ≠ 0 → v ∈ matchedVertices M := by
    intro v _
    rw [mem_matchedVertices]
    fin_cases v
    · exact ⟨s(0, 2), by simp [M], by simp⟩
    · exact ⟨s(1, 3), by simp [M], by simp⟩
    · exact ⟨s(0, 2), by simp [M], by simp⟩
    · exact ⟨s(1, 3), by simp [M], by simp⟩
  have ⟨hmax, heq⟩ := isMaxWeightMatching_of_feasible_potential hM hπ htight hcover
  have hsum : potentialSum π = 6 := by
    rw [potentialSum_eq_sum]
    simp [Fin.sum_univ_four, π]
    norm_num
  exact ⟨hM, hπ, htight, hcover, hmax, heq.trans hsum⟩

/-- Joint non-vacuity witness for **Lemma 2 (`pda_adjustment`)** and **Lemma 3
(`naive_terminates`)**: on `sampleGraph` with integer-multiple weights (`α = 1`), PDA with
`S = {0, 1}`, `ε = 2` reduces `π₀ = ![5, 3, 0, 0]` (`sum = 8`) to feasible potential of sum `6`,
and Algorithm 1 terminates returning a max-weight matching of weight `6`. -/
theorem witness_lemma2_and_lemma3_naive :
    let π₀ : Fin 4 → ℝ := ![5, 3, 0, 0]
    IsFeasiblePotential sampleGraph sampleWeight (pdaUpdate sampleGraph sampleWeight π₀ sampleL 2) ∧
      potentialSum (pdaUpdate sampleGraph sampleWeight π₀ sampleL 2) = 6 ∧
      ∃ k M, naiveIter sampleGraph sampleL sampleR sampleWeight k
        (naiveInitPotential sampleGraph sampleL sampleWeight) = some M ∧
        IsMaxWeightMatching sampleGraph sampleWeight M ∧
        matchingWeight sampleWeight M = 6 := by
  intro π₀
  have hπ₀ : IsFeasiblePotential sampleGraph sampleWeight π₀ := by
    refine ⟨fun v ↦ by fin_cases v <;> norm_num [π₀], fun e he ↦ ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : sampleGraph.Adj u v := he
      fin_cases u <;> fin_cases v <;>
        simp [sampleGraph, sampleL, sampleR] at hadj <;>
        norm_num [sampleWeight, sampleWeightAux, sampleWeightInt, π₀]
  have hGamma : tightNeighbors sampleGraph sampleWeight π₀ sampleL = {2} := by
    ext v
    rw [mem_tightNeighbors_iff]
    fin_cases v
    · simp [sampleL]
    · simp [sampleL]
    · constructor
      · intro _
        exact Finset.mem_singleton_self _
      · intro _
        refine ⟨by decide, 0, by decide, Or.inl ⟨by decide, by decide⟩, ?_⟩
        rw [isTight_mk_iff]
        norm_num [sampleWeight, sampleWeightAux, sampleWeightInt, π₀]
    · constructor
      · rintro ⟨_, u, hu, _, htight⟩
        rw [isTight_mk_iff] at htight
        fin_cases u
        · norm_num [sampleWeight, sampleWeightAux, sampleWeightInt, π₀] at htight
        · norm_num [sampleWeight, sampleWeightAux, sampleWeightInt, π₀] at htight
        · simp [sampleL] at hu
        · simp [sampleL] at hu
      · intro h
        exact absurd h (by decide)
  have hS_indep : ∀ u ∈ sampleL, ∀ v ∈ sampleL, ¬ sampleGraph.Adj u v := fun u hu v hv ↦
    isBipartition_sampleGraph.not_adj_of_mem_L hu hv
  have hε_slack : ∀ u ∈ sampleL, ∀ v, v ∉ sampleL →
      v ∉ tightNeighbors sampleGraph sampleWeight π₀ sampleL →
      sampleGraph.Adj u v → (2 : ℝ) ≤ slack sampleWeight π₀ s(u, v) := by
    intro u hu v hvL hvN hadj
    rw [hGamma] at hvN
    rw [slack_mk]
    fin_cases u <;> fin_cases v <;>
      simp [sampleL, sampleGraph, sampleR] at hu hvL hvN hadj <;>
      norm_num [sampleWeight, sampleWeightAux, sampleWeightInt, π₀]
  have hε_pot : ∀ v ∈ sampleL, (2 : ℝ) ≤ π₀ v := by
    intro v hv
    fin_cases v <;> simp [sampleL] at hv <;> norm_num [π₀]
  have ⟨hfeas', hsum'⟩ := pda_adjustment hπ₀ hS_indep (by norm_num) hε_slack hε_pot
  have hsum6 : potentialSum (pdaUpdate sampleGraph sampleWeight π₀ sampleL 2) = 6 := by
    rw [hsum', hGamma]
    have hsum0 : potentialSum π₀ = 8 := by
      rw [potentialSum_eq_sum]
      simp [Fin.sum_univ_four, π₀]
      norm_num
    have hLcard : sampleL.card = 2 := by decide
    rw [hsum0, hLcard]
    norm_num
  have hw1 : ∀ e ∈ sampleGraph.edgeSet, IsIntMultipleOf 1 (sampleWeight e) := by
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      exact isIntMultipleOf_of_eq (sampleWeightInt u v) (by rw [mul_one]; rfl)
  obtain ⟨k, M, hrun, hmax⟩ := naive_terminates isBipartition_sampleGraph 1 hw1
  have hM6 : matchingWeight sampleWeight M = 6 := by
    obtain ⟨hM_w, _, _, _, hmax_w, hw_eq⟩ := witness_lemma1_maxWeightMatching
    exact le_antisymm (hw_eq ▸ hmax_w.weight_ge M hmax.isMatching)
      (hw_eq ▸ hmax.weight_ge _ hM_w)
  exact ⟨hfeas', hsum6, k, M, hrun, hmax, hM6⟩

/-- Joint non-vacuity witness for **Lemma 4 (`isMinWeightPerfectMatching_of_mpFeasible_potential`)**
and **Lemma 5 (`hungarianMethodConcrete_correct`)** on both feasible (`sampleGraph`, min weight
`5`, certified with negative potential `π(3) = -1`) and infeasible (`infeasibleGraph`, returning
`none`) 4-vertex bipartite instances. -/
theorem witness_lemma4_and_lemma5_hungarian :
    let M_min : Finset (Sym2 (Fin 4)) := {s(0, 3), s(1, 2)}
    let π_min : Fin 4 → ℝ := ![3, 2, 1, -1]
    let π₀ : Fin 4 → ℝ := fun _ ↦ 0
    IsPerfectMatching sampleGraph M_min ∧
      IsMPFeasiblePotential sampleGraph sampleWeight π_min ∧
      (∀ e ∈ M_min, IsTight sampleWeight π_min e) ∧
      IsMinWeightPerfectMatching sampleGraph sampleWeight M_min ∧
      matchingWeight sampleWeight M_min = 5 ∧
      (∃ M_hm, hungarianMethodConcrete isBipartition_sampleGraph
          (w := sampleWeight) (π := π₀) (by
            refine ⟨fun e _ ↦ ?_⟩
            induction e using Sym2.ind with
            | _ u v =>
              fin_cases u <;> fin_cases v <;>
                norm_num [sampleWeight, sampleWeightAux, sampleWeightInt, π₀]) = some M_hm ∧
        IsMinWeightPerfectMatching sampleGraph sampleWeight M_hm ∧
        matchingWeight sampleWeight M_hm = 5) ∧
      (hungarianMethodConcrete isBipartition_infeasibleGraph
        (w := sampleWeight) (π := π₀) (by
          refine ⟨fun e _ ↦ ?_⟩
          induction e using Sym2.ind with
          | _ u v =>
            fin_cases u <;> fin_cases v <;>
              norm_num [sampleWeight, sampleWeightAux, sampleWeightInt, π₀]) = none ∧
        ¬ ∃ M', IsPerfectMatching infeasibleGraph M') := by
  intro M_min π_min π₀
  have hM_min : IsPerfectMatching sampleGraph M_min := by
    refine ⟨⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne x hx₁ hx₂ ↦ ?_⟩, fun v ↦ ?_⟩
    · rcases Finset.mem_insert.mp he with rfl | he'
      · exact Or.inl ⟨by decide, by decide⟩
      · rw [Finset.mem_singleton.mp he']
        exact Or.inl ⟨by decide, by decide⟩
    · rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · exact hne rfl
      · rw [Finset.mem_singleton.mp h₂'] at hx₂
        fin_cases x <;> simp [Sym2.mem_iff] at hx₁ hx₂
      · rw [Finset.mem_singleton.mp h₁'] at hx₁
        fin_cases x <;> simp [Sym2.mem_iff] at hx₁ hx₂
      · rw [Finset.mem_singleton.mp h₁', Finset.mem_singleton.mp h₂'] at hne
        exact hne rfl
    · rw [mem_matchedVertices]
      fin_cases v
      · exact ⟨s(0, 3), by simp [M_min], by simp⟩
      · exact ⟨s(1, 2), by simp [M_min], by simp⟩
      · exact ⟨s(1, 2), by simp [M_min], by simp⟩
      · exact ⟨s(0, 3), by simp [M_min], by simp⟩
  have hπ_min : IsMPFeasiblePotential sampleGraph sampleWeight π_min := by
    refine ⟨fun e he ↦ ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : sampleGraph.Adj u v := he
      fin_cases u <;> fin_cases v <;>
        simp [sampleGraph, sampleL, sampleR] at hadj <;>
        norm_num [sampleWeight, sampleWeightAux, sampleWeightInt, π_min]
  have htight : ∀ e ∈ M_min, IsTight sampleWeight π_min e := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · rw [isTight_mk_iff]
      norm_num [sampleWeight, sampleWeightAux, sampleWeightInt, π_min]
    · rw [Finset.mem_singleton.mp he', isTight_mk_iff]
      norm_num [sampleWeight, sampleWeightAux, sampleWeightInt, π_min]
  have ⟨hmin, heq⟩ := isMinWeightPerfectMatching_of_mpFeasible_potential hM_min hπ_min htight
  have hsum5 : potentialSum π_min = 5 := by
    rw [potentialSum_eq_sum]
    simp [Fin.sum_univ_four, π_min]
    norm_num
  have hw5 : matchingWeight sampleWeight M_min = 5 := heq.symm.trans hsum5
  have hπ₀_s : IsMPFeasiblePotential sampleGraph sampleWeight π₀ := by
    refine ⟨fun e _ ↦ ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      fin_cases u <;> fin_cases v <;>
        norm_num [sampleWeight, sampleWeightAux, sampleWeightInt, π₀]
  obtain ⟨M_hm, hhm_eq, hhm_min⟩ :=
    hungarianMethodConcrete_returns_minWeight_of_exists_perfect
      isBipartition_sampleGraph hπ₀_s ⟨M_min, hM_min⟩
  have hhm_w5 : matchingWeight sampleWeight M_hm = 5 :=
    le_antisymm (hw5 ▸ hhm_min.weight_le M_min hM_min)
      (hw5 ▸ hmin.weight_le M_hm hhm_min.isPerfectMatching)
  have hno_perf : ¬ ∃ M', IsPerfectMatching infeasibleGraph M' := by
    rintro ⟨M', hM'⟩
    obtain ⟨e, heM', h3e⟩ := mem_matchedVertices.mp (hM'.covers_all 3)
    have heG : e ∈ infeasibleGraph.edgeSet := hM'.isMatching.subset_edges e heM'
    induction e using Sym2.ind with
    | _ u v =>
      rcases Sym2.mem_iff.mp h3e with rfl | rfl
      · fin_cases v <;> simp [infeasibleGraph, sampleL] at heG
      · fin_cases u <;> simp [infeasibleGraph, sampleL] at heG
  have hπ₀_i : IsMPFeasiblePotential infeasibleGraph sampleWeight π₀ := by
    refine ⟨fun e _ ↦ ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      fin_cases u <;> fin_cases v <;>
        norm_num [sampleWeight, sampleWeightAux, sampleWeightInt, π₀]
  have hinf_none : hungarianMethodConcrete isBipartition_infeasibleGraph hπ₀_i = none :=
    (hungarianMethodConcrete_eq_none_iff isBipartition_infeasibleGraph hπ₀_i).mpr hno_perf
  exact ⟨hM_min, hπ_min, htight, hmin, hw5,
    ⟨M_hm, hhm_eq, hhm_min, hhm_w5⟩, ⟨hinf_none, hno_perf⟩⟩

/-- Joint non-vacuity witness for **Theorem 6 (`ranking_competitive_ratio`)**:
on the asymmetric `2 + 2` upper-triangular bipartite graph `triTwoGraph` with arrival order
`[2, 3]` and maximum-cardinality matching `M = {s(0, 3), s(1, 2)}` of size `2 > 0`,
`1 - 1 / Real.exp 1 ≤ expectedRankingSize triTwoGraph sampleL [2, 3] / 2`. -/
theorem witness_theorem6_ranking :
    let M : Finset (Sym2 (Fin 4)) := {s(0, 3), s(1, 2)}
    IsArrivalOrder sampleR ([2, 3] : List (Fin 4)) ∧
      IsMaxCardMatching triTwoGraph M ∧
      M.card = 2 ∧
      1 - 1 / Real.exp 1 ≤ expectedRankingSize triTwoGraph sampleL [2, 3] / (2 : ℝ) := by
  intro M
  have hω : IsArrivalOrder sampleR ([2, 3] : List (Fin 4)) := by
    refine ⟨by decide, fun u ↦ ?_⟩
    fin_cases u <;> decide
  have hM : IsMatching triTwoGraph M := by
    refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne x hx₁ hx₂ ↦ ?_⟩
    · rcases Finset.mem_insert.mp he with rfl | he'
      · exact Or.inl ⟨rfl, Or.inr rfl⟩
      · rw [Finset.mem_singleton.mp he']
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · exact hne rfl
      · rw [Finset.mem_singleton.mp h₂'] at hx₂
        fin_cases x <;> simp [Sym2.mem_iff] at hx₁ hx₂
      · rw [Finset.mem_singleton.mp h₁'] at hx₁
        fin_cases x <;> simp [Sym2.mem_iff] at hx₁ hx₂
      · rw [Finset.mem_singleton.mp h₁', Finset.mem_singleton.mp h₂'] at hne
        exact hne rfl
  have hcard : M.card = 2 := by decide
  have hmax : IsMaxCardMatching triTwoGraph M := by
    refine ⟨hM, fun M' hM' ↦ ?_⟩
    rw [hcard]
    have hle := hM'.card_le_left isBipartition_triTwoGraph
    have hL2 : sampleL.card = 2 := by decide
    omega
  exact ⟨hω, hmax, hcard,
    ranking_competitive_ratio isBipartition_triTwoGraph hω hmax hcard (by norm_num)⟩

end HeadlineWitnesses

end Papers.arxiv_2604_20807
