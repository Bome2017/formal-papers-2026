module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Salazar, Abraham Duarte, Mauricio G.
   C. Resende, J. Manuel Colmenar, "Metaheuristic algorithms for the induced P-median problem
   with upgrades", arXiv:2602.16170v1, https://arxiv.org/abs/2602.16170v1, DOI:
   https://doi.org/10.1016/j.knosys.2026.115579. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16170.Heuristics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Induced *p*-Median Problem with Upgrades: Heuristic Discrepancy Witnesses

This module constructs concrete strongly connected finite-graph counterexamples witnessing the
statement discrepancies in Algorithms 3, 5, and 6 of Sergio Salazar, Abraham Duarte, Mauricio G. C.
Resende, and J. Manuel Colmenar, *Metaheuristic algorithms for the induced $p$-median problem with
upgrades* (`IpMU.tex`, `arXiv:2602.16170v1`;
`Papers/arxiv_2602_16170/README.md` `## Formalization Notes`, Notes 4–6):

1. **Algorithm 3 candidate domain (`README.md` Note 4, `IpMU.tex:483`)**:
   `exists_fin3_khLiteral_loops_on_singleton` constructs a strongly connected `Fin 3` complete
   digraph (`c1 > 0`, `c2 > 0`, `ω = 1`, `u = c2`, `B = 0`, `p = 2`) where `evalMedians {0} = 4`
   while `evalMedians {0, 1} = evalMedians {0, 2} = 100`. Minimizing over all `i ∈ V` rather than
   `i ∈ V \setminus S` causes `khStepLiteral` to transition `∅ ↦ {0}` and then re-select `0 ∈ {0}`
   indefinitely, stalling at cardinality `1 < 2`.
2. **Algorithm 5 optimization direction (`README.md` Note 5, `IpMU.tex:552`)**:
   `exists_fin3_localSearch_argmax_stops_at_non_localMin` constructs a strongly connected `Fin 3`
   complete digraph (`p = 1`, `B = 0`, `c1 = 1 > 0`, `c2 > 0`, `ω = 1`, `u = c2`) where
   `evalMedians {0} = 4`, `evalMedians {1} = 2 < 4`, and `evalMedians {2} = 10 > 4`. Literal
   `localSearchStepLiteral` (`\arg\max` over `swapNeighborhood`) selects `{2}`, fails `10 < 4`,
   and stalls at the non-local-minimum `{0}`, whereas repaired `localSearch` reaches a swap local
   minimum.
3. **Algorithm 6 empty incumbent and loop guard (`README.md` Note 6, `IpMU.tex:571, 574, 579`)**:
   - `exists_fin2_grasp_empty_init_stuck` exhibits a strongly connected `Fin 2` 2-cycle digraph
     (`p = 1`, `B = 0`, `c1 = 1 > 0`, `c2 = 5 > 0`, `u = c2`, `ω = 1`) where `evalMedians ∅ = 0`
     while every `1`-median set has objective `5 > 0`, leaving literal `graspUpdateLiteral` and
     `graspRunLiteral` stuck at `∅` (`card = 0 ≠ 1`).
   - `exists_fin2_graspLiteral_runs_one_iter_at_zero_maxIters` exhibits a strongly connected
     positive-weight `Fin 2` 2-cycle digraph (`p = 1`, `B = 2`, `c1 = 1 > 0`, `c2 = 1 > 0`,
     `u = 2 > 0`, `ω = 1 > 0`) with `evalMedians ∅ = 0` and `evalMedians {0} = -1`. At
     `maxIters = 0` and `maxItersWi = 0`, repaired `graspLoop` returns `none` (`0` iterations),
     whereas literal `graspRunLiteral` (`iters ≤ maxIters` from `iters = 0`) executes
     `maxIters + 1 = 1` iteration and returns `{0}`.

## Main declarations

- `Papers.arxiv_2602_16170.exists_fin3_khLiteral_loops_on_singleton`.
- `Papers.arxiv_2602_16170.exists_fin3_localSearch_argmax_stops_at_non_localMin`.
- `Papers.arxiv_2602_16170.exists_fin2_grasp_empty_init_stuck`.
- `Papers.arxiv_2602_16170.exists_fin2_graspLiteral_runs_one_iter_at_zero_maxIters`.

## Source correspondence

- `IpMU.tex` (`arXiv:2602.16170v1`):
  - Section 4.2, Algorithm 3 (`\label{alg:KH}`, Step 3, line 483):
    `exists_fin3_khLiteral_loops_on_singleton`.
  - Section 4.3.2, Algorithm 5 (`\label{alg:SWAP_LS}`, Step 6, line 552):
    `exists_fin3_localSearch_argmax_stops_at_non_localMin`.
  - Section 4.3.3, Algorithm 6 (`\label{alg:GRASP}`, Steps 1, 4, and 9, lines 571, 574, 579):
    `exists_fin2_grasp_empty_init_stuck`,
    `exists_fin2_graspLiteral_runs_one_iter_at_zero_maxIters`.

## Formalization notes

- **Note 4 — Algorithm 3 candidate domain (`IpMU.tex:483`)**: `s \gets \arg\min_{i \in V}
  \mathcal{F}(S \cup \{i\})` minimizes over `V` instead of `V \setminus S`, stalling at `{0}`
  when adding any second median strictly increases `\mathcal{F}`
  (`exists_fin3_khLiteral_loops_on_singleton`).
- **Note 5 — Algorithm 5 optimization direction (`IpMU.tex:552`)**: `S' \gets \arg\max_{S \in
  \Omega} \mathcal{F}(S)` selects the worst swap neighbor instead of the best, stalling at `{0}`
  despite the improving neighbor `{1}` (`exists_fin3_localSearch_argmax_stops_at_non_localMin`).
- **Note 6 — Algorithm 6 incumbent and iteration guard (`IpMU.tex:571, 574, 579`)**:
  `S^\star \gets \emptyset` gives `\mathcal{F}(S^\star) = 0`, blocking updates whenever
  `\mathcal{F}(S) \ge 0` (`exists_fin2_grasp_empty_init_stuck`), and `iters \le maxIters` starting
  from `iters = 0` executes `maxIters + 1` iterations instead of `maxIters`
  (`exists_fin2_graspLiteral_runs_one_iter_at_zero_maxIters`).
-/

@[expose] public section

namespace Papers.arxiv_2602_16170

section SharedEvalHelper

private lemma evalMedians_budget_zero {V : Type*} [Fintype V] [Quiver V]
    [∀ a b : V, Fintype (a ⟶ b)] {ω : V → ℝ} {u : Arc V → ℝ} {C1 C2 : V → V → ℝ}
    {FP : V → V → Finset (Arc V)} {S : Finset V} (hS : S.Nonempty) (hu : ∀ a, 0 ≤ u a) :
    evalMedians ω 0 u C1 C2 FP S = ∑ i : V, ω i * C2 i (serveMedian C1 C2 S i) := by
  have hr_sum : ∑ a : Arc V, relaxEdges V 0 u (edgeUpgradeWeight ω C1 C2 FP S) a = 0 := by
    rw [relaxEdges_sum_eq_min hu le_rfl]
    exact min_eq_left (Finset.sum_nonneg fun a _ ↦ hu a)
  have hr0 : ∀ a, relaxEdges V 0 u (edgeUpgradeWeight ω C1 C2 FP S) a = 0 := fun a ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      relaxEdges_nonneg hu le_rfl _ x).mp hr_sum a (Finset.mem_univ a)
  rw [evalMedians_of_nonempty ω 0 u C1 C2 FP hS, ipmuSolObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [hr0]

end SharedEvalHelper

section Fin3Witnesses

attribute [local instance] finThreeCompleteQuiver

/-- Finite arrow-type instance for `finThreeCompleteQuiver` on `Fin 3`. -/
local instance instFintypeFinThreeHeurWitnessHom (a b : Fin 3) : Fintype (a ⟶ b) :=
  inferInstanceAs (Fintype (PLift (a ≠ b)))

private theorem finThreeComplete_stronglyConnected : IsStronglyConnected (Fin 3) := fun j i ↦ by
  by_cases h : j = i
  · subst h; exact ⟨Quiver.Path.nil⟩
  · exact ⟨Quiver.Hom.toPath (⟨h⟩ : j ⟶ i)⟩

private lemma finThreeComplete_fastestPath_ne {c1 c2 : Arc (Fin 3) → ℝ}
    (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected (Fin 3))
    (htri : ∀ {u v w : Fin 3} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w),
      c1 ⟨u, w, ⟨huw⟩⟩ < c1 ⟨u, v, ⟨huv⟩⟩ + c1 ⟨v, w, ⟨hvw⟩⟩)
    {i j : Fin 3} (hne : i ≠ j) :
    fastestPath c1 c2 hc1 hsc i j = Quiver.Hom.toPath (⟨hne.symm⟩ : j ⟶ i) := by
  let p := fastestPath c1 c2 hc1 hsc i j
  have hlt3 : p.length < 3 := by
    simpa using Quiver.Path.length_lt_card_of_nodup_vertices (fastestPath_nodup hc1 hsc i j)
  have hne0 : p.length ≠ 0 := fun hp0 ↦ hne.symm (Quiver.Path.eq_of_length_zero p hp0)
  rcases (by omega : p.length = 1 ∨ p.length = 2) with hp1 | hp2
  · obtain ⟨c, f, q, hq0, hp_eq⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ p hp1
    have hci : c = i := Quiver.Path.eq_of_length_zero q hq0; subst hci
    obtain rfl : q = Quiver.Path.nil := Quiver.Path.eq_nil_of_length_zero q hq0
    obtain rfl : f = ⟨hne.symm⟩ := by cases f; rfl
    simpa [p, Quiver.Path.comp_nil] using hp_eq
  · obtain ⟨k, f₁, q₁, hq1, hp_eq⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ p hp2
    obtain ⟨c, f₂, q₂, hq0, hq_eq⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ q₁ hq1
    have hci : c = i := Quiver.Path.eq_of_length_zero q₂ hq0; subst hci
    obtain rfl : q₂ = Quiver.Path.nil := Quiver.Path.eq_nil_of_length_zero q₂ hq0
    simp only [Quiver.Path.comp_nil] at hq_eq
    have hp_rw : p = (Quiver.Hom.toPath f₁).comp (Quiver.Hom.toPath f₂) :=
      hp_eq.trans (by rw [hq_eq])
    have hle := fastestPath_time_le (c2 := c2) hc1 hsc
      (Quiver.Hom.toPath (⟨hne.symm⟩ : j ⟶ c))
    change p.addWeight (arcWeight c1) ≤
      (Quiver.Hom.toPath (⟨hne.symm⟩ : j ⟶ c)).addWeight (arcWeight c1) at hle
    rw [hp_rw, Quiver.Path.addWeight_comp] at hle
    have hjk : j ≠ k := f₁.down; have hkc : k ≠ c := f₂.down
    obtain rfl : f₁ = ⟨hjk⟩ := by cases f₁; rfl
    obtain rfl : f₂ = ⟨hkc⟩ := by cases f₂; rfl
    have hlt_w := htri hjk hkc hne.symm
    simp only [Quiver.Hom.toPath, Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil,
      zero_add, arcWeight_apply] at hle
    exact absurd hlt_w (not_lt_of_ge hle)

private lemma finThreeComplete_fastestTime_ne {c1 c2 : Arc (Fin 3) → ℝ}
    (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected (Fin 3))
    (htri : ∀ {u v w : Fin 3} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w),
      c1 ⟨u, w, ⟨huw⟩⟩ < c1 ⟨u, v, ⟨huv⟩⟩ + c1 ⟨v, w, ⟨hvw⟩⟩)
    {i j : Fin 3} (hne : i ≠ j) :
    fastestTime c1 c2 hc1 hsc i j = c1 ⟨j, i, ⟨hne.symm⟩⟩ := by
  rw [fastestTime_def, finThreeComplete_fastestPath_ne hc1 hsc htri hne]; simp [Quiver.Hom.toPath]

private lemma finThreeComplete_fastestCost_ne {c1 c2 : Arc (Fin 3) → ℝ}
    (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected (Fin 3))
    (htri : ∀ {u v w : Fin 3} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w),
      c1 ⟨u, w, ⟨huw⟩⟩ < c1 ⟨u, v, ⟨huv⟩⟩ + c1 ⟨v, w, ⟨hvw⟩⟩)
    {i j : Fin 3} (hne : i ≠ j) :
    fastestCost c1 c2 hc1 hsc i j = c2 ⟨j, i, ⟨hne.symm⟩⟩ := by
  rw [fastestCost_def, finThreeComplete_fastestPath_ne hc1 hsc htri hne]; simp [Quiver.Hom.toPath]

private lemma finThreeComplete_evalMedians_singleton {c1 c2 u : Arc (Fin 3) → ℝ}
    (hc1 : ∀ a, 0 ≤ c1 a) (hu : ∀ a, 0 ≤ u a) (hsc : IsStronglyConnected (Fin 3))
    (htri : ∀ {x y z : Fin 3} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
      c1 ⟨x, z, ⟨hxz⟩⟩ < c1 ⟨x, y, ⟨hxy⟩⟩ + c1 ⟨y, z, ⟨hyz⟩⟩)
    (m : Fin 3) :
    evalMedians (fun _ ↦ 1) 0 u (fastestTime c1 c2 hc1 hsc) (fastestCost c1 c2 hc1 hsc)
      (fastestArcs c1 c2 hc1 hsc) ({m} : Finset (Fin 3)) =
      ∑ i : Fin 3, if h : i = m then 0 else c2 ⟨m, i, ⟨fun heq ↦ h heq.symm⟩⟩ := by
  rw [evalMedians_budget_zero (Finset.singleton_nonempty m) hu]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [serveMedian_singleton, one_mul]
  split_ifs with h
  · rw [h, fastestCost_self hc1 hsc m]
  · exact finThreeComplete_fastestCost_ne hc1 hsc htri h

/-- **Algorithm 3 candidate-domain counterexample (`README.md` Note 4, literal `argmin` over
`V`)**: on the strongly connected `Fin 3` complete quiver with `B = 0`, `p = 2`, `ω = 1`, `u = c2`,
`c1(1 → 2) = c1(2 → 1) = 1` and `c1 = 10` elsewhere, `c2(0 → 1) = c2(0 → 2) = 2` and `c2 = 100`
elsewhere:
- `evalMedians {0} = 4`, whereas `evalMedians {1} = evalMedians {2} = 200` and
  `evalMedians {0, 1} = evalMedians {0, 2} = 100`;
- step 1 from `∅` picks `0`, and subsequent steps re-pick `0 ∈ {0}`, stalling at `{0}` with
  cardinality `1 < 2`. -/
theorem exists_fin3_khLiteral_loops_on_singleton :
    ∃ (c1 c2 u : Arc (Fin 3) → ℝ) (ω : Fin 3 → ℝ)
      (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected (Fin 3)),
      (let C1 := fastestTime c1 c2 hc1 hsc
       let C2 := fastestCost c1 c2 hc1 hsc
       let FP := fastestArcs c1 c2 hc1 hsc
       let f := evalMedians ω 0 u C1 C2 FP
       (∀ a, 0 < c1 a) ∧ (∀ a, 0 < c2 a) ∧ (∀ i, ω i = 1) ∧ (∀ a, u a = c2 a) ∧
       f ({0} : Finset (Fin 3)) = 4 ∧
       f ({0, 1} : Finset (Fin 3)) = 100 ∧
       f ({0, 2} : Finset (Fin 3)) = 100 ∧
       khStepLiteral (Fin 3) f ∅ = ({0} : Finset (Fin 3)) ∧
       khStepLiteral (Fin 3) f ({0} : Finset (Fin 3)) = ({0} : Finset (Fin 3)) ∧
       (∀ k : ℕ, (khStepLiteral (Fin 3) f)^[k] ({0} : Finset (Fin 3)) = ({0} : Finset (Fin 3))) ∧
       ((khStepLiteral (Fin 3) f)^[2] ∅).card < 2) := by
  let c1 : Arc (Fin 3) → ℝ := fun a ↦
    if (a.1 = 1 ∧ a.2.1 = 2) ∨ (a.1 = 2 ∧ a.2.1 = 1) then 1 else 10
  let c2 : Arc (Fin 3) → ℝ := fun a ↦ if a.1 = 0 then 2 else 100
  have hc1_pos : ∀ a, 0 < c1 a := fun a ↦ by dsimp [c1]; split_ifs <;> norm_num
  have hc1 : ∀ a, 0 ≤ c1 a := fun a ↦ (hc1_pos a).le
  have hc2_pos : ∀ a, 0 < c2 a := fun a ↦ by dsimp [c2]; split_ifs <;> norm_num
  have hu : ∀ a, 0 ≤ c2 a := fun a ↦ (hc2_pos a).le
  let hsc : IsStronglyConnected (Fin 3) := finThreeComplete_stronglyConnected
  have htri : ∀ {x y z : Fin 3} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
      c1 ⟨x, z, ⟨hxz⟩⟩ < c1 ⟨x, y, ⟨hxy⟩⟩ + c1 ⟨y, z, ⟨hyz⟩⟩ := by
    intro x y z hxy hyz hxz
    fin_cases x <;> fin_cases y <;> fin_cases z <;> first | contradiction | (dsimp [c1]; norm_num)
  refine ⟨c1, c2, c2, fun _ ↦ 1, hc1, hsc, hc1_pos, hc2_pos, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  let C1 := fastestTime c1 c2 hc1 hsc
  let C2 := fastestCost c1 c2 hc1 hsc
  let f := evalMedians (fun _ ↦ 1) 0 c2 C1 C2 (fastestArcs c1 c2 hc1 hsc)
  change f {0} = 4 ∧ f {0, 1} = 100 ∧ f {0, 2} = 100 ∧ _
  have hC1_ne : ∀ {i j : Fin 3} (hij : i ≠ j), C1 i j = c1 ⟨j, i, ⟨hij.symm⟩⟩ :=
    fun hij ↦ finThreeComplete_fastestTime_ne hc1 hsc htri hij
  have hC2_ne : ∀ {i j : Fin 3} (hij : i ≠ j), C2 i j = c2 ⟨j, i, ⟨hij.symm⟩⟩ :=
    fun hij ↦ finThreeComplete_fastestCost_ne hc1 hsc htri hij
  have hf0 : f {0} = 4 := by
    rw [show f {0} = _ from finThreeComplete_evalMedians_singleton hc1 hu hsc htri 0,
      Fin.sum_univ_three]; norm_num [c2]
  have hf1 : f {1} = 200 := by
    rw [show f {1} = _ from finThreeComplete_evalMedians_singleton hc1 hu hsc htri 1,
      Fin.sum_univ_three]; norm_num [c2]
  have hf2 : f {2} = 200 := by
    rw [show f {2} = _ from finThreeComplete_evalMedians_singleton hc1 hu hsc htri 2,
      Fin.sum_univ_three]; norm_num [c2]
  have hf01 : f {0, 1} = 100 := by
    have hs0 : serveMedian C1 C2 ({0, 1} : Finset (Fin 3)) 0 = 0 :=
      serveMedian_eq_of_unique_time_min C1 C2 (by simp) fun s _ hs0 ↦ by
        rw [show C1 0 0 = 0 from fastestTime_self hc1 hsc 0, hC1_ne hs0.symm]; exact hc1_pos _
    have hs1 : serveMedian C1 C2 ({0, 1} : Finset (Fin 3)) 1 = 1 :=
      serveMedian_eq_of_unique_time_min C1 C2 (by simp) fun s _ hs1 ↦ by
        rw [show C1 1 1 = 0 from fastestTime_self hc1 hsc 1, hC1_ne hs1.symm]; exact hc1_pos _
    have hs2 : serveMedian C1 C2 ({0, 1} : Finset (Fin 3)) 2 = 1 := by
      refine serveMedian_eq_of_unique_time_min C1 C2 (by simp) fun s hs hs1 ↦ ?_
      obtain rfl : s = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs; exact hs.resolve_right hs1
      rw [hC1_ne (by decide : (2 : Fin 3) ≠ 1), hC1_ne (by decide : (2 : Fin 3) ≠ 0)]; norm_num [c1]
    rw [show f {0, 1} = _ from evalMedians_budget_zero (by simp) hu, Fin.sum_univ_three,
      hs0, hs1, hs2, one_mul, one_mul, one_mul, show C2 0 0 = 0 from fastestCost_self hc1 hsc 0,
      show C2 1 1 = 0 from fastestCost_self hc1 hsc 1, hC2_ne (by decide : (2 : Fin 3) ≠ 1)]
    norm_num [c2]
  have hf02 : f {0, 2} = 100 := by
    have hs0 : serveMedian C1 C2 ({0, 2} : Finset (Fin 3)) 0 = 0 :=
      serveMedian_eq_of_unique_time_min C1 C2 (by simp) fun s _ hs0 ↦ by
        rw [show C1 0 0 = 0 from fastestTime_self hc1 hsc 0, hC1_ne hs0.symm]; exact hc1_pos _
    have hs2 : serveMedian C1 C2 ({0, 2} : Finset (Fin 3)) 2 = 2 :=
      serveMedian_eq_of_unique_time_min C1 C2 (by simp) fun s _ hs2 ↦ by
        rw [show C1 2 2 = 0 from fastestTime_self hc1 hsc 2, hC1_ne hs2.symm]; exact hc1_pos _
    have hs1 : serveMedian C1 C2 ({0, 2} : Finset (Fin 3)) 1 = 2 := by
      refine serveMedian_eq_of_unique_time_min C1 C2 (by simp) fun s hs hs2 ↦ ?_
      obtain rfl : s = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs; exact hs.resolve_right hs2
      rw [hC1_ne (by decide : (1 : Fin 3) ≠ 2), hC1_ne (by decide : (1 : Fin 3) ≠ 0)]; norm_num [c1]
    rw [show f {0, 2} = _ from evalMedians_budget_zero (by simp) hu, Fin.sum_univ_three,
      hs0, hs1, hs2, one_mul, one_mul, one_mul, show C2 0 0 = 0 from fastestCost_self hc1 hsc 0,
      show C2 2 2 = 0 from fastestCost_self hc1 hsc 2, hC2_ne (by decide : (1 : Fin 3) ≠ 2)]
    norm_num [c2]
  have hstep_empty : khStepLiteral (Fin 3) f ∅ = ({0} : Finset (Fin 3)) := by
    obtain ⟨s, hstep, hmin⟩ := exists_khStepLiteral_choice f ∅ ⟨0, Finset.mem_univ 0⟩
    have hs0 : s = 0 := by
      fin_cases s
      · rfl
      · have hle := hmin 0; change f {1} ≤ f {0} at hle; rw [hf1, hf0] at hle; norm_num at hle
      · have hle := hmin 0; change f {2} ≤ f {0} at hle; rw [hf2, hf0] at hle; norm_num at hle
    rw [hstep, hs0]; rfl
  have hstep_single : khStepLiteral (Fin 3) f ({0} : Finset (Fin 3)) = ({0} : Finset (Fin 3)) := by
    obtain ⟨s, hstep, hmin⟩ :=
      exists_khStepLiteral_choice f ({0} : Finset (Fin 3)) ⟨0, Finset.mem_univ 0⟩
    have hs0 : s = 0 := by
      fin_cases s
      · rfl
      · have hle := hmin 0
        rw [show insert ((fun i ↦ i) ⟨1, by decide⟩) ({0} : Finset (Fin 3)) = {0, 1} by decide,
          show insert (0 : Fin 3) ({0} : Finset (Fin 3)) = {0} by decide, hf01, hf0] at hle
        norm_num at hle
      · have hle := hmin 0
        rw [show insert ((fun i ↦ i) ⟨2, by decide⟩) ({0} : Finset (Fin 3)) = {0, 2} by decide,
          show insert (0 : Fin 3) ({0} : Finset (Fin 3)) = {0} by decide, hf02, hf0] at hle
        norm_num at hle
    rw [hstep, hs0]; decide
  have hcard2 : ((khStepLiteral (Fin 3) f)^[2] ∅).card < 2 := by
    rw [Function.iterate_succ_apply, Function.iterate_one, hstep_empty, hstep_single]; decide
  exact ⟨hf0, hf01, hf02, hstep_empty, hstep_single,
    fun k ↦ Function.IsFixedPt.iterate hstep_single k, hcard2⟩

/-- **Algorithm 5 selection-direction counterexample (`README.md` Note 5, literal `argmax` over
`Ω`)**: on the strongly connected `Fin 3` complete quiver with `p = 1`, `B = 0`, `c1 = 1`, `ω = 1`,
`u = c2`, `c2(0 → *) = 2`, `c2(1 → *) = 1`, `c2(2 → *) = 5`:
- `evalMedians {0} = 4`, `evalMedians {1} = 2 < 4`, and `evalMedians {2} = 10 > 4`;
- `{0}` is not a swap local minimum, yet literal `localSearchStepLiteral` picks `{2}`, fails
  `10 < 4`, and stalls at `{0}`, whereas repaired `localSearch` reaches a swap local minimum. -/
theorem exists_fin3_localSearch_argmax_stops_at_non_localMin :
    ∃ (c1 c2 u : Arc (Fin 3) → ℝ) (ω : Fin 3 → ℝ)
      (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected (Fin 3)),
      (let C1 := fastestTime c1 c2 hc1 hsc
       let C2 := fastestCost c1 c2 hc1 hsc
       let FP := fastestArcs c1 c2 hc1 hsc
       let f := evalMedians ω 0 u C1 C2 FP
       (∀ a, 0 < c1 a) ∧ (∀ a, 0 < c2 a) ∧ (∀ i, ω i = 1) ∧ (∀ a, u a = c2 a) ∧
       f ({0} : Finset (Fin 3)) = 4 ∧
       f ({1} : Finset (Fin 3)) = 2 ∧
       f ({2} : Finset (Fin 3)) = 10 ∧
       ¬ IsSwapLocalMinimum f 1 ({0} : Finset (Fin 3)) ∧
       localSearchStepLiteral (Fin 3) f 1 ({0} : Finset (Fin 3)) = ({0} : Finset (Fin 3)) ∧
       (∀ k : ℕ, (localSearchStepLiteral (Fin 3) f 1)^[k] ({0} : Finset (Fin 3)) =
         ({0} : Finset (Fin 3))) ∧
       IsSwapLocalMinimum f 1 (localSearch (Fin 3) f 1 ({0} : Finset (Fin 3)))) := by
  let c1 : Arc (Fin 3) → ℝ := fun _ ↦ 1
  let c2 : Arc (Fin 3) → ℝ := fun a ↦ if a.1 = 0 then 2 else if a.1 = 1 then 1 else 5
  have hc1 : ∀ a, 0 ≤ c1 a := fun _ ↦ zero_le_one
  have hc2_pos : ∀ a, 0 < c2 a := fun a ↦ by dsimp [c2]; split_ifs <;> norm_num
  have hu : ∀ a, 0 ≤ c2 a := fun a ↦ (hc2_pos a).le
  let hsc : IsStronglyConnected (Fin 3) := finThreeComplete_stronglyConnected
  have htri : ∀ {x y z : Fin 3} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
      c1 ⟨x, z, ⟨hxz⟩⟩ < c1 ⟨x, y, ⟨hxy⟩⟩ + c1 ⟨y, z, ⟨hyz⟩⟩ := by
    intro x y z _ _ _
    dsimp [c1]; norm_num
  refine ⟨c1, c2, c2, fun _ ↦ 1, hc1, hsc, fun _ ↦ zero_lt_one, hc2_pos, fun _ ↦ rfl,
    fun _ ↦ rfl, ?_⟩
  let f := evalMedians (fun _ ↦ 1) 0 c2 (fastestTime c1 c2 hc1 hsc)
    (fastestCost c1 c2 hc1 hsc) (fastestArcs c1 c2 hc1 hsc)
  change f {0} = 4 ∧ f {1} = 2 ∧ f {2} = 10 ∧ _
  have hf0 : f {0} = 4 := by
    rw [show f {0} = _ from finThreeComplete_evalMedians_singleton hc1 hu hsc htri 0,
      Fin.sum_univ_three]; norm_num [c2]
  have hf1 : f {1} = 2 := by
    rw [show f {1} = _ from finThreeComplete_evalMedians_singleton hc1 hu hsc htri 1,
      Fin.sum_univ_three]; norm_num [c2]
  have hf2 : f {2} = 10 := by
    rw [show f {2} = _ from finThreeComplete_evalMedians_singleton hc1 hu hsc htri 2,
      Fin.sum_univ_three]; norm_num [c2]
  have hmem1 : ({1} : Finset (Fin 3)) ∈ swapNeighborhood (Fin 3) 1 ({0} : Finset (Fin 3)) :=
    mem_swapNeighborhood_iff.mpr ⟨by decide, by
      rw [medianHammingDist_eq_card_sdiff (by decide)]; decide⟩
  have hmem2 : ({2} : Finset (Fin 3)) ∈ swapNeighborhood (Fin 3) 1 ({0} : Finset (Fin 3)) :=
    mem_swapNeighborhood_iff.mpr ⟨by decide, by
      rw [medianHammingDist_eq_card_sdiff (by decide)]; decide⟩
  have hnot_loc : ¬ IsSwapLocalMinimum f 1 ({0} : Finset (Fin 3)) := fun hmin ↦ by
    have hle := hmin {1} hmem1; rw [hf0, hf1] at hle; norm_num at hle
  have hstep : localSearchStepLiteral (Fin 3) f 1 ({0} : Finset (Fin 3)) =
      ({0} : Finset (Fin 3)) :=
    localSearchStepLiteral_eq_self_of_exists_max_ge hmem2 (by rw [hf0, hf2]; norm_num)
  exact ⟨hf0, hf1, hf2, hnot_loc, hstep, fun k ↦ Function.IsFixedPt.iterate hstep k,
    localSearch_isSwapLocalMinimum f (by decide)⟩

end Fin3Witnesses

section Fin2Witnesses

attribute [local instance] Quiver.finTwoCycleQuiver

/-- Finite arrow-type instance for `Quiver.finTwoCycleQuiver` on `Fin 2`. -/
local instance instFintypeFinTwoHeurWitnessHom (a b : Fin 2) : Fintype (a ⟶ b) :=
  if h : a ≠ b then ⟨{⟨h⟩}, fun ⟨_⟩ ↦ by simp⟩ else ⟨∅, fun x ↦ absurd x.down h⟩

private theorem finTwoCycle_stronglyConnected : IsStronglyConnected (Fin 2) := fun j i ↦ by
  fin_cases j <;> fin_cases i
  · exact ⟨Quiver.Path.nil⟩
  · exact ⟨Quiver.Hom.toPath (⟨by decide⟩ : (0 : Fin 2) ⟶ 1)⟩
  · exact ⟨Quiver.Hom.toPath (⟨by decide⟩ : (1 : Fin 2) ⟶ 0)⟩
  · exact ⟨Quiver.Path.nil⟩

private lemma finTwoCycle_fastestPath_ne {c1 c2 : Arc (Fin 2) → ℝ} (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected (Fin 2)) {i j : Fin 2} (hne : i ≠ j) :
    fastestPath c1 c2 hc1 hsc i j = Quiver.Hom.toPath (⟨hne.symm⟩ : j ⟶ i) := by
  have hlt : (fastestPath c1 c2 hc1 hsc i j).length < 2 := by
    simpa using Quiver.Path.length_lt_card_of_nodup_vertices (fastestPath_nodup hc1 hsc i j)
  have hne0 : (fastestPath c1 c2 hc1 hsc i j).length ≠ 0 := fun hp0 ↦
    hne.symm (Quiver.Path.eq_of_length_zero _ hp0)
  have hp1 : (fastestPath c1 c2 hc1 hsc i j).length = 1 := by omega
  obtain ⟨c, f, q, hq0, hp_eq⟩ :=
    Quiver.Path.eq_toPath_comp_of_length_eq_succ (fastestPath c1 c2 hc1 hsc i j) hp1
  have hci : c = i := Quiver.Path.eq_of_length_zero q hq0; subst hci
  obtain rfl : q = Quiver.Path.nil := Quiver.Path.eq_nil_of_length_zero q hq0
  obtain rfl : f = ⟨hne.symm⟩ := by cases f; rfl
  simpa [Quiver.Path.comp_nil] using hp_eq

private lemma finTwoCycle_fastestCost_ne {c1 c2 : Arc (Fin 2) → ℝ} (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected (Fin 2)) {i j : Fin 2} (hne : i ≠ j) :
    fastestCost c1 c2 hc1 hsc i j = c2 ⟨j, i, ⟨hne.symm⟩⟩ := by
  rw [fastestCost_def, finTwoCycle_fastestPath_ne hc1 hsc hne]; simp [Quiver.Hom.toPath]

private lemma finTwoCycle_fastestArcs_ne {c1 c2 : Arc (Fin 2) → ℝ} (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected (Fin 2)) {i j : Fin 2} (hne : i ≠ j) :
    fastestArcs c1 c2 hc1 hsc i j = {⟨j, i, ⟨hne.symm⟩⟩} := by
  rw [fastestArcs_def, finTwoCycle_fastestPath_ne hc1 hsc hne]
  simp [Quiver.Hom.toPath, pathArcFinset_def]

private lemma sum_arc_finTwo (g : Arc (Fin 2) → ℝ) :
    ∑ a : Arc (Fin 2), g a = g ⟨0, 1, ⟨by decide⟩⟩ + g ⟨1, 0, ⟨by decide⟩⟩ := by
  have hinner : ∀ s t : Fin 2, (∑ e : s ⟶ t, g ⟨s, t, e⟩) =
      if h : s ≠ t then g ⟨s, t, ⟨h⟩⟩ else 0 := fun s t ↦ by
    split_ifs with h
    · exact Fintype.sum_eq_single (α := s ⟶ t) (f := fun e ↦ g ⟨s, t, e⟩) ⟨h⟩
        fun e he ↦ absurd (by cases e; rfl) he
    · exact Finset.sum_eq_zero fun e _ ↦ absurd e.down h
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma, hinner]
  rw [Fin.sum_univ_two]
  simp only [Fin.sum_univ_two]
  simp

/-- **Algorithm 6 empty-incumbent counterexample (`README.md` Note 6, literal `∅`
initialization)**: on the strongly connected `Fin 2` 2-cycle quiver with `p = 1`, `B = 0`,
`c1 = 1`, `c2 = 5`, `u = c2`, `ω = 1`, `evalMedians ∅ = 0 ≤ evalMedians S` for all `S`, every
`1`-median set has value `5 > 0`, and literal `graspUpdateLiteral` / `graspRunLiteral` remain
stuck at `∅` (card `0 ≠ 1`). -/
theorem exists_fin2_grasp_empty_init_stuck :
    ∃ (c1 c2 u : Arc (Fin 2) → ℝ) (ω : Fin 2 → ℝ)
      (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected (Fin 2)),
      (let C1 := fastestTime c1 c2 hc1 hsc
       let C2 := fastestCost c1 c2 hc1 hsc
       let FP := fastestArcs c1 c2 hc1 hsc
       let f := evalMedians ω 0 u C1 C2 FP
       (∀ a, 0 < c1 a) ∧ (∀ a, 0 < c2 a) ∧ (∀ i, ω i = 1) ∧ (∀ a, u a = c2 a) ∧
       f ∅ = 0 ∧
       (∀ S : Finset (Fin 2), f ∅ ≤ f S) ∧
       (∀ S : Finset (Fin 2), S.card = 1 → f S = 5 ∧ 0 < f S) ∧
       (∀ S : Finset (Fin 2), graspUpdateLiteral f ∅ S = ∅) ∧
       (∀ (maxIters maxItersWi : ℕ) (builds : ℕ → Finset (Fin 2)),
         graspRunLiteral (Fin 2) f 1 maxIters maxItersWi builds = ∅ ∧
         (graspRunLiteral (Fin 2) f 1 maxIters maxItersWi builds).card ≠ 1)) := by
  let c1 : Arc (Fin 2) → ℝ := fun _ ↦ 1
  let c2 : Arc (Fin 2) → ℝ := fun _ ↦ 5
  have hc1 : ∀ a, 0 ≤ c1 a := fun _ ↦ zero_le_one
  have hc2_pos : ∀ a, 0 < c2 a := fun _ ↦ by norm_num [c2]
  have hu : ∀ a, 0 ≤ c2 a := fun a ↦ (hc2_pos a).le
  let hsc : IsStronglyConnected (Fin 2) := finTwoCycle_stronglyConnected
  refine ⟨c1, c2, c2, fun _ ↦ 1, hc1, hsc, fun _ ↦ zero_lt_one, hc2_pos, fun _ ↦ rfl,
    fun _ ↦ rfl, ?_⟩
  let C2 := fastestCost c1 c2 hc1 hsc
  let f := evalMedians (fun _ ↦ 1) 0 c2 (fastestTime c1 c2 hc1 hsc) C2 (fastestArcs c1 c2 hc1 hsc)
  change f ∅ = 0 ∧ _
  have hnonneg : ∀ S : Finset (Fin 2), 0 ≤ f S := fun S ↦
    evalMedians_nonneg (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
      (fastestCost_eq_sum_fastestArcs hc1 hsc)
  have hcard1 : ∀ S : Finset (Fin 2), S.card = 1 → f S = 5 ∧ 0 < f S := by
    intro S hS
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hS
    have hval : f {m} = 5 := by
      dsimp only [f]
      rw [evalMedians_budget_zero (Finset.singleton_nonempty m) hu, Fin.sum_univ_two]
      rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1) with rfl | rfl
      · rw [serveMedian_singleton, serveMedian_singleton, one_mul, one_mul,
          show C2 0 0 = 0 from fastestCost_self hc1 hsc 0,
          show C2 1 0 = c2 ⟨0, 1, ⟨by decide⟩⟩ from
            finTwoCycle_fastestCost_ne hc1 hsc (by decide : (1 : Fin 2) ≠ 0)]
        norm_num [c2]
      · rw [serveMedian_singleton, serveMedian_singleton, one_mul, one_mul,
          show C2 1 1 = 0 from fastestCost_self hc1 hsc 1,
          show C2 0 1 = c2 ⟨1, 0, ⟨by decide⟩⟩ from
            finTwoCycle_fastestCost_ne hc1 hsc (by decide : (0 : Fin 2) ≠ 1)]
        norm_num [c2]
    exact ⟨hval, by linarith⟩
  have hempty_le : ∀ S : Finset (Fin 2), f ∅ ≤ f S := fun S ↦ by
    rw [show f ∅ = 0 from evalMedians_empty _ _ _ _ _ _]; exact hnonneg S
  refine ⟨evalMedians_empty _ _ _ _ _ _, hempty_le, hcard1,
    fun S ↦ graspUpdateLiteral_empty_of_le (hempty_le S), fun maxIters maxItersWi builds ↦ ?_⟩
  have heq := graspRunLiteral_eq_empty_of_empty_le hempty_le 1 maxIters maxItersWi builds
  refine ⟨heq, ?_⟩
  rw [heq]; decide

/-- **Algorithm 6 iteration-guard counterexample (`README.md` Note 6, `iters ≤ maxIters`
starting from `iters = 0`)**: on the strongly connected `Fin 2` 2-cycle quiver with `p = 1`,
`B = 2`, `c1 = 1 > 0`, `c2 = 1 > 0`, `u = 2 > 0`, and `ω = 1 > 0`, we have `f ∅ = 0` and
`f {0} = -1`. When `maxIters = 0` and `maxItersWi = 0`, repaired
`graspLoop (Fin 2) f 1 0 0 builds = none` and `graspRun (Fin 2) f 1 0 0 builds = ∅` (`0`
iterations), whereas literal `graspRunLiteral (Fin 2) f 1 0 0 (fun _ ↦ {0}) = {0}` (executing
`maxIters + 1 = 1` iteration). -/
theorem exists_fin2_graspLiteral_runs_one_iter_at_zero_maxIters :
    ∃ (c1 c2 u : Arc (Fin 2) → ℝ) (ω : Fin 2 → ℝ)
      (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected (Fin 2)),
      (let C1 := fastestTime c1 c2 hc1 hsc
       let C2 := fastestCost c1 c2 hc1 hsc
       let FP := fastestArcs c1 c2 hc1 hsc
       let f := evalMedians ω 2 u C1 C2 FP
       (∀ a, 0 < c1 a) ∧ (∀ a, 0 < c2 a) ∧ (∀ a, 0 < u a) ∧ (∀ i, 0 < ω i) ∧
       f ∅ = 0 ∧
       f ({0} : Finset (Fin 2)) = -1 ∧
       (∀ builds : ℕ → Finset (Fin 2),
         graspLoop (Fin 2) f 1 0 0 builds = none ∧
         graspRun (Fin 2) f 1 0 0 builds = ∅) ∧
       graspRunLiteral (Fin 2) f 1 0 0 (fun _ ↦ ({0} : Finset (Fin 2))) =
         ({0} : Finset (Fin 2)) ∧
       (graspRunLiteral (Fin 2) f 1 0 0 (fun _ ↦ ({0} : Finset (Fin 2)))).card = 1) := by
  let c1 : Arc (Fin 2) → ℝ := fun _ ↦ 1
  let c2 : Arc (Fin 2) → ℝ := fun _ ↦ 1
  let u : Arc (Fin 2) → ℝ := fun _ ↦ 2
  let ω : Fin 2 → ℝ := fun _ ↦ 1
  have hc1 : ∀ a, 0 ≤ c1 a := fun _ ↦ zero_le_one
  have hu : ∀ a, 0 ≤ u a := fun _ ↦ by norm_num [u]
  let hsc : IsStronglyConnected (Fin 2) := finTwoCycle_stronglyConnected
  refine ⟨c1, c2, u, ω, hc1, hsc, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun _ ↦ by norm_num [u], fun _ ↦ zero_lt_one, ?_⟩
  let C1 := fastestTime c1 c2 hc1 hsc
  let C2 := fastestCost c1 c2 hc1 hsc
  let FP := fastestArcs c1 c2 hc1 hsc
  let f := evalMedians ω 2 u C1 C2 FP
  change f ∅ = 0 ∧ f {0} = -1 ∧ _
  have hf_singleton : ∀ m : Fin 2, f {m} = -1 := by
    intro m
    let k : Fin 2 := if m = 0 then 1 else 0
    have hkm : k ≠ m := by fin_cases m <;> decide
    classical
    let a₀ : Arc (Fin 2) := ⟨m, k, ⟨hkm.symm⟩⟩
    have hw : ∀ a : Arc (Fin 2), edgeUpgradeWeight ω C1 C2 FP {m} a = if a = a₀ then 1 else 0 := by
      intro a
      rw [edgeUpgradeWeight_def]
      have hfilter : servedClients C1 C2 FP {m} a = if a = a₀ then {k} else ∅ := by
        ext i
        rw [mem_servedClients_iff, serveMedian_singleton]
        have hi_cases : i = m ∨ i = k := by fin_cases m <;> fin_cases i <;> simp [k]
        dsimp only [FP]
        rcases hi_cases with rfl | rfl
        · rw [fastestArcs_self hc1 hsc i]
          split_ifs
          · simp [hkm.symm]
          · simp
        · rw [finTwoCycle_fastestArcs_ne hc1 hsc hkm]
          split_ifs with ha <;> simp [ha, a₀]
      rw [hfilter]
      split_ifs <;> simp [ω]
    let wTilde := edgeUpgradeWeight ω C1 C2 FP {m}
    let r := relaxEdges (Fin 2) 2 u wTilde
    let b' : Arc (Fin 2) → ℝ := fun a ↦ if a = a₀ then 2 else 0
    have hb'_box : ∀ a, 0 ≤ b' a ∧ b' a ≤ u a := fun a ↦ by dsimp [b', u]; split_ifs <;> norm_num
    have hb'_sum : ∑ a : Arc (Fin 2), b' a ≤ 2 := by
      rw [sum_arc_finTwo]
      rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1) with rfl | rfl <;> simp [b', a₀, k]
    have hopt := relaxEdges_optimal (edgeUpgradeWeight_nonneg (fun _ ↦ zero_le_one) C1 C2 FP {m})
      hu (by norm_num) hb'_box hb'_sum
    have hsum_b' : ∑ a : Arc (Fin 2), wTilde a * b' a = 2 := by
      rw [sum_arc_finTwo]
      rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1) with rfl | rfl <;>
        simp [wTilde, hw, b', a₀, k]
    have hsum_r : ∑ a : Arc (Fin 2), wTilde a * r a = r a₀ := by
      rw [sum_arc_finTwo]
      rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1) with rfl | rfl <;> simp [wTilde, hw, a₀, k]
    have hr_le : r a₀ ≤ 2 := relaxEdges_le_cap 2 u wTilde a₀
    have hr_eq : r a₀ = 2 := by linarith
    have hbase : baseServCost ω C1 C2 {m} = 1 := by
      rw [baseServCost_def, Fin.sum_univ_two]
      simp only [serveMedian_singleton, ω, one_mul]
      rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1) with rfl | rfl <;> dsimp only [C2]
      · rw [fastestCost_self hc1 hsc 0,
          finTwoCycle_fastestCost_ne hc1 hsc (by decide : (1 : Fin 2) ≠ 0)]
        norm_num [c2]
      · rw [finTwoCycle_fastestCost_ne hc1 hsc (by decide : (0 : Fin 2) ≠ 1),
          fastestCost_self hc1 hsc 1]
        norm_num [c2]
    dsimp only [f]
    rw [evalMedians_eq_sub_relaxEdges ω 2 u C1 C2 FP (Finset.singleton_nonempty m), hbase]
    change 1 - ∑ a : Arc (Fin 2), wTilde a * r a = -1
    rw [hsum_r, hr_eq]
    norm_num
  have hloc : IsSwapLocalMinimum f 1 ({0} : Finset (Fin 2)) := by
    rw [isSwapLocalMinimum_iff]
    intro T hT
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp (card_of_mem_swapNeighborhood hT)
    rw [hf_singleton 0, hf_singleton m]
  have hbest : bestImprovingSwap (Fin 2) f 1 ({0} : Finset (Fin 2)) = ({0} : Finset (Fin 2)) :=
    bestImprovingSwap_eq_self_of_isSwapLocalMinimum hloc
  have hls : localSearch (Fin 2) f 1 ({0} : Finset (Fin 2)) = ({0} : Finset (Fin 2)) := by
    rw [localSearch_def]; exact Function.IsFixedPt.iterate hbest _
  have hf0_lt : f ({0} : Finset (Fin 2)) < f ∅ := by
    rw [hf_singleton 0, show f ∅ = 0 from evalMedians_empty _ _ _ _ _ _]
    norm_num
  have hlit : graspRunLiteral (Fin 2) f 1 0 0 (fun _ ↦ ({0} : Finset (Fin 2))) =
      ({0} : Finset (Fin 2)) := by
    classical
    rw [graspRunLiteral_def, graspRunLiteralState_succ, graspRunLiteralState_zero]
    simp [graspUpdateLiteral_def, hls, hf0_lt]
  refine ⟨evalMedians_empty _ _ _ _ _ _, hf_singleton 0,
    fun builds ↦ ⟨graspLoop_zero_left (Fin 2) f 1 0 builds, by simp [graspRun_def]⟩, hlit, ?_⟩
  rw [hlit]; decide

end Fin2Witnesses

end Papers.arxiv_2602_16170
