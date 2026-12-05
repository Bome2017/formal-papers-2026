module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Suguira, Kam-Fung Cheung, Michael
   G. H. Bell, Hitomi Nakanishi, Fumitaka Kurauchi, Supun Perera, Yogi Vidyattama, "Urban
   transit network design using spanning tree: A case study of Canberra transit network",
   arXiv:2604.15754, https://arxiv.org/abs/2604.15754. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# TND-STA Optimization Model, Subtour Elimination, Bell Entropy, and MST/MDST (`arXiv:2604.15754`)

Formalizes Section 2.1 (Eq. 1–11) and Section 3.2 (Eq. 16–17) of Suguira et al.
(`arXiv:2604.15754`, `spt_tabu_search.tex` lines 196–263, 525–545):

1. **TND-STA formulation (`eq:tnd_sta_obj`–`eq:tnd_sta_binary_y`)**: `tndStaObj`,
   `TndStaFeasible` on undirected links `E ⊆ Sym2 V`, and `link_flow_nonneg_of_tndStaFeasible`.
2. **Travel distance budget (`eq:tnd_sta_travel_time_budget`)**:
   `travel_budget_eq_tndStaObj_of_unique_path` (unique active path per OD pair),
   `not_budget_eq_of_multi_path` (failure with `≥ 2` active paths), and
   `exists_tndStaFeasible_fin3` (joint non-vacuity on `Fin 3`).
3. **Subtour elimination (`eq:tnd_sta_num_links`, `eq:tnd_sta_no_cycles`)**:
   `subtour_elimination_iff_isAcyclic`, `subtour_elimination_and_card_iff_isTree`,
   `spanningTree_subtour_elimination`, and `ordered_subtour_double_count_counterexample`.
4. **Bell's entropy model (`eq:bell_entropy_maximization`)**: `bellLogSumExp`, `bellEntropyObj`,
   `bellEntropyObj_eq_neg_mul_tndStaObj_of_unique_path`, `neg_div_bellLogSumExp_bounds`, and
   zero-temperature limits `tendsto_neg_div_bellLogSumExp_atTop` /
   `tendsto_neg_div_bellEntropyObj_atTop`.
5. **MST and MDST via Kruskal (`eq:minimum_distance_spanning_tree`,
   `eq:maximum_demand_spanning_tree`)**: `mst_kruskal_optimal`, `mdst_kruskal_optimal`, and
   `mdst_eq17_sign_typo_counterexample`.

## Formalization Notes

- Literal Eq. (3)+(5) fails when an OD pair has `≥ 2` active paths
  (`not_budget_eq_of_multi_path`).
- Table 1 and Eq. (6)–(7) write `y ∈ {0, 1}^{|N|^2}` and `∑_{i,j}`, double-counting undirected
  edges unless restricted to `Sym2 V` (`ordered_subtour_double_count_counterexample`).
- Eq. (17) writes `max ∑ -d_{(ij)} y_{(ij)}` for MDST, which yields the minimum-demand tree
  (`mdst_eq17_sign_typo_counterexample`).
-/

public section

namespace Papers.arxiv_2604_15754

open SimpleGraph

/-! ### Section 1: TND-STA Formulation (`eq:tnd_sta_obj`–`eq:tnd_sta_binary_y`) -/

section TndStaFormulation

/-- Expected total passenger-kilometers objective (`eq:tnd_sta_obj`): `∑ w ∈ W, d w * c w`. -/
def tndStaObj {Ω : Type*} (W : Finset Ω) (d c : Ω → ℝ) : ℝ :=
  ∑ w ∈ W, d w * c w

/-- Definitional formula for `tndStaObj`. -/
theorem tndStaObj_def {Ω : Type*} :
    @tndStaObj Ω = fun W d c ↦ ∑ w ∈ W, d w * c w := by rfl

/-- Pointwise evaluation formula for `tndStaObj`. -/
@[simp, grind =]
theorem tndStaObj_apply {Ω : Type*} (W : Finset Ω) (d c : Ω → ℝ) :
    tndStaObj W d c = ∑ w ∈ W, d w * c w := by rfl

/-- Feasibility predicate for the TND-STA mixed-integer program (`eq:tnd_sta_flow_conservation`–
`eq:tnd_sta_binary_y`) over an undirected link finset `E ⊆ Sym2 V` with subtour elimination over
nonempty proper subsets `S ⊂ univ`. -/
def TndStaFeasible {V Ω ι : Type*} [Fintype V] [DecidableEq V]
    (W : Finset Ω) (P : Finset ι) (P_w : Ω → Finset ι) (E : Finset (Sym2 V))
    (b : Ω → ι → ℝ) (q : Sym2 V → ι → ℝ) (d : Ω → ℝ) (t : Sym2 V → ℝ) (tau M : ℝ)
    (c : Ω → ℝ) (h : ι → ℝ) (x y : Sym2 V → ℝ) : Prop :=
  (∀ w ∈ W, d w = ∑ p ∈ P_w w, b w p * h p) ∧
  (∀ w ∈ W, c w = ∑ e ∈ E, ∑ p ∈ P_w w, b w p * q e p * t e) ∧
  (∀ e ∈ E, x e = ∑ w ∈ W, ∑ p ∈ P_w w, b w p * q e p * h p) ∧
  (∑ w ∈ W, ∑ p ∈ P_w w, c w * b w p * h p ≤ tau ∧
    ∑ w ∈ W, ∑ p ∈ P_w w, c w * b w p * h p = ∑ e ∈ E, t e * x e) ∧
  (∑ e ∈ E, y e ≤ ((Fintype.card V - 1 : ℕ) : ℝ)) ∧
  (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    ∑ e ∈ E ∩ S.sym2, y e ≤ ((S.card - 1 : ℕ) : ℝ)) ∧
  (∀ p ∈ P, 0 < h p) ∧ (∀ e ∈ E, x e ≤ M * y e) ∧ (∀ e ∈ E, y e = 0 ∨ y e = 1)

/-- Definitional equality for `TndStaFeasible`. -/
theorem tndStaFeasible_def {V Ω ι : Type*} [Fintype V] [DecidableEq V] (W : Finset Ω)
    (P : Finset ι) (P_w : Ω → Finset ι) (E : Finset (Sym2 V)) (b : Ω → ι → ℝ)
    (q : Sym2 V → ι → ℝ) (d : Ω → ℝ) (t : Sym2 V → ℝ) (tau M : ℝ) (c : Ω → ℝ) (h : ι → ℝ)
    (x y : Sym2 V → ℝ) :
    TndStaFeasible W P P_w E b q d t tau M c h x y =
      ((∀ w ∈ W, d w = ∑ p ∈ P_w w, b w p * h p) ∧
      (∀ w ∈ W, c w = ∑ e ∈ E, ∑ p ∈ P_w w, b w p * q e p * t e) ∧
      (∀ e ∈ E, x e = ∑ w ∈ W, ∑ p ∈ P_w w, b w p * q e p * h p) ∧
      (∑ w ∈ W, ∑ p ∈ P_w w, c w * b w p * h p ≤ tau ∧
        ∑ w ∈ W, ∑ p ∈ P_w w, c w * b w p * h p = ∑ e ∈ E, t e * x e) ∧
      (∑ e ∈ E, y e ≤ ((Fintype.card V - 1 : ℕ) : ℝ)) ∧
      (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        ∑ e ∈ E ∩ S.sym2, y e ≤ ((S.card - 1 : ℕ) : ℝ)) ∧
      (∀ p ∈ P, 0 < h p) ∧ (∀ e ∈ E, x e ≤ M * y e) ∧
      (∀ e ∈ E, y e = 0 ∨ y e = 1)) := by rfl

/-- Unfolding characterization for `TndStaFeasible`. -/
@[simp]
theorem tndStaFeasible_iff {V Ω ι : Type*} [Fintype V] [DecidableEq V] (W : Finset Ω)
    (P : Finset ι) (P_w : Ω → Finset ι) (E : Finset (Sym2 V)) (b : Ω → ι → ℝ)
    (q : Sym2 V → ι → ℝ) (d : Ω → ℝ) (t : Sym2 V → ℝ) (tau M : ℝ) (c : Ω → ℝ) (h : ι → ℝ)
    (x y : Sym2 V → ℝ) :
    TndStaFeasible W P P_w E b q d t tau M c h x y ↔
      (∀ w ∈ W, d w = ∑ p ∈ P_w w, b w p * h p) ∧
      (∀ w ∈ W, c w = ∑ e ∈ E, ∑ p ∈ P_w w, b w p * q e p * t e) ∧
      (∀ e ∈ E, x e = ∑ w ∈ W, ∑ p ∈ P_w w, b w p * q e p * h p) ∧
      (∑ w ∈ W, ∑ p ∈ P_w w, c w * b w p * h p ≤ tau ∧
        ∑ w ∈ W, ∑ p ∈ P_w w, c w * b w p * h p = ∑ e ∈ E, t e * x e) ∧
      (∑ e ∈ E, y e ≤ ((Fintype.card V - 1 : ℕ) : ℝ)) ∧
      (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        ∑ e ∈ E ∩ S.sym2, y e ≤ ((S.card - 1 : ℕ) : ℝ)) ∧
      (∀ p ∈ P, 0 < h p) ∧ (∀ e ∈ E, x e ≤ M * y e) ∧
      (∀ e ∈ E, y e = 0 ∨ y e = 1) := by exact Iff.rfl

/-- Non-negativity of link flows `x e ≥ 0` is redundant in `TndStaFeasible` given `h > 0`,
`b ≥ 0`, `q ≥ 0`, and `eq:tnd_sta_link_flow` (prose at line 251). -/
theorem link_flow_nonneg_of_tndStaFeasible {V Ω ι : Type*} [Fintype V] [DecidableEq V]
    {W : Finset Ω} {P : Finset ι} {P_w : Ω → Finset ι} {E : Finset (Sym2 V)}
    {b : Ω → ι → ℝ} {q : Sym2 V → ι → ℝ} {d : Ω → ℝ} {t : Sym2 V → ℝ} {tau M : ℝ}
    {c : Ω → ℝ} {h : ι → ℝ} {x y : Sym2 V → ℝ}
    (hfeas : TndStaFeasible W P P_w E b q d t tau M c h x y)
    (hPw : ∀ w ∈ W, P_w w ⊆ P) (hb : ∀ w ∈ W, ∀ p ∈ P_w w, 0 ≤ b w p)
    (hq : ∀ e ∈ E, ∀ p ∈ P, 0 ≤ q e p) : ∀ e ∈ E, 0 ≤ x e := by
  intro e he
  rw [((tndStaFeasible_iff ..).mp hfeas).2.2.1 e he]
  exact Finset.sum_nonneg fun w hw ↦ Finset.sum_nonneg fun p hp ↦
    mul_nonneg (mul_nonneg (hb w hw p hp) (hq e he p (hPw w hw hp)))
      (((tndStaFeasible_iff ..).mp hfeas).2.2.2.2.2.2.1 p (hPw w hw hp)).le

end TndStaFormulation

/-! ### Section 2: Travel Budget Identity, Unique-Path Equivalence, and Multi-Path Counterexample -/

section TravelBudget

/-- Link-level total travel distance decomposes as the path-flow-weighted sum of link-path
distances directly from `eq:tnd_sta_link_flow`. -/
theorem sum_t_mul_x_eq_sum_path_length {V Ω ι : Type*} (W : Finset Ω) (P_w : Ω → Finset ι)
    (E : Finset (Sym2 V)) (b : Ω → ι → ℝ) (q : Sym2 V → ι → ℝ) (t : Sym2 V → ℝ)
    (h : ι → ℝ) (x : Sym2 V → ℝ)
    (hx : ∀ e ∈ E, x e = ∑ w ∈ W, ∑ p ∈ P_w w, b w p * q e p * h p) :
    ∑ e ∈ E, t e * x e = ∑ w ∈ W, ∑ p ∈ P_w w, (∑ e ∈ E, q e p * t e) * b w p * h p := by
  calc
    ∑ e ∈ E, t e * x e
      = ∑ e ∈ E, ∑ w ∈ W, ∑ p ∈ P_w w, (q e p * t e) * b w p * h p := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [hx e he, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    _ = ∑ w ∈ W, ∑ p ∈ P_w w, ∑ e ∈ E, (q e p * t e) * b w p * h p := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        simp_rw [← Finset.sum_mul]

/-- When each OD pair `w ∈ W` has a unique active path `p₀ ∈ P_w w` (`b w p₀ = 1` and `0`
elsewhere), Eq. (2)–(4) imply both equalities in `eq:tnd_sta_travel_time_budget` and
`tndStaObj W d c`. -/
theorem travel_budget_eq_tndStaObj_of_unique_path {V Ω ι : Type*}
    (W : Finset Ω) (P_w : Ω → Finset ι) (E : Finset (Sym2 V))
    (b : Ω → ι → ℝ) (q : Sym2 V → ι → ℝ) (d : Ω → ℝ) (t : Sym2 V → ℝ)
    (c : Ω → ℝ) (h : ι → ℝ) (x : Sym2 V → ℝ)
    (hd : ∀ w ∈ W, d w = ∑ p ∈ P_w w, b w p * h p)
    (hc : ∀ w ∈ W, c w = ∑ e ∈ E, ∑ p ∈ P_w w, b w p * q e p * t e)
    (hx : ∀ e ∈ E, x e = ∑ w ∈ W, ∑ p ∈ P_w w, b w p * q e p * h p)
    (huniq : ∀ w ∈ W, ∃ p₀ ∈ P_w w, b w p₀ = 1 ∧ ∀ p ∈ P_w w, p ≠ p₀ → b w p = 0) :
    (∑ w ∈ W, ∑ p ∈ P_w w, c w * b w p * h p = ∑ e ∈ E, t e * x e) ∧
      (∑ w ∈ W, ∑ p ∈ P_w w, c w * b w p * h p = tndStaObj W d c) := by
  have hobj : ∑ w ∈ W, ∑ p ∈ P_w w, c w * b w p * h p = tndStaObj W d c := by
    rw [tndStaObj_apply]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hfac : ∑ p ∈ P_w w, c w * b w p * h p = c w * ∑ p ∈ P_w w, b w p * h p := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hfac, ← hd w hw, mul_comm]
  refine ⟨?_, hobj⟩
  rw [sum_t_mul_x_eq_sum_path_length W P_w E b q t h x hx]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain ⟨p₀, hp₀, hb1, hb0⟩ := huniq w hw
  have hcw : c w = ∑ e ∈ E, q e p₀ * t e := by
    rw [hc w hw]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_eq_single p₀ (fun p hp hne ↦ by simp [hb0 p hp hne])
      (fun hp ↦ (hp hp₀).elim), hb1, one_mul]
  rw [Finset.sum_eq_single p₀ (fun p hp hne ↦ by simp [hb0 p hp hne]) (fun hp ↦ (hp hp₀).elim),
    Finset.sum_eq_single p₀ (fun p hp hne ↦ by simp [hb0 p hp hne]) (fun hp ↦ (hp hp₀).elim),
    hcw, hb1]

/-- Joint non-vacuity witness on a `Fin 3` spanning tree (`{s(0, 1), s(1, 2)}`): `TndStaFeasible`
holds with strictly positive demands, distances, and path flows, achieving `tndStaObj = 8`. -/
theorem exists_tndStaFeasible_fin3 :
    let E : Finset (Sym2 (Fin 3)) := {s(0, 1), s(1, 2)}
    let W : Finset (Fin 2) := Finset.univ
    let P : Finset (Fin 2) := Finset.univ
    let P_w : Fin 2 → Finset (Fin 2) := fun w ↦ {w}
    let b : Fin 2 → Fin 2 → ℝ := fun w p ↦ if p = w then 1 else 0
    let q : Sym2 (Fin 3) → Fin 2 → ℝ := fun e p ↦
      if p = 0 then (if e = s(0, 1) then 1 else 0) else 1
    let d : Fin 2 → ℝ := fun _ ↦ 2
    let t : Sym2 (Fin 3) → ℝ := fun e ↦ if e = s(0, 1) then 1 else 2
    let c : Fin 2 → ℝ := fun w ↦ if w = 0 then 1 else 3
    let h : Fin 2 → ℝ := fun _ ↦ 2
    let x : Sym2 (Fin 3) → ℝ := fun e ↦ if e = s(0, 1) then 4 else 2
    let y : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    TndStaFeasible W P P_w E b q d t 10 10 c h x y ∧ tndStaObj W d c = 8 := by
  intro E W P P_w b q d t c h x y
  have hs01 : s((0 : Fin 3), 1) ≠ s(1, 2) := by decide
  have hd : ∀ w ∈ W, d w = ∑ p ∈ P_w w, b w p * h p := fun w _ ↦ by
    fin_cases w <;> simp [P_w, b, d, h]
  have hc : ∀ w ∈ W, c w = ∑ e ∈ E, ∑ p ∈ P_w w, b w p * q e p * t e := fun w _ ↦ by
    fin_cases w <;> simp [P_w, E, b, q, t, c, Finset.sum_pair hs01, hs01.symm]
    norm_num
  have hx : ∀ e ∈ E, x e = ∑ w ∈ W, ∑ p ∈ P_w w, b w p * q e p * h p := fun e he ↦ by
    rcases Finset.mem_insert.mp he with rfl | he'
    · simp [W, P_w, b, q, h, x]; norm_num
    · obtain rfl := Finset.mem_singleton.mp he'
      simp [W, P_w, b, q, h, x, hs01.symm]
  have hbud := travel_budget_eq_tndStaObj_of_unique_path W P_w E b q d t c h x hd hc hx
    fun w _ ↦ ⟨w, Finset.mem_singleton_self w, by simp [b],
      fun p hp hne ↦ (hne (Finset.mem_singleton.mp hp)).elim⟩
  have hobj : tndStaObj W d c = 8 := by rw [tndStaObj_apply]; simp [W, d, c]; norm_num
  have hsub : ∀ S : Finset (Fin 3), S.Nonempty → S ≠ Finset.univ →
      (E ∩ S.sym2).card ≤ S.card - 1 := by decide
  refine ⟨(tndStaFeasible_iff ..).mpr ⟨hd, hc, hx, ⟨by rw [hbud.2, hobj]; norm_num, hbud.1⟩,
    by simp [E, y, Finset.sum_pair hs01]; norm_num, fun S hS hSne ↦ ?_,
    fun p _ ↦ by simp [h], fun e he ↦ ?_, fun _ _ ↦ Or.inr rfl⟩, hobj⟩
  · simpa [y] using (Nat.cast_le (α := ℝ)).mpr (hsub S hS hSne)
  · rcases Finset.mem_insert.mp he with rfl | he'
    · norm_num [x, y]
    · obtain rfl := Finset.mem_singleton.mp he'; norm_num [x, y, hs01.symm]

/-- Counterexample showing literal `eq:tnd_sta_distance` + `eq:tnd_sta_link_flow` fails
`eq:tnd_sta_travel_time_budget` when an OD pair has `≥ 2` active paths (`4 ≠ 2`). -/
theorem not_budget_eq_of_multi_path :
    let E : Finset (Sym2 (Fin 3)) := {s(0, 1), s(1, 2)}
    let W : Finset Unit := {()}
    let P : Finset (Fin 2) := Finset.univ
    let P_w : Unit → Finset (Fin 2) := fun _ ↦ Finset.univ
    let b : Unit → Fin 2 → ℝ := fun _ _ ↦ 1
    let q : Sym2 (Fin 3) → Fin 2 → ℝ := fun e p ↦
      if p = 0 then (if e = s(0, 1) then 1 else 0) else (if e = s(1, 2) then 1 else 0)
    let d : Unit → ℝ := fun _ ↦ 2
    let t : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    let c : Unit → ℝ := fun _ ↦ 2
    let h : Fin 2 → ℝ := fun _ ↦ 1
    let x : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    let y : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    (∀ w ∈ W, d w = ∑ p ∈ P_w w, b w p * h p) ∧
    (∀ w ∈ W, c w = ∑ e ∈ E, ∑ p ∈ P_w w, b w p * q e p * t e) ∧
    (∀ e ∈ E, x e = ∑ w ∈ W, ∑ p ∈ P_w w, b w p * q e p * h p) ∧
    (∑ w ∈ W, ∑ p ∈ P_w w, c w * b w p * h p = 4) ∧ (∑ e ∈ E, t e * x e = 2) ∧
    ¬ TndStaFeasible W P P_w E b q d t 10 10 c h x y := by
  intro E W P P_w b q d t c h x y
  have hs01 : s((0 : Fin 3), 1) ≠ s(1, 2) := by decide
  have hlhs : ∑ w ∈ W, ∑ p ∈ P_w w, c w * b w p * h p = 4 := by
    simp [W, P_w, c, b, h]; norm_num
  have hrhs : ∑ e ∈ E, t e * x e = 2 := by simp [E, t, x, Finset.sum_pair hs01]; norm_num
  refine ⟨fun _ _ ↦ by simp [P_w, b, h, d],
    fun _ _ ↦ by simp [E, P_w, b, q, t, c, Finset.sum_pair hs01, hs01.symm]; norm_num,
    fun e he ↦ ?_, hlhs, hrhs, fun hfeas ↦ ?_⟩
  · rcases Finset.mem_insert.mp he with rfl | he'
    · simp [W, P_w, b, q, h, x, hs01]
    · obtain rfl := Finset.mem_singleton.mp he'; simp [W, P_w, b, q, h, x, hs01.symm]
  · have heq := ((tndStaFeasible_iff ..).mp hfeas).2.2.2.1.2
    linarith

end TravelBudget

/-! ### Section 3: Subtour Elimination vs. Acyclicity and Trees
(`eq:tnd_sta_num_links`, `eq:tnd_sta_no_cycles`) -/

section SubtourElimination

private lemma induce_edgeFinset_card_eq_inter {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V)
    [Fintype (T.induce (S : Set V)).edgeSet] :
    (T.induce (S : Set V)).edgeFinset.card = (T.edgeFinset ∩ S.sym2).card := by
  have hmap := congrArg Finset.card (T.map_edgeFinset_induce (s := (S : Set V)))
  rw [Finset.card_map, Finset.toFinset_coe] at hmap
  convert hmap

/-- **Subtour elimination characterizes acyclicity**: for any simple graph `T`,
`(T.induce (S : Set V)).edgeFinset.card ≤ S.card - 1` for every nonempty `S : Finset V`
if and only if `T.IsAcyclic`. -/
theorem subtour_elimination_iff_isAcyclic {V : Type*}
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    (∀ S : Finset V, S.Nonempty → (T.induce (S : Set V)).edgeFinset.card ≤ S.card - 1) ↔
      T.IsAcyclic := by
  classical
  constructor
  · intro hsub v c hc
    let S : Finset V := c.support.toFinset
    have hS : S.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    have hv_tail : v ∈ c.support.tail := by
      have hcnt := hc.count_support
      cases c with
      | nil => exact (hc.ne_nil rfl).elim
      | cons _ _ =>
        simp only [Walk.support_cons, List.count_cons_self, List.tail_cons] at hcnt ⊢
        exact List.count_pos_iff.mp (by omega)
    have hS_eq : S = c.support.tail.toFinset := by
      cases c with
      | nil => exact (hc.ne_nil rfl).elim
      | cons _ _ =>
        simp only [S, Walk.support_cons, List.toFinset_cons, List.tail_cons]
        exact Finset.insert_eq_of_mem (List.mem_toFinset.mpr hv_tail)
    have hS_le : S.card ≤ c.length := by
      rw [hS_eq]
      exact (List.toFinset_card_le _).trans_eq (by simp [Walk.length_support])
    let emb : Sym2 (S : Set V) ↪ Sym2 V :=
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    have hedges_sub : c.edges.toFinset ⊆ (T.induce (S : Set V)).edgeFinset.map emb := by
      intro e he
      rw [List.mem_toFinset] at he
      induction e using Sym2.ind with | _ x y =>
        have hx : x ∈ S := List.mem_toFinset.mpr (c.fst_mem_support_of_mem_edges he)
        have hy : y ∈ S := List.mem_toFinset.mpr (c.snd_mem_support_of_mem_edges he)
        exact Finset.mem_map.mpr
          ⟨s(⟨x, hx⟩, ⟨y, hy⟩), mem_edgeFinset.mpr (T.mem_edgeSet.mp (c.edges_subset_edgeSet he)),
            rfl⟩
    have hlen_edges : c.edges.toFinset.card = c.length := by
      rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, Walk.length_edges]
    have hle := hsub S hS
    have hcard_le := (Finset.card_le_card hedges_sub).trans_eq (Finset.card_map _)
    have h3 := hc.three_le_length
    omega
  · intro hT S hS
    have hne : Nonempty (S : Set V) := ⟨⟨hS.choose, hS.choose_spec⟩⟩
    have hle := (hT.induce (S : Set V)).ncard_edgeSet_add_one_le_card
    rw [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      show Fintype.card ↥(S : Set V) = S.card from Fintype.card_coe S] at hle
    omega

/-- Global link bound `T.edgeFinset.card ≤ Fintype.card V - 1` (`eq:tnd_sta_num_links`) plus
proper-subset subtour elimination (`eq:tnd_sta_no_cycles`) characterizes acyclicity. -/
theorem subtour_elimination_and_card_le_iff_isAcyclic {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    (T.edgeFinset.card ≤ Fintype.card V - 1 ∧
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        (T.induce (S : Set V)).edgeFinset.card ≤ S.card - 1) ↔
      T.IsAcyclic := by
  classical
  have huniv_eq : (T.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card =
      T.edgeFinset.card := by
    rw [induce_edgeFinset_card_eq_inter, Finset.sym2_univ, Finset.inter_univ]
  rw [← subtour_elimination_iff_isAcyclic T]
  constructor
  · rintro ⟨hcard, hprop⟩ S hS
    by_cases hU : S = Finset.univ
    · subst hU; rwa [huniv_eq, Finset.card_univ]
    · exact hprop S hS hU
  · intro hall
    refine ⟨?_, fun S hS _ ↦ hall S hS⟩
    by_cases hV : Nonempty V
    · obtain ⟨v⟩ := hV
      have h := hall Finset.univ ⟨v, Finset.mem_univ v⟩
      rwa [huniv_eq, Finset.card_univ] at h
    · have : IsEmpty V := not_nonempty_iff.mp hV
      simp [Finset.eq_empty_of_isEmpty T.edgeFinset]

/-- **Tree characterization via subtour elimination and link count**: on `[Fintype V] [Nonempty V]`,
`T.IsTree` holds iff `T.edgeFinset.card = Fintype.card V - 1` and every nonempty proper subset
`S ⊂ univ` satisfies `(T.induce (S : Set V)).edgeFinset.card ≤ S.card - 1`. -/
theorem subtour_elimination_and_card_iff_isTree {V : Type*} [Fintype V] [Nonempty V]
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    (T.edgeFinset.card = Fintype.card V - 1 ∧
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        (T.induce (S : Set V)).edgeFinset.card ≤ S.card - 1) ↔
      T.IsTree := by
  rw [isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card,
    ← subtour_elimination_and_card_le_iff_isAcyclic T]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hncard : T.edgeSet.ncard = T.edgeFinset.card := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rw [hncard, Nat.card_eq_fintype_card]
  exact ⟨fun ⟨hcard, hprop⟩ ↦ ⟨⟨hcard.le, hprop⟩, by omega⟩,
    fun ⟨⟨_, hprop⟩, hadd⟩ ↦ ⟨by omega, hprop⟩⟩

/-- Every `T : G.SpanningTree` satisfies the link-cardinality equality and proper-subset subtour
elimination constraints. -/
theorem spanningTree_subtour_elimination {V : Type*} [Fintype V] {G : SimpleGraph V}
    (T : G.SpanningTree) [DecidableRel T.toSimpleGraph.Adj] :
    T.toSimpleGraph.edgeFinset.card = Fintype.card V - 1 ∧
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        (T.toSimpleGraph.induce (S : Set V)).edgeFinset.card ≤ S.card - 1 := by
  have := T.nonempty
  exact (subtour_elimination_and_card_iff_isTree T.toSimpleGraph).mpr T.isTree

/-- On an undirected link finset `E` containing `T.edgeFinset`, the `0`/`1` edge indicator of `T`
sums over `E ∩ S.sym2` to `(T.induce (S : Set V)).edgeFinset.card`. -/
theorem sum_indicator_inter_sym2_eq_card_edgeFinset_induce {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {E : Finset (Sym2 V)} (hTE : T.edgeFinset ⊆ E)
    (S : Finset V) :
    ∑ e ∈ E ∩ S.sym2, (if e ∈ T.edgeFinset then (1 : ℝ) else 0) =
      ((T.induce (S : Set V)).edgeFinset.card : ℝ) := by
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one,
    induce_edgeFinset_card_eq_inter]
  congr 2; ext e; simp only [Finset.mem_inter]
  exact ⟨fun ⟨⟨_, heS⟩, heT⟩ ↦ ⟨heT, heS⟩, fun ⟨heT, heS⟩ ↦ ⟨⟨hTE heT, heS⟩, heT⟩⟩

/-- Counterexample showing why Eq. (6)–(7) must sum over unordered links `Sym2 V` rather than
ordered pairs `(i, j) ∈ N × N`: on `pathGraph 2`, `yOrd (i, j) = 1` when adjacent sums to
`2 > 1 = |V| - 1`. -/
theorem ordered_subtour_double_count_counterexample :
    (pathGraph 2).IsTree ∧ (pathGraph 2).edgeFinset.card = 1 ∧
      ∑ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
        (if (pathGraph 2).Adj p.1 p.2 then (1 : ℝ) else 0) = 2 ∧
      ¬ (∑ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
          (if (pathGraph 2).Adj p.1 p.2 then (1 : ℝ) else 0) ≤
        ((Finset.univ : Finset (Fin 2)).card : ℝ) - 1) := by
  have htree : (pathGraph 2).IsTree := isTree_pathGraph.mpr (by decide)
  have hcard : (pathGraph 2).edgeFinset.card = 1 := by
    have h := htree.card_edgeFinset; simp only [Fintype.card_fin] at h; omega
  have hsum : ∑ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
      (if (pathGraph 2).Adj p.1 p.2 then (1 : ℝ) else 0) = 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, pathGraph_adj]
    norm_num
  refine ⟨htree, hcard, hsum, ?_⟩
  rw [hsum]; simp only [Finset.card_univ, Fintype.card_fin]; norm_num

end SubtourElimination

/-! ### Section 4: Bell's Entropy Maximization Model (`eq:bell_entropy_maximization`) -/

section BellEntropy

/-- Inner log-sum-exp functional `log (∑ p ∈ S, exp (-(lam * L p)))` in Bell's entropy
maximization objective (`eq:bell_entropy_maximization`). -/
noncomputable def bellLogSumExp {ι : Type*} (S : Finset ι) (L : ι → ℝ) (lam : ℝ) : ℝ :=
  Real.log (∑ p ∈ S, Real.exp (-(lam * L p)))

/-- Definitional formula for `bellLogSumExp`. -/
theorem bellLogSumExp_def {ι : Type*} :
    @bellLogSumExp ι = fun S L lam ↦ Real.log (∑ p ∈ S, Real.exp (-(lam * L p))) := by rfl

/-- Pointwise evaluation formula for `bellLogSumExp`. -/
@[simp, grind =]
theorem bellLogSumExp_apply {ι : Type*} (S : Finset ι) (L : ι → ℝ) (lam : ℝ) :
    bellLogSumExp S L lam = Real.log (∑ p ∈ S, Real.exp (-(lam * L p))) := by rfl

/-- Bell's passenger-utility / entropy maximization objective (`eq:bell_entropy_maximization`):
`∑ w ∈ W, d w * log (∑ p ∈ P_w w, exp (-lam * ∑ e ∈ E, q e p * t e))`. -/
noncomputable def bellEntropyObj {V Ω ι : Type*} (W : Finset Ω) (P_w : Ω → Finset ι)
    (E : Finset (Sym2 V)) (d : Ω → ℝ) (q : Sym2 V → ι → ℝ) (t : Sym2 V → ℝ) (lam : ℝ) : ℝ :=
  ∑ w ∈ W, d w * bellLogSumExp (P_w w) (fun p ↦ ∑ e ∈ E, q e p * t e) lam

/-- Definitional formula for `bellEntropyObj`. -/
theorem bellEntropyObj_def {V Ω ι : Type*} :
    @bellEntropyObj V Ω ι = fun W P_w E d q t lam ↦
      ∑ w ∈ W, d w * bellLogSumExp (P_w w) (fun p ↦ ∑ e ∈ E, q e p * t e) lam := by rfl

/-- Pointwise evaluation formula for `bellEntropyObj`. -/
@[simp, grind =]
theorem bellEntropyObj_apply {V Ω ι : Type*} (W : Finset Ω) (P_w : Ω → Finset ι)
    (E : Finset (Sym2 V)) (d : Ω → ℝ) (q : Sym2 V → ι → ℝ) (t : Sym2 V → ℝ) (lam : ℝ) :
    bellEntropyObj W P_w E d q t lam =
      ∑ w ∈ W, d w * Real.log (∑ p ∈ P_w w, Real.exp (-(lam * ∑ e ∈ E, q e p * t e))) := by rfl

/-- On any spanning-tree network where each `w ∈ W` has a unique path `P_w w = {p_w}` with
distance `c w`, Bell's objective (`eq:bell_entropy_maximization`) equals
`-lam * tndStaObj W d c`. -/
theorem bellEntropyObj_eq_neg_mul_tndStaObj_of_unique_path {V Ω ι : Type*}
    (W : Finset Ω) (P_w : Ω → Finset ι) (E : Finset (Sym2 V))
    (d c : Ω → ℝ) (q : Sym2 V → ι → ℝ) (t : Sym2 V → ℝ) (lam : ℝ)
    (huniq : ∀ w ∈ W, ∃ p₀ : ι, P_w w = {p₀} ∧ c w = ∑ e ∈ E, q e p₀ * t e) :
    bellEntropyObj W P_w E d q t lam = -lam * tndStaObj W d c := by
  rw [bellEntropyObj_apply, tndStaObj_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain ⟨p₀, hPw, hcw⟩ := huniq w hw
  rw [hPw, Finset.sum_singleton, Real.log_exp, ← hcw]; ring

/-- For every `lam > 0`, maximizing `bellEntropyObj` over spanning trees is equivalent to
minimizing `tndStaObj`. -/
theorem bellEntropyObj_le_iff_tndStaObj_le_of_pos {V Ω ι : Type*}
    (W : Finset Ω) (P_w₁ P_w₂ : Ω → Finset ι) (E : Finset (Sym2 V))
    (d c₁ c₂ : Ω → ℝ) (q₁ q₂ : Sym2 V → ι → ℝ) (t₁ t₂ : Sym2 V → ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (h1 : ∀ w ∈ W, ∃ p₀ : ι, P_w₁ w = {p₀} ∧ c₁ w = ∑ e ∈ E, q₁ e p₀ * t₁ e)
    (h2 : ∀ w ∈ W, ∃ p₀ : ι, P_w₂ w = {p₀} ∧ c₂ w = ∑ e ∈ E, q₂ e p₀ * t₂ e) :
    bellEntropyObj W P_w₁ E d q₁ t₁ lam ≤ bellEntropyObj W P_w₂ E d q₂ t₂ lam ↔
      tndStaObj W d c₂ ≤ tndStaObj W d c₁ := by
  rw [bellEntropyObj_eq_neg_mul_tndStaObj_of_unique_path W P_w₁ E d c₁ q₁ t₁ lam h1,
    bellEntropyObj_eq_neg_mul_tndStaObj_of_unique_path W P_w₂ E d c₂ q₂ t₂ lam h2,
    neg_mul, neg_mul, neg_le_neg_iff, mul_le_mul_iff_right₀ hlam]

/-- Bridge identifying `-bellLogSumExp S L lam / lam` with `Finset.softmin S lam L`. -/
theorem neg_div_bellLogSumExp_eq_softmin {ι : Type*} (S : Finset ι) (L : ι → ℝ) (lam : ℝ) :
    -bellLogSumExp S L lam / lam = S.softmin lam L := by
  rw [bellLogSumExp_apply, Finset.softmin_def, Finset.logSumExp_def]

/-- Sandwich bounds for `-bellLogSumExp S L lam / lam` at `lam > 0`. -/
theorem neg_div_bellLogSumExp_bounds {ι : Type*} {S : Finset ι} (hs : S.Nonempty)
    (L : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    S.inf' hs L - Real.log S.card / lam ≤ -bellLogSumExp S L lam / lam ∧
      -bellLogSumExp S L lam / lam ≤ S.inf' hs L := by
  rw [neg_div_bellLogSumExp_eq_softmin]
  exact ⟨Finset.inf'_sub_log_card_div_le_softmin hs hlam L, Finset.softmin_le_inf' hs hlam L⟩

/-- Asymptotic convergence of `-bellLogSumExp S L lam / lam` to `S.inf' hs L` as `lam → ∞`
(`eq:bell_entropy_maximization`). -/
theorem tendsto_neg_div_bellLogSumExp_atTop {ι : Type*} {S : Finset ι} (hs : S.Nonempty)
    (L : ι → ℝ) :
    Filter.Tendsto (fun lam : ℝ ↦ -bellLogSumExp S L lam / lam)
      Filter.atTop (nhds (S.inf' hs L)) := by
  simp_rw [neg_div_bellLogSumExp_eq_softmin]
  exact Finset.tendsto_softmin_atTop hs L

private lemma tendsto_finset_sum_atTop {α : Type*} (s : Finset α) (g : α → ℝ → ℝ) (L : α → ℝ)
    (hg : ∀ a ∈ s, Filter.Tendsto (g a) Filter.atTop (nhds (L a))) :
    Filter.Tendsto (fun lam ↦ ∑ a ∈ s, g a lam) Filter.atTop (nhds (∑ a ∈ s, L a)) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a u)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

/-- Normalized Bell entropy objective `-bellEntropyObj / lam` converges to `tndStaObj W d c` as
`lam → ∞` when `c w` equals the shortest-path distance in `P_w w` for each `w ∈ W`. -/
theorem tendsto_neg_div_bellEntropyObj_atTop {V Ω ι : Type*}
    (W : Finset Ω) (P_w : Ω → Finset ι) (E : Finset (Sym2 V))
    (d c : Ω → ℝ) (q : Sym2 V → ι → ℝ) (t : Sym2 V → ℝ)
    (hPw : ∀ w ∈ W, (P_w w).Nonempty)
    (hc : ∀ w, (hw : w ∈ W) →
      c w = (P_w w).inf' (hPw w hw) (fun p ↦ ∑ e ∈ E, q e p * t e)) :
    Filter.Tendsto (fun lam : ℝ ↦ -bellEntropyObj W P_w E d q t lam / lam)
      Filter.atTop (nhds (tndStaObj W d c)) := by
  have hrew (lam : ℝ) : -bellEntropyObj W P_w E d q t lam / lam =
      ∑ w ∈ W, d w * (-bellLogSumExp (P_w w) (fun p ↦ ∑ e ∈ E, q e p * t e) lam / lam) := by
    rw [bellEntropyObj_def, ← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hrew, tndStaObj_apply]
  refine tendsto_finset_sum_atTop W _ _ fun w hw ↦ ?_
  rw [hc w hw]
  exact tendsto_const_nhds.mul (tendsto_neg_div_bellLogSumExp_atTop (hPw w hw) _)

end BellEntropy

/-! ### Section 5: MST and MDST via Kruskal's Algorithm (`eq:minimum_distance_spanning_tree`,
`eq:maximum_demand_spanning_tree`) -/

section MstAndMdst

/-- **MST via Kruskal (`eq:minimum_distance_spanning_tree`)**: on any finite connected graph `G`,
sorting edges in nondecreasing order of distance `t` produces a spanning tree `G.kruskalFinset τ`
of cardinality `|V| - 1` (satisfying subtour elimination) minimizing `∑ e ∈ T', t e`. -/
theorem mst_kruskal_optimal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected)
    (t : Sym2 V → ℝ) {m : ℕ} {τ : Fin m ≃ ↥G.edgeFinset}
    (htτ : Monotone (fun i ↦ t (τ i))) :
    G.IsSpanningTree (G.kruskalFinset τ) ∧
      (G.kruskalFinset τ).card = Fintype.card V - 1 ∧
      (∀ S : Finset V, S.Nonempty → (G.kruskalFinset τ ∩ S.sym2).card ≤ S.card - 1) ∧
      ∀ T' : Finset (Sym2 V), G.IsSpanningTree T' →
        ∑ e ∈ G.kruskalFinset τ, t e ≤ ∑ e ∈ T', t e := by
  obtain ⟨hst, _, hcard, hopt⟩ := hG.kruskal_minimum_spanning_tree htτ
  refine ⟨hst, hcard, fun S hS ↦ ?_, hopt⟩
  classical
  let K := fromEdgeSet (G.kruskalFinset τ : Set (Sym2 V))
  have hsub := (subtour_elimination_iff_isAcyclic K).mpr hst.2.isAcyclic S hS
  rw [induce_edgeFinset_card_eq_inter] at hsub
  convert hsub using 2
  ext e
  simp [K, mem_edgeFinset, edgeSet_fromEdgeSet_of_subset hst.1]

/-- **MDST via Kruskal (`eq:maximum_demand_spanning_tree`)**: sorting edges in nonincreasing order
of demand `d` (nondecreasing `-d`) produces a spanning tree `G.kruskalFinset σ` of cardinality
`|V| - 1` maximizing `∑ e ∈ T', d e` (equivalently minimizing `∑ e ∈ T', -d e`) over spanning
trees, and over all acyclic subgraphs when `0 ≤ d`. -/
theorem mdst_kruskal_optimal {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected)
    (d : Sym2 V → ℝ) {m : ℕ} {σ : Fin m ≃ ↥G.edgeFinset}
    (hdσ : Antitone (fun i ↦ d (σ i))) :
    G.IsSpanningTree (G.kruskalFinset σ) ∧
      (G.kruskalFinset σ).card = Fintype.card V - 1 ∧
      (∀ T' : Finset (Sym2 V), G.IsSpanningTree T' →
        ∑ e ∈ T', d e ≤ ∑ e ∈ G.kruskalFinset σ, d e) ∧
      (∀ T' : Finset (Sym2 V), G.IsSpanningTree T' →
        ∑ e ∈ G.kruskalFinset σ, (-d e) ≤ ∑ e ∈ T', (-d e)) ∧
      ((∀ e ∈ G.edgeSet, 0 ≤ d e) → ∀ A : Finset (Sym2 V),
        (A : Set (Sym2 V)) ⊆ G.edgeSet → (fromEdgeSet (A : Set (Sym2 V))).IsAcyclic →
        ∑ e ∈ A, d e ≤ ∑ e ∈ G.kruskalFinset σ, d e) := by
  refine ⟨hG.isSpanningTree_kruskalFinset σ, hG.card_kruskalFinset σ, fun T' hT' ↦ ?_,
    fun T' hT' ↦ ?_, fun hd0 A hAG hA ↦ ?_⟩
  · exact G.sum_le_sum_kruskalFinset_of_isSpanningForest hdσ
      (hG.isSpanningForest_iff_isSpanningTree.mpr hT')
  · have hle := G.sum_le_sum_kruskalFinset_of_isSpanningForest hdσ
      (hG.isSpanningForest_iff_isSpanningTree.mpr hT')
    simpa only [Finset.sum_neg_distrib, neg_le_neg_iff] using hle
  · exact G.sum_le_sum_kruskalFinset_of_isAcyclic hd0 hdσ hAG hA

/-- Sign-typo witness for `eq:maximum_demand_spanning_tree`: on `⊤ : SimpleGraph (Fin 3)` with
demands `(1, 2, 4)` on `s(0, 1)`, `s(1, 2)`, `s(0, 2)`, `{s(1, 2), s(0, 2)}` has strictly higher
demand (`6 > 3`), whereas maximizing `∑ (-d)` selects `{s(0, 1), s(1, 2)}` (`-3 > -6`). -/
theorem mdst_eq17_sign_typo_counterexample :
    let d : Sym2 (Fin 3) → ℝ := fun e ↦ (SimpleGraph.triangleEdgeCost e : ℝ)
    let T_mdst : Finset (Sym2 (Fin 3)) := {s(1, 2), s(0, 2)}
    (⊤ : SimpleGraph (Fin 3)).IsSpanningTree T_mdst ∧
      (⊤ : SimpleGraph (Fin 3)).IsSpanningTree optSpanningTreeFinThree ∧
      ∑ e ∈ optSpanningTreeFinThree, d e = 3 ∧ ∑ e ∈ T_mdst, d e = 6 ∧
      ∑ e ∈ T_mdst, (-d e) < ∑ e ∈ optSpanningTreeFinThree, (-d e) := by
  intro d T_mdst
  have h12_02 : s((1 : Fin 3), 2) ≠ s(0, 2) := by decide
  have h01_12 : s((0 : Fin 3), 1) ≠ s(1, 2) := by decide
  have hT_mdst : (⊤ : SimpleGraph (Fin 3)).IsSpanningTree T_mdst := by
    have hsub : (T_mdst : Set (Sym2 (Fin 3))) ⊆ (⊤ : SimpleGraph (Fin 3)).edgeSet := by
      intro e he
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | he'
      · simp
      · obtain rfl := Finset.mem_singleton.mp he'; simp
    refine ⟨hsub, isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩⟩
    · refine connected_iff_exists_forall_reachable _ |>.mpr ⟨2, fun v ↦ ?_⟩
      fin_cases v
      · exact Adj.reachable (by simp [T_mdst, fromEdgeSet_adj])
      · exact Adj.reachable (by simp [T_mdst, fromEdgeSet_adj])
      · exact Reachable.rfl
    · rw [edgeSet_fromEdgeSet_of_subset hsub, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        Finset.card_pair h12_02, Nat.card_eq_fintype_card]; decide
  have hsum_opt : ∑ e ∈ optSpanningTreeFinThree, d e = 3 := by
    rw [optSpanningTreeFinThree_def, Finset.sum_pair h01_12]; norm_num [d, triangleEdgeCost_apply]
  have hsum_mdst : ∑ e ∈ T_mdst, d e = 6 := by
    rw [Finset.sum_pair h12_02]; norm_num [d, triangleEdgeCost_apply]
  refine ⟨hT_mdst, isSpanningTree_optSpanningTreeFinThree, hsum_opt, hsum_mdst, ?_⟩
  simp only [Finset.sum_neg_distrib]; linarith

end MstAndMdst

end Papers.arxiv_2604_15754

end
