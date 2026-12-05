module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, Christopher
   Hojny, Marco Lübbecke, "Branch-and-price strikes back for the k-vertex cut problem",
   arXiv:2602.04984, https://arxiv.org/abs/2602.04984v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04984.ConnectivityHeuristic
public import Papers.arxiv_2602_04984.KarateClub
public import Papers.arxiv_2602_04984.SymmetryBreaking

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite-Graph Counterexamples for Statement Discrepancies in `arXiv:2602.04984v2`

Formalizes explicit finite-graph counterexamples under the paper's standing assumptions for the
three statement discrepancies documented in `README.md#formalization-notes`:

## Main declarations

- **Relaxed inequality model `\zigbases`:**
  - `zigStarCeGraph`, `zigStarCeCost`, `zigStarCeX`, `zigStarCeLam`, `zigStarCe_counterexample`:
    connected 15-vertex graph with strictly positive costs and `C' = allCliques` where the `6`-VCP
    is feasible with minimum cut cost `≥ 100`, whereas `IsZigBaseStarSol` admits `(x, λ)` of
    objective `12 < 100` whose binary vector `x` is not a `6`-vertex cut.
  - `c5DisjointUnionGraph`, `c5DisjointUnion_infeasible_yet_zigBaseStar_feasible`: `C_5 ⊔ C_5`
    (`k = 5`, `c ≡ 1`, `C' = allCliques`) has no `5`-vertex cut yet `IsZigBaseStarSol` is feasible.
  - `p3PlusK1Graph`, `p3PlusK1Cliques`, `p3PlusK1Lam`, `p3PlusK1_counterexample`: `P_3 ⊔ K_1`
    (`k = 3`, `c ≡ 1`, `C' = {{0, 1}, {1, 2}}`) has optimal `3`-cut cost `1`, yet
    `IsZigBaseStarSol` admits `x = 0` of objective `0 < 1`.
- **Automorphism action on `(x, λ)`:**
  - `k222Graph`, `k222Cliques`, `k222Auto`, `k222Lam`, `k222_symmetry_counterexample`: on
    `K_{2,2,2}` (`k = 2`, `c ≡ 1`) with vertex-and-edge-covering `C'` and cost automorphism `γ`,
    `(x, λ)` satisfies `IsZigBaseStarSol` while `(permVec γ x, permLambda γ λ)` fails on `{0,2,4}`.
  - `threeK1Cliques`, `threeK1Auto`, `threeK1X`, `threeK1Lam`, `threeK1_binary_symmetry_ce`: on
    `3 K_1` (`k = 2`, `c ≡ 1`, `C' = {{0}}`), binary `(x, λ)` satisfies `IsZigBaseStarBinarySol`
    while `(permVec γ x, permLambda γ λ)` fails `IsZigBaseStarSol`.
- **Connectivity cut (`\eqref{eq:connectivity_cut}`):**
  - `c4DisjointUnionGraph`, `c4DisjointUnionLam`, `c4DisjointUnion_connectivity_cut_ce`: on
    `C_4 ⊔ C_4` (`k = 2`, `c ≡ 1`), `∅` is an optimal `2`-cut (cost `0`) whereas `xi = 2 > 0`.
  - `c4PlusK1Graph`, `c4PlusK1Cliques`, `c4PlusK1Lam`, `c4PlusK1_connectivity_cut_ce`: on
    `C_4 ⊔ K_1` (`k = 3`, `c ≡ 1`) with `remainingComponents G ∅ = 2 < 3` and `xi = 2`,
    `IsZigBaseStarSol` attains objective `0 < 2`.

## Source correspondence

- Section 3.1, Proposition 3.
- Section 3.2, Proposition 5 and Appendix A.
- Section 3.3, Connectivity Cut (`\eqref{eq:connectivity_cut}`).

## Formalization Notes

Provides compiling finite-graph counterexamples for all three statement discrepancies documented in
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2602_04984

open scoped BigOperators

section CounterexampleHelpers

private lemma isZigBaseStarSol_of_support {V : Type*} [Fintype V] [DecidableEq V]
    {C' : Finset (Finset V)} {k : ℕ} {x : V → ℝ} {lam : Finset V → ℝ}
    (supp : Finset (Finset V)) (hsupp_ne : ∀ S ∈ supp, S.Nonempty)
    (hzero : ∀ S : Finset V, S ∉ supp → lam S = 0)
    (hx01 : ∀ v : V, x v = 0 ∨ x v = 1) (hnn : ∀ S ∈ supp, 0 ≤ lam S)
    (hcard : (k : ℝ) ≤ ∑ S ∈ supp, lam S)
    (hv : ∀ v : V, 1 ≤ ∑ S ∈ supp.filter (v ∈ ·), lam S + x v)
    (hC : ∀ C ∈ C', ∑ S ∈ supp.filter (fun S ↦ (S ∩ C).Nonempty), lam S ≤ 1) :
    IsZigBaseStarSol C' k x lam := by
  have hemp : lam ∅ = 0 := hzero ∅ fun h ↦ Finset.not_nonempty_empty (hsupp_ne ∅ h)
  have hnn_all : ∀ S ∈ nonemptySubsets V, 0 ≤ lam S := fun S _ ↦ by
    by_cases hS : S ∈ supp
    · exact hnn S hS
    · rw [hzero S hS]
  have hsum_all : ∑ S ∈ nonemptySubsets V, lam S = ∑ S ∈ supp, lam S :=
    (Finset.sum_subset (fun S hS ↦ mem_nonemptySubsets_iff.mpr (hsupp_ne S hS))
      fun S _ hS ↦ hzero S hS).symm
  have hsum_v : ∀ v : V, ∑ S ∈ vertexSubsets v, lam S = ∑ S ∈ supp.filter (v ∈ ·), lam S :=
    fun v ↦ (Finset.sum_subset (fun S hS ↦ mem_vertexSubsets_iff.mpr (Finset.mem_filter.mp hS).2)
      fun S hSv hSn ↦ hzero S fun hSs ↦
        hSn (Finset.mem_filter.mpr ⟨hSs, mem_vertexSubsets_iff.mp hSv⟩)).symm
  have hsum_C : ∀ C : Finset V,
      ∑ S ∈ intersectingSubsets C, lam S = ∑ S ∈ supp.filter (fun S ↦ (S ∩ C).Nonempty), lam S :=
    fun C ↦ (Finset.sum_subset
      (fun S hS ↦ mem_intersectingSubsets_iff.mpr
        ⟨hsupp_ne S (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩)
      fun S hSC hSn ↦ hzero S fun hSs ↦ hSn (Finset.mem_filter.mpr
        ⟨hSs, (mem_intersectingSubsets_iff.mp hSC).2⟩)).symm
  refine ⟨hemp, hx01, hnn_all, hsum_all ▸ hcard, fun v ↦ ?_, fun C hCC' ↦ ?_⟩
  · rw [hsum_v v]; exact hv v
  · rw [hsum_C C]; exact hC C hCC'


private lemma not_isComponentDisconnectingSet_empty {V : Type*} (G : SimpleGraph V) :
    ¬ IsComponentDisconnectingSet G ∅ := by
  rw [isComponentDisconnectingSet_iff]
  rintro ⟨u, _, v, _, hr, hnr⟩
  exact hnr (hr.map (⟨fun w ↦ ⟨w, Finset.notMem_empty w⟩, fun hadj ↦ hadj⟩ :
    G →g remainingGraph G ∅))

private lemma four_cycle_single_cut_reachable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a₀ a₁ a₂ a₃ x u v : V}
    (h01 : G.Adj a₀ a₁) (h12 : G.Adj a₁ a₂) (h23 : G.Adj a₂ a₃) (h30 : G.Adj a₃ a₀)
    (h02 : a₀ ≠ a₂) (h13 : a₁ ≠ a₃)
    (huS : u ∈ ({a₀, a₁, a₂, a₃} : Finset V)) (hvS : v ∈ ({a₀, a₁, a₂, a₃} : Finset V))
    (hu : u ∉ ({x} : Finset V)) (hv : v ∉ ({x} : Finset V)) :
    (remainingGraph G {x}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  have reach_anc : ∀ {r : V} (hr : r ∉ ({x} : Finset V)),
      (∀ {w : V} (hw : w ∉ ({x} : Finset V)), w ∈ ({a₀, a₁, a₂, a₃} : Finset V) →
        (remainingGraph G {x}).Reachable ⟨w, hw⟩ ⟨r, hr⟩) →
      (remainingGraph G {x}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := fun hr hall ↦
    (hall hu huS).trans (hall hv hvS).symm
  by_cases hx0 : x = a₀
  · have h1 : a₁ ∉ ({x} : Finset V) :=
      fun h ↦ h01.ne (hx0.symm.trans (Finset.mem_singleton.mp h).symm)
    have h2 : a₂ ∉ ({x} : Finset V) :=
      fun h ↦ h02 (hx0.symm.trans (Finset.mem_singleton.mp h).symm)
    have h3 : a₃ ∉ ({x} : Finset V) :=
      fun h ↦ h30.ne ((Finset.mem_singleton.mp h).trans hx0)
    refine reach_anc h2 fun {w} hw hwS ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
    rcases hwS with hwa | hwa | hwa | hwa <;> subst w
    · exact absurd (hx0 ▸ Finset.mem_singleton_self a₀) hw
    · exact SimpleGraph.Adj.reachable (show (remainingGraph G {x}).Adj ⟨a₁, hw⟩ ⟨a₂, h2⟩ from h12)
    · exact .refl _
    · exact SimpleGraph.Adj.reachable
        (show (remainingGraph G {x}).Adj ⟨a₃, hw⟩ ⟨a₂, h2⟩ from h23.symm)
  · have h0 : a₀ ∉ ({x} : Finset V) := fun h ↦ hx0 (Finset.mem_singleton.mp h).symm
    refine reach_anc h0 fun {w} hw hwS ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
    rcases hwS with hwa | hwa | hwa | hwa <;> subst w
    · exact .refl _
    · exact SimpleGraph.Adj.reachable
        (show (remainingGraph G {x}).Adj ⟨a₁, hw⟩ ⟨a₀, h0⟩ from h01.symm)
    · by_cases hx1 : x = a₁
      · have h3 : a₃ ∉ ({x} : Finset V) :=
          fun h ↦ h13 (hx1.symm.trans (Finset.mem_singleton.mp h).symm)
        exact (SimpleGraph.Adj.reachable
          (show (remainingGraph G {x}).Adj ⟨a₂, hw⟩ ⟨a₃, h3⟩ from h23)).trans
          (SimpleGraph.Adj.reachable
            (show (remainingGraph G {x}).Adj ⟨a₃, h3⟩ ⟨a₀, h0⟩ from h30))
      · have h1 : a₁ ∉ ({x} : Finset V) := fun h ↦ hx1 (Finset.mem_singleton.mp h).symm
        exact (SimpleGraph.Adj.reachable
          (show (remainingGraph G {x}).Adj ⟨a₂, hw⟩ ⟨a₁, h1⟩ from h12.symm)).trans
          (SimpleGraph.Adj.reachable
            (show (remainingGraph G {x}).Adj ⟨a₁, h1⟩ ⟨a₀, h0⟩ from h01.symm))
    · exact SimpleGraph.Adj.reachable (show (remainingGraph G {x}).Adj ⟨a₃, hw⟩ ⟨a₀, h0⟩ from h30)

private lemma xi_const_one_eq_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (hno1 : ∀ x : Fin n, ¬ IsComponentDisconnectingSet G {x})
    {D₀ : Finset (Fin n)} (hD₀card : D₀.card = 2)
    (hD₀_disc : IsComponentDisconnectingSet G D₀) :
    (∀ D : Finset (Fin n), IsComponentDisconnectingSet G D → 2 ≤ D.card) ∧
      xi G (fun _ ↦ 1) = 2 := by
  have hcard : ∀ D : Finset (Fin n), IsComponentDisconnectingSet G D → 2 ≤ D.card := by
    intro D hD; by_contra! hlt; interval_cases hc : D.card
    · exact not_isComponentDisconnectingSet_empty G (Finset.card_eq_zero.mp hc ▸ hD)
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
      exact hno1 x hD
  refine ⟨hcard, le_antisymm ?_ ?_⟩
  · have hle := xi_le_cutCost_of_nonneg (fun _ ↦ zero_le_one) hD₀_disc
    rwa [cutCost_const_one, hD₀card, Nat.cast_ofNat] at hle
  · rw [xi_def]
    refine le_csInf ⟨cutCost (fun _ ↦ 1) D₀, D₀, hD₀_disc, rfl⟩ ?_
    rintro _ ⟨D, hD, rfl⟩; rw [cutCost_const_one]; exact_mod_cast hcard D hD

private lemma five_cycle_indep_card_le_two {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hInd : G.IsIndepSet (S : Set V)) {a₀ a₁ a₂ a₃ a₄ : V}
    (h01 : G.Adj a₀ a₁) (h12 : G.Adj a₁ a₂) (h23 : G.Adj a₂ a₃) (h34 : G.Adj a₃ a₄)
    (h40 : G.Adj a₄ a₀) :
    (S ∩ ({a₀, a₁, a₂, a₃, a₄} : Finset V)).card ≤ 2 := by
  have pair_le : ∀ {u v : V}, G.Adj u v → (S ∩ ({u, v} : Finset V)).card ≤ 1 := fun {u v} huv ↦ by
    by_cases hu : u ∈ S
    · have hv : v ∉ S := fun hv ↦ hInd hu hv huv.ne huv
      refine (Finset.card_le_card (s := _) (t := {u}) fun w hw ↦ ?_).trans (by simp)
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with rfl | hw'
      · exact Finset.mem_singleton_self _
      · exact absurd (Finset.mem_singleton.mp hw' ▸ (Finset.mem_inter.mp hw).1) hv
    · refine (Finset.card_le_card (s := _) (t := {v}) fun w hw ↦ ?_).trans (by simp)
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with rfl | hw'
      · exact absurd (Finset.mem_inter.mp hw).1 hu
      · exact hw'
  by_cases h4 : a₄ ∈ S
  · have h0 : a₀ ∉ S := fun h0 ↦ hInd h4 h0 h40.ne h40
    have h3 : a₃ ∉ S := fun h3 ↦ hInd h3 h4 h34.ne h34
    have hsub : S ∩ {a₀, a₁, a₂, a₃, a₄} ⊆ (S ∩ {a₁, a₂}) ∪ {a₄} := fun w hw ↦ by
      obtain ⟨hwS, hw5⟩ := Finset.mem_inter.mp hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw5
      rcases hw5 with rfl | rfl | rfl | rfl | rfl
      · exact absurd hwS h0
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwS, by simp⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwS, by simp⟩)
      · exact absurd hwS h3
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (pair_le h12) (Finset.card_singleton _).le))
  · have hsub : S ∩ {a₀, a₁, a₂, a₃, a₄} ⊆ (S ∩ {a₀, a₁}) ∪ (S ∩ {a₂, a₃}) := fun w hw ↦ by
      obtain ⟨hwS, hw5⟩ := Finset.mem_inter.mp hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw5
      rcases hw5 with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwS, by simp⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwS, by simp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwS, by simp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwS, by simp⟩)
      · exact absurd hwS h4
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (pair_le h01) (pair_le h23)))

private lemma clique_card_le_two_of_two_blocks {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 10 ≤ n)
    (hcross : ∀ u v : Fin n, u.1 < 5 → 5 ≤ v.1 → v.1 < 10 → ¬ G.Adj u v)
    (htriL : ∀ a b d : Fin 5, ¬ (G.Adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ ∧
      G.Adj ⟨b.1, by omega⟩ ⟨d.1, by omega⟩ ∧ G.Adj ⟨a.1, by omega⟩ ⟨d.1, by omega⟩))
    (htriR : ∀ a b d : Fin 5, ¬ (G.Adj ⟨a.1 + 5, by omega⟩ ⟨b.1 + 5, by omega⟩ ∧
      G.Adj ⟨b.1 + 5, by omega⟩ ⟨d.1 + 5, by omega⟩ ∧
      G.Adj ⟨a.1 + 5, by omega⟩ ⟨d.1 + 5, by omega⟩))
    {C : Finset (Fin n)} (hC : G.IsClique (C : Set (Fin n))) :
    (C.filter fun i : Fin n ↦ i.1 < 10).card ≤ 2 := by
  by_contra! hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hTcard
  have huF := Finset.mem_filter.mp (hTsub (by simp : u ∈ {u, v, w}))
  have hvF := Finset.mem_filter.mp (hTsub (by simp : v ∈ {u, v, w}))
  have hwF := Finset.mem_filter.mp (hTsub (by simp : w ∈ {u, v, w}))
  have hadj_uv := hC huF.1 hvF.1 huv
  have hadj_vw := hC hvF.1 hwF.1 hvw
  have hadj_uw := hC huF.1 hwF.1 huw
  by_cases hu5 : u.1 < 5
  · have hv5 : v.1 < 5 := by by_contra h; exact hcross u v hu5 (by omega) hvF.2 hadj_uv
    have hw5 : w.1 < 5 := by by_contra h; exact hcross u w hu5 (by omega) hwF.2 hadj_uw
    exact htriL ⟨u.1, hu5⟩ ⟨v.1, hv5⟩ ⟨w.1, hw5⟩ ⟨hadj_uv, hadj_vw, hadj_uw⟩
  · have hv5 : 5 ≤ v.1 := by by_contra h; exact hcross v u (by omega) (by omega) huF.2 hadj_uv.symm
    have hw5 : 5 ≤ w.1 := by by_contra h; exact hcross w u (by omega) (by omega) huF.2 hadj_uw.symm
    have hu_eq : (⟨u.1 - 5 + 5, by omega⟩ : Fin n) = u := Fin.ext (by simp; omega)
    have hv_eq : (⟨v.1 - 5 + 5, by omega⟩ : Fin n) = v := Fin.ext (by simp; omega)
    have hw_eq : (⟨w.1 - 5 + 5, by omega⟩ : Fin n) = w := Fin.ext (by simp; omega)
    exact htriR ⟨u.1 - 5, by omega⟩ ⟨v.1 - 5, by omega⟩ ⟨w.1 - 5, by omega⟩
      ⟨by simpa [hu_eq, hv_eq] using hadj_uv, by simpa [hv_eq, hw_eq] using hadj_vw,
       by simpa [hu_eq, hw_eq] using hadj_uw⟩

end CounterexampleHelpers

/-! ## Section 1: Counterexamples for the Relaxed Inequality Model `\zigbases` -/

section ZigBaseStarCounterexamples

/-- Adjacency bitmask for the 15-vertex counterexample graph `zigStarCeGraph`. -/
def zigStarCeMask (u : Fin 15) : ℕ :=
  match u.1 with
  | 0 => 1042 | 1 => 1029 | 2 => 1034 | 3 => 1044 | 4 => 1033
  | 5 => 2624 | 6 => 2208 | 7 => 2368 | 8 => 2688 | 9 => 2336
  | 10 => 4127 | 11 => 17376 | 12 => 9216 | 13 => 20480 | 14 => 10240
  | _ => 0

/-- Connected 15-vertex graph consisting of two 5-cycles `0..4` and `5..9`, apex buffers `10`
(adjacent to `0..4` and `12`) and `11` (adjacent to `5..9` and `14`), and path `12-13-14`. -/
def zigStarCeGraph : SimpleGraph (Fin 15) := maskGraph zigStarCeMask

/-- Decidable adjacency on `zigStarCeGraph`. -/
instance instDecidableRelZigStarCeGraphAdj : DecidableRel zigStarCeGraph.Adj :=
  maskGraphDecidable zigStarCeMask

private def zigStarCeNbrs (u : Fin 15) : List (Fin 15) :=
  match u.1 with
  | 0 => [1, 4, 10] | 1 => [0, 2, 10] | 2 => [1, 3, 10]
  | 3 => [2, 4, 10] | 4 => [0, 3, 10] | 5 => [6, 9, 11]
  | 6 => [5, 7, 11] | 7 => [6, 8, 11] | 8 => [7, 9, 11]
  | 9 => [5, 8, 11] | 10 => [0, 1, 2, 3, 4, 12]
  | 11 => [5, 6, 7, 8, 9, 14] | 12 => [10, 13]
  | 13 => [12, 14] | 14 => [11, 13] | _ => []

private lemma zigStarCeNbrs_iff :
    ∀ u v : Fin 15, v ∈ zigStarCeNbrs u ↔ zigStarCeGraph.Adj u v := by
  intro u; fin_cases u <;> decide

private def zigStarCePrio (u : Fin 15) : ℕ :=
  match u.1 with
  | 12 => 0 | 13 => 1 | 14 => 2 | 10 => 3 | 11 => 4 | k => k + 5

/-- Strictly positive vertex costs on `zigStarCeGraph`: `1` on `0..11` and `100` on `12..14`. -/
noncomputable def zigStarCeCost (v : Fin 15) : ℝ := if v.1 < 12 then 1 else 100

lemma zigStarCeCost_def : zigStarCeCost = fun v : Fin 15 ↦ if v.1 < 12 then 1 else 100 := (rfl)

@[simp, grind =]
lemma zigStarCeCost_apply (v : Fin 15) : zigStarCeCost v = if v.1 < 12 then 1 else 100 := (rfl)

/-- Binary vertex vector on `zigStarCeGraph` selecting `0..11` (`x_v = 1`) and keeping `12..14`. -/
noncomputable def zigStarCeX (v : Fin 15) : ℝ := if v.1 < 12 then 1 else 0

lemma zigStarCeX_def : zigStarCeX = fun v : Fin 15 ↦ if v.1 < 12 then 1 else 0 := (rfl)

@[simp, grind =]
lemma zigStarCeX_apply (v : Fin 15) : zigStarCeX v = if v.1 < 12 then 1 else 0 := (rfl)

/-- Fractional cluster weights on `zigStarCeGraph`: `1` on `{12, 13, 14}` and `1 / 2` on each
singleton `{i}` with `i < 10`. -/
noncomputable def zigStarCeLam (S : Finset (Fin 15)) : ℝ :=
  if S = {12, 13, 14} then 1 else if ∃ i : Fin 15, i.1 < 10 ∧ S = {i} then 1 / 2 else 0

lemma zigStarCeLam_def : zigStarCeLam = fun S : Finset (Fin 15) ↦
    if S = {12, 13, 14} then 1 else if ∃ i : Fin 15, i.1 < 10 ∧ S = {i} then 1 / 2 else 0 := (rfl)

@[simp, grind =]
lemma zigStarCeLam_apply (S : Finset (Fin 15)) :
    zigStarCeLam S = if S = {12, 13, 14} then 1
      else if ∃ i : Fin 15, i.1 < 10 ∧ S = {i} then 1 / 2 else 0 := (rfl)

/-- On the connected 15-vertex graph `zigStarCeGraph` with strictly positive vertex costs
`zigStarCeCost` and `C' = allCliques zigStarCeGraph`, the `6`-VCP is feasible and every `6`-vertex
cut has cost `≥ 100`, whereas `(zigStarCeX, zigStarCeLam)` satisfies `IsZigBaseStarSol` with
objective `12 < 100` and `zigStarCeX` does not induce a `6`-vertex cut. -/
theorem zigStarCe_counterexample :
    zigStarCeGraph.Connected ∧
    (∀ v : Fin 15, 0 < zigStarCeCost v) ∧
    (∃ V₀ : Finset (Fin 15), IsKVertexCut zigStarCeGraph 6 V₀) ∧
    (∀ V₀ : Finset (Fin 15), IsKVertexCut zigStarCeGraph 6 V₀ → 100 ≤ cutCost zigStarCeCost V₀) ∧
    IsZigBaseStarSol (allCliques zigStarCeGraph) 6 zigStarCeX zigStarCeLam ∧
    ∑ v : Fin 15, zigStarCeCost v * zigStarCeX v = 12 ∧
    ¬ IsKVertexCut zigStarCeGraph 6 (Finset.univ.filter fun v ↦ zigStarCeX v = 1) := by
  have hconn : zigStarCeGraph.Connected := by
    have h14 : zigStarCeGraph.Reachable 14 12 :=
      (SimpleGraph.Adj.reachable (by decide : zigStarCeGraph.Adj 14 13)).trans
        (SimpleGraph.Adj.reachable (by decide))
    have h10 : zigStarCeGraph.Reachable 10 12 := SimpleGraph.Adj.reachable (by decide)
    have h11 : zigStarCeGraph.Reachable 11 12 :=
      (SimpleGraph.Adj.reachable (by decide : zigStarCeGraph.Adj 11 14)).trans h14
    have h04 : ∀ w : Fin 15, w.1 < 5 → zigStarCeGraph.Adj w 10 := by decide
    have h59 : ∀ w : Fin 15, 5 ≤ w.1 → w.1 < 10 → zigStarCeGraph.Adj w 11 := by decide
    have hreach12 : ∀ w : Fin 15, zigStarCeGraph.Reachable w 12 := fun w ↦ by
      by_cases hw5 : w.1 < 5
      · exact (SimpleGraph.Adj.reachable (h04 w hw5)).trans h10
      · by_cases hw10 : w.1 < 10
        · exact (SimpleGraph.Adj.reachable (h59 w (by omega) hw10)).trans h11
        · have hcases : w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 ∨ w = 14 := by
            rcases (by omega : w.1 = 10 ∨ w.1 = 11 ∨ w.1 = 12 ∨ w.1 = 13 ∨ w.1 = 14) with
              h | h | h | h | h
            · exact .inl (Fin.ext h)
            · exact .inr (.inl (Fin.ext h))
            · exact .inr (.inr (.inl (Fin.ext h)))
            · exact .inr (.inr (.inr (.inl (Fin.ext h))))
            · exact .inr (.inr (.inr (.inr (Fin.ext h))))
          rcases hcases with rfl | rfl | rfl | rfl | rfl
          · exact h10
          · exact h11
          · exact .refl _
          · exact SimpleGraph.Adj.reachable (by decide)
          · exact h14
    exact ⟨fun u v ↦ (hreach12 u).trans (hreach12 v).symm⟩
  let cutFeas : Finset (Fin 15) := {1, 3, 4, 10, 6, 8, 9, 11, 13}
  have hfeas_cut : IsKVertexCut zigStarCeGraph 6 cutFeas := by
    rw [isKVertexCut_iff, remainingComponents_eq_compRootsList zigStarCeNbrs_iff zigStarCePrio
      (cut := fun u ↦ decide (u ∈ cutFeas)) (by simp) 0 (by decide)]
    decide
  have hcost_pos : ∀ v : Fin 15, 0 < zigStarCeCost v := fun v ↦ by
    rw [zigStarCeCost_apply]; split_ifs <;> norm_num
  have hmin_cut : ∀ V₀ : Finset (Fin 15), IsKVertexCut zigStarCeGraph 6 V₀ →
      100 ≤ cutCost zigStarCeCost V₀ := by
    intro V₀ hcut
    by_cases hpath : (12 : Fin 15) ∈ V₀ ∨ (13 : Fin 15) ∈ V₀ ∨ (14 : Fin 15) ∈ V₀
    · rcases hpath with h12 | h13 | h14
      · exact (by simp [zigStarCeCost_apply] : (100 : ℝ) ≤ zigStarCeCost 12).trans
          (Finset.single_le_sum (fun v _ ↦ (hcost_pos v).le) h12)
      · exact (by simp [zigStarCeCost_apply] : (100 : ℝ) ≤ zigStarCeCost 13).trans
          (Finset.single_le_sum (fun v _ ↦ (hcost_pos v).le) h13)
      · exact (by simp [zigStarCeCost_apply] : (100 : ℝ) ≤ zigStarCeCost 14).trans
          (Finset.single_le_sum (fun v _ ↦ (hcost_pos v).le) h14)
    · exfalso; push Not at hpath; obtain ⟨h12, h13, h14⟩ := hpath
      classical
      let H := remainingGraph zigStarCeGraph V₀
      have : Finite H.ConnectedComponent := Finite.of_surjective _ fun C ↦ C.exists_rep
      let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
      rw [isKVertexCut_iff, remainingComponents_def, Nat.card_eq_fintype_card] at hcut
      let pick : H.ConnectedComponent → Fin 15 := fun C ↦ C.exists_rep.choose.1
      have hpick_spec : ∀ C : H.ConnectedComponent,
          H.connectedComponentMk C.exists_rep.choose = C := fun C ↦ C.exists_rep.choose_spec
      have hpick_inj : Function.Injective pick := fun C₁ C₂ hEq ↦ by
        rw [← hpick_spec C₁, ← hpick_spec C₂, Subtype.ext hEq]
      let S : Finset (Fin 15) := Finset.univ.image pick
      have hScard : 6 ≤ S.card := by
        simpa [S, Finset.card_image_of_injective _ hpick_inj] using hcut
      have hSind : zigStarCeGraph.IsIndepSet (S : Set (Fin 15)) := by
        intro u hu v hv huv hadj
        obtain ⟨C₁, _, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨C₂, _, rfl⟩ := Finset.mem_image.mp hv
        have hadjH : H.Adj C₁.exists_rep.choose C₂.exists_rep.choose := hadj
        have hCeq : C₁ = C₂ := by
          rw [← hpick_spec C₁, ← hpick_spec C₂]
          exact SimpleGraph.ConnectedComponent.eq.mpr hadjH.reachable
        exact huv (congrArg pick hCeq)
      have hleft : (S ∩ ({0, 1, 2, 3, 4} : Finset (Fin 15))).card ≤ 2 :=
        five_cycle_indep_card_le_two hSind (by decide) (by decide) (by decide) (by decide)
          (by decide)
      have hright : (S ∩ ({5, 6, 7, 8, 9} : Finset (Fin 15))).card ≤ 2 :=
        five_cycle_indep_card_le_two hSind (by decide) (by decide) (by decide) (by decide)
          (by decide)
      have htail : (S ∩ ({10, 11, 12, 13, 14} : Finset (Fin 15))).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
        obtain ⟨huS, huT⟩ := Finset.mem_inter.mp hu
        obtain ⟨hvS, hvT⟩ := Finset.mem_inter.mp hv
        obtain ⟨C₁, _, hC₁⟩ := Finset.mem_image.mp huS
        obtain ⟨C₂, _, hC₂⟩ := Finset.mem_image.mp hvS
        have hreach12 : ∀ z : ↑((V₀ : Set (Fin 15))ᶜ),
            z.1 ∈ ({10, 11, 12, 13, 14} : Finset (Fin 15)) → H.Reachable z ⟨12, h12⟩ := by
          intro ⟨z, hz⟩ hzT
          have hz13 : H.Reachable ⟨13, h13⟩ ⟨12, h12⟩ := SimpleGraph.Adj.reachable
            (show H.Adj ⟨13, h13⟩ ⟨12, h12⟩ from (by decide : zigStarCeGraph.Adj 13 12))
          have hz14 : H.Reachable ⟨14, h14⟩ ⟨12, h12⟩ := (SimpleGraph.Adj.reachable
            (show H.Adj ⟨14, h14⟩ ⟨13, h13⟩ from (by decide : zigStarCeGraph.Adj 14 13))).trans hz13
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzT
          rcases hzT with rfl | rfl | rfl | rfl | rfl
          · exact SimpleGraph.Adj.reachable
              (show H.Adj ⟨10, hz⟩ ⟨12, h12⟩ from (by decide : zigStarCeGraph.Adj 10 12))
          · exact (SimpleGraph.Adj.reachable
              (show H.Adj ⟨11, hz⟩ ⟨14, h14⟩ from (by decide : zigStarCeGraph.Adj 11 14))).trans
              hz14
          · exact .refl _
          · exact hz13
          · exact hz14
        have h1 := hreach12 C₁.exists_rep.choose (by dsimp [pick] at hC₁; rwa [hC₁])
        have h2 := hreach12 C₂.exists_rep.choose (by dsimp [pick] at hC₂; rwa [hC₂])
        have hCeq : C₁ = C₂ := by
          rw [← hpick_spec C₁, ← hpick_spec C₂]
          exact SimpleGraph.ConnectedComponent.sound (h1.trans h2.symm)
        rw [← hC₁, ← hC₂, hCeq]
      have hpart : ∀ w : Fin 15, w ∈ ({0, 1, 2, 3, 4} : Finset (Fin 15)) ∨
          w ∈ ({5, 6, 7, 8, 9} : Finset (Fin 15)) ∨
          w ∈ ({10, 11, 12, 13, 14} : Finset (Fin 15)) := by decide
      have hunion : S ⊆ (S ∩ {0, 1, 2, 3, 4}) ∪ (S ∩ {5, 6, 7, 8, 9}) ∪
          (S ∩ {10, 11, 12, 13, 14}) := fun w hw ↦ by
        rcases hpart w with h | h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, h⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, h⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, h⟩)
      have hle5 := (Finset.card_le_card hunion).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hleft hright)) htail))
      omega
  have hsol : IsZigBaseStarSol (allCliques zigStarCeGraph) 6 zigStarCeX zigStarCeLam := by
    let sings : Finset (Finset (Fin 15)) :=
      (Finset.univ.filter fun i : Fin 15 ↦ i.1 < 10).image fun i ↦ ({i} : Finset (Fin 15))
    let supp : Finset (Finset (Fin 15)) := insert {12, 13, 14} sings
    have h12_not_sings : ({12, 13, 14} : Finset (Fin 15)) ∉ sings := fun hm ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      have := congrArg Finset.card hi; simp at this
    have hsings_val : ∀ S ∈ sings, zigStarCeLam S = 1 / 2 := fun S hS ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
      have hne : ({i} : Finset (Fin 15)) ≠ {12, 13, 14} := fun h ↦ by
        have := congrArg Finset.card h; simp at this
      have hex : ∃ j : Fin 15, j.1 < 10 ∧ ({i} : Finset (Fin 15)) = {j} :=
        ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
      rw [zigStarCeLam_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hex).elim]
    refine isZigBaseStarSol_of_support supp
      (fun S hS ↦ (Finset.mem_insert.mp hS).elim (fun h ↦ by simp [h])
        fun hS' ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS'; simp)
      (fun S hS ↦ by
        rw [zigStarCeLam_apply]; split_ifs with h1 h2
        · exact absurd (h1 ▸ Finset.mem_insert_self _ _) hS
        · obtain ⟨i, hi, rfl⟩ := h2
          exact absurd (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)) hS
        · rfl)
      (fun v ↦ by rw [zigStarCeX_apply]; split_ifs <;> simp)
      (fun S hS ↦ (Finset.mem_insert.mp hS).elim (fun h ↦ by simp [h, zigStarCeLam_apply])
        fun hS' ↦ by rw [hsings_val S hS']; norm_num)
      (?_) (?_) (?_)
    · rw [Finset.sum_insert h12_not_sings, Finset.sum_congr rfl fun S hS ↦ hsings_val S hS,
        Finset.sum_const]
      have hcard_sings : sings.card = 10 := by
        rw [Finset.card_image_of_injective _ fun _ _ h ↦ Finset.singleton_injective h]; decide
      rw [hcard_sings]; simp [zigStarCeLam_apply]; norm_num
    · intro v
      have hnn_f : ∀ S ∈ supp.filter (v ∈ ·), 0 ≤ zigStarCeLam S := fun S hS ↦
        (Finset.mem_insert.mp (Finset.mem_filter.mp hS).1).elim
          (fun h ↦ by simp [h, zigStarCeLam_apply])
          fun hS' ↦ by rw [hsings_val S hS']; norm_num
      by_cases hv12 : v.1 < 12
      · have hsum_nn := Finset.sum_nonneg hnn_f
        simp only [zigStarCeX_apply, hv12, ↓reduceIte]; linarith
      · have hv_mem : v ∈ ({12, 13, 14} : Finset (Fin 15)) := by fin_cases v <;> simp_all
        have hge1 := Finset.single_le_sum hnn_f
          (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hv_mem⟩)
        simp only [zigStarCeLam_apply, ↓reduceIte, zigStarCeX_apply, hv12] at hge1 ⊢; linarith
    · intro C hCmem
      have hC := mem_allCliques_iff.mp hCmem
      have hnadj12 : ∀ u ∈ ({12, 13, 14} : Finset (Fin 15)), ∀ i : Fin 15,
          i.1 < 10 → u ≠ i ∧ ¬ zigStarCeGraph.Adj u i := by decide
      by_cases hhit : (({12, 13, 14} : Finset (Fin 15)) ∩ C).Nonempty
      · obtain ⟨u, hu⟩ := hhit
        obtain ⟨hu12, huC⟩ := Finset.mem_inter.mp hu
        have hsub : supp.filter (fun S ↦ (S ∩ C).Nonempty) ⊆ {{12, 13, 14}} := fun S hS ↦ by
          obtain ⟨hSs, w, hw⟩ := Finset.mem_filter.mp hS
          rcases Finset.mem_insert.mp hSs with rfl | hS'
          · exact Finset.mem_singleton_self _
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS'
            obtain ⟨hw_i, hwC⟩ := Finset.mem_inter.mp hw
            rw [Finset.mem_singleton.mp hw_i] at hwC
            have hn := hnadj12 u hu12 i (Finset.mem_filter.mp hi).2
            exact absurd (hC huC hwC hn.1) hn.2
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun S hS _ ↦ ?_).trans
          (by simp [zigStarCeLam_apply])
        rw [Finset.mem_singleton.mp hS]; simp [zigStarCeLam_apply]
      · have hsub : supp.filter (fun S ↦ (S ∩ C).Nonempty) ⊆
            (C.filter fun i : Fin 15 ↦ i.1 < 10).image fun i ↦ ({i} : Finset (Fin 15)) := by
          intro S hS
          obtain ⟨hSs, w, hw⟩ := Finset.mem_filter.mp hS
          rcases Finset.mem_insert.mp hSs with rfl | hS'
          · exact absurd ⟨w, hw⟩ hhit
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS'
            obtain ⟨hw_i, hwC⟩ := Finset.mem_inter.mp hw
            rw [Finset.mem_singleton.mp hw_i] at hwC
            exact Finset.mem_image.mpr
              ⟨i, Finset.mem_filter.mpr ⟨hwC, (Finset.mem_filter.mp hi).2⟩, rfl⟩
        have hle_img := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := zigStarCeLam)
          fun S hS _ ↦ by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
            rw [hsings_val {i} (Finset.mem_image.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩, rfl⟩)]
            norm_num
        have heq_img : ∑ S ∈ (C.filter fun i : Fin 15 ↦ i.1 < 10).image
              (fun i ↦ ({i} : Finset _)), zigStarCeLam S =
            ((C.filter fun i : Fin 15 ↦ i.1 < 10).card : ℝ) * (1 / 2) := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h,
            Finset.sum_congr rfl fun i hi ↦ hsings_val {i} (Finset.mem_image.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩, rfl⟩),
            Finset.sum_const, nsmul_eq_mul]
        have hcard2 : ((C.filter fun i : Fin 15 ↦ i.1 < 10).card : ℝ) ≤ 2 := by
          exact_mod_cast clique_card_le_two_of_two_blocks (by omega)
            (fun u ↦ by fin_cases u <;> decide) (fun a ↦ by fin_cases a <;> decide)
            (fun a ↦ by fin_cases a <;> decide) hC
        linarith
  have hobj : ∑ v : Fin 15, zigStarCeCost v * zigStarCeX v = 12 := by
    have hterm : ∀ v : Fin 15, zigStarCeCost v * zigStarCeX v = if v.1 < 12 then 1 else 0 :=
      fun v ↦ by rw [zigStarCeCost_apply, zigStarCeX_apply]; split_ifs <;> norm_num
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const]
    rw [show (Finset.univ.filter fun v : Fin 15 ↦ v.1 < 12).card = 12 by decide]; norm_num
  have hnot_cut : ¬ IsKVertexCut zigStarCeGraph 6
      (Finset.univ.filter fun v : Fin 15 ↦ zigStarCeX v = 1) := by
    let cut12 : Finset (Fin 15) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}
    have hfilt : (Finset.univ.filter fun v : Fin 15 ↦ zigStarCeX v = 1) = cut12 := by
      have h2 : ∀ v : Fin 15, v.1 < 12 ↔ v ∈ cut12 := by decide
      ext v
      have h1 : zigStarCeX v = 1 ↔ v.1 < 12 := by
        rw [zigStarCeX_apply]; split_ifs with h <;> simp [h]
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ v), h1, h2 v]
    have hle1 : remainingComponents zigStarCeGraph cut12 ≤ 1 := by
      have h12 : (12 : Fin 15) ∉ cut12 := by decide
      have h13 : (13 : Fin 15) ∉ cut12 := by decide
      have h14 : (14 : Fin 15) ∉ cut12 := by decide
      have hcov : ∀ u : Fin 15, (hu : u ∉ cut12) →
          ∃ r ∈ ({12} : Finset (Fin 15)), ∃ hr : r ∉ cut12,
            (remainingGraph zigStarCeGraph cut12).Reachable ⟨u, hu⟩ ⟨r, hr⟩ := by
        intro u hu
        have hu12 : ¬ u.1 < 12 := fun h ↦ hu (by revert u h; decide)
        refine ⟨12, Finset.mem_singleton_self _, h12, ?_⟩
        have hr13 : (remainingGraph zigStarCeGraph cut12).Reachable ⟨13, h13⟩ ⟨12, h12⟩ :=
          SimpleGraph.Adj.reachable
            (show (remainingGraph zigStarCeGraph cut12).Adj ⟨13, h13⟩ ⟨12, h12⟩ from
              (by decide : zigStarCeGraph.Adj 13 12))
        fin_cases u <;> try (exfalso; exact hu12 (by decide))
        · exact .refl _
        · exact hr13
        · exact (SimpleGraph.Adj.reachable
            (show (remainingGraph zigStarCeGraph cut12).Adj ⟨14, h14⟩ ⟨13, h13⟩ from
              (by decide : zigStarCeGraph.Adj 14 13))).trans hr13
      exact (remainingComponents_le_of_hubCover hcov).trans (Finset.card_singleton _).le
    rw [hfilt, isKVertexCut_iff]; omega
  exact ⟨hconn, hcost_pos, ⟨_, hfeas_cut⟩, hmin_cut, hsol, hobj, hnot_cut⟩

/-- Adjacency bitmask for `C_5 ⊔ C_5` on `Fin 10` (`c5DisjointUnionGraph`). -/
def c5DisjointUnionMask (u : Fin 10) : ℕ :=
  match u.1 with
  | 0 => 18 | 1 => 5 | 2 => 10 | 3 => 20 | 4 => 9
  | 5 => 576 | 6 => 160 | 7 => 320 | 8 => 640 | 9 => 288 | _ => 0

/-- Disjoint union `C_5 ⊔ C_5` on `Fin 10` (`0..4` and `5..9`). -/
def c5DisjointUnionGraph : SimpleGraph (Fin 10) := maskGraph c5DisjointUnionMask

/-- Decidable adjacency on `c5DisjointUnionGraph`. -/
instance instDecidableRelC5DisjointUnionGraphAdj : DecidableRel c5DisjointUnionGraph.Adj :=
  maskGraphDecidable c5DisjointUnionMask

/-- On `C_5 ⊔ C_5`, no `5`-vertex cut exists (`α(C_5 ⊔ C_5) = 4 < 5`), yet `IsZigBaseStarSol`
with `C' = allCliques` is feasible at `x ≡ 1` and singleton weights `1 / 2`. -/
theorem c5DisjointUnion_infeasible_yet_zigBaseStar_feasible :
    (¬ ∃ V₀ : Finset (Fin 10), IsKVertexCut c5DisjointUnionGraph 5 V₀) ∧
    IsZigBaseStarSol (allCliques c5DisjointUnionGraph) 5 (fun _ ↦ 1)
      (fun S ↦ if S.card = 1 then 1 / 2 else 0) := by
  refine ⟨fun hex ↦ ?_, ?_⟩
  · obtain ⟨S, hInd, hScard⟩ := exists_isKVertexCut_iff_exists_isNIndepSet.mp hex
    have hleft : (S ∩ ({0, 1, 2, 3, 4} : Finset (Fin 10))).card ≤ 2 :=
      five_cycle_indep_card_le_two hInd (by decide) (by decide) (by decide) (by decide) (by decide)
    have hright : (S ∩ ({5, 6, 7, 8, 9} : Finset (Fin 10))).card ≤ 2 :=
      five_cycle_indep_card_le_two hInd (by decide) (by decide) (by decide) (by decide) (by decide)
    have hpart : ∀ w : Fin 10, w ∈ ({0, 1, 2, 3, 4} : Finset (Fin 10)) ∨
        w ∈ ({5, 6, 7, 8, 9} : Finset (Fin 10)) := by decide
    have hunion : S ⊆ (S ∩ {0, 1, 2, 3, 4}) ∪ (S ∩ {5, 6, 7, 8, 9}) := fun w hw ↦
      (hpart w).elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, h⟩))
        fun h ↦ Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, h⟩)
    have hle4 := (Finset.card_le_card hunion).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hleft hright))
    omega
  · let supp : Finset (Finset (Fin 10)) := Finset.univ.image fun i : Fin 10 ↦ ({i} : Finset _)
    refine isZigBaseStarSol_of_support supp
      (fun S hS ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS; simp)
      (fun S hS ↦ by
        split_ifs with hc
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
          exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hS
        · rfl)
      (fun _ ↦ .inr rfl)
      (fun S hS ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS; norm_num)
      (?_) (fun v ↦ ?_) (fun C hCmem ↦ ?_)
    · rw [Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]; norm_num
    · have hnn : ∀ S ∈ supp.filter (v ∈ ·), (0 : ℝ) ≤ if S.card = 1 then 1 / 2 else 0 :=
        fun _ _ ↦ by split_ifs <;> norm_num
      linarith [Finset.sum_nonneg hnn]
    · have hC := mem_allCliques_iff.mp hCmem
      have hsub : supp.filter (fun S ↦ (S ∩ C).Nonempty) ⊆
          C.image fun i ↦ ({i} : Finset (Fin 10)) := fun S hS ↦ by
        obtain ⟨hSs, w, hw⟩ := Finset.mem_filter.mp hS
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hSs
        obtain ⟨hwi, hwC⟩ := Finset.mem_inter.mp hw
        exact Finset.mem_image.mpr ⟨i, Finset.mem_singleton.mp hwi ▸ hwC, rfl⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun S : Finset (Fin 10) ↦ if S.card = 1 then (1 / 2 : ℝ) else 0)
        fun S _ _ ↦ by split_ifs <;> norm_num
      have heq : ∑ S ∈ C.image (fun i ↦ ({i} : Finset (Fin 10))),
          (if S.card = 1 then (1 / 2 : ℝ) else 0) = (C.card : ℝ) * (1 / 2) := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
        simp [Finset.sum_const, nsmul_eq_mul]
      have hfilt : C.filter (fun i : Fin 10 ↦ i.1 < 10) = C :=
        Finset.filter_true_of_mem fun i _ ↦ i.2
      have hcard2 : (C.card : ℝ) ≤ 2 := by
        have hc := clique_card_le_two_of_two_blocks le_rfl (fun u ↦ by fin_cases u <;> decide)
          (fun a ↦ by fin_cases a <;> decide) (fun a ↦ by fin_cases a <;> decide) hC
        rw [hfilt] at hc; exact_mod_cast hc
      linarith

/-- Adjacency bitmask for `P_3 ⊔ K_1` on `Fin 4` (`p3PlusK1Graph`). -/
def p3PlusK1Mask (u : Fin 4) : ℕ :=
  match u.1 with
  | 0 => 2 | 1 => 5 | 2 => 2 | _ => 0

/-- Graph `P_3 ⊔ K_1` on `Fin 4` with edges `0-1`, `1-2` and isolated vertex `3`. -/
def p3PlusK1Graph : SimpleGraph (Fin 4) := maskGraph p3PlusK1Mask

/-- Decidable adjacency on `p3PlusK1Graph`. -/
instance instDecidableRelP3PlusK1GraphAdj : DecidableRel p3PlusK1Graph.Adj :=
  maskGraphDecidable p3PlusK1Mask

/-- Edge-covering clique family `{{0, 1}, {1, 2}}` of `p3PlusK1Graph`. -/
def p3PlusK1Cliques : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}}

lemma p3PlusK1Cliques_def :
    p3PlusK1Cliques = ({{0, 1}, {1, 2}} : Finset (Finset (Fin 4))) := (rfl)

/-- Cluster weights on `p3PlusK1Graph`: `1` on `{0, 1, 2}` and `2` on `{3}`. -/
noncomputable def p3PlusK1Lam (S : Finset (Fin 4)) : ℝ :=
  if S = {0, 1, 2} then 1 else if S = {3} then 2 else 0

lemma p3PlusK1Lam_def : p3PlusK1Lam = fun S : Finset (Fin 4) ↦
    if S = {0, 1, 2} then 1 else if S = {3} then 2 else 0 := (rfl)

@[simp, grind =]
lemma p3PlusK1Lam_apply (S : Finset (Fin 4)) :
    p3PlusK1Lam S = if S = {0, 1, 2} then 1 else if S = {3} then 2 else 0 := (rfl)

private def p3PlusK1Nbrs (u : Fin 4) : List (Fin 4) :=
  match u.1 with
  | 0 => [1] | 1 => [0, 2] | 2 => [1] | _ => []

private lemma p3PlusK1Nbrs_iff :
    ∀ u v : Fin 4, v ∈ p3PlusK1Nbrs u ↔ p3PlusK1Graph.Adj u v := by decide

/-- On `P_3 ⊔ K_1` (`k = 3`, `c ≡ 1`) with edge-covering cliques `{{0, 1}, {1, 2}}`, `{1}` is an
optimal `3`-vertex cut of cost `1` (`∅` is not a `3`-cut), whereas `(0, p3PlusK1Lam)` satisfies
`IsZigBaseStarSol` with cost `0 < 1`. -/
theorem p3PlusK1_counterexample :
    IsEdgeCoveringCliques p3PlusK1Graph p3PlusK1Cliques ∧
    IsOptKVertexCut p3PlusK1Graph (fun _ ↦ 1) 3 {1} ∧
    cutCost (fun _ ↦ 1) ({1} : Finset (Fin 4)) = 1 ∧
    IsZigBaseStarSol p3PlusK1Cliques 3 (fun _ ↦ 0) p3PlusK1Lam ∧
    ∑ _ : Fin 4, (1 : ℝ) * (0 : ℝ) = 0 ∧
    ¬ IsKVertexCut p3PlusK1Graph 3 ∅ := by
  have hC' : IsEdgeCoveringCliques p3PlusK1Graph p3PlusK1Cliques :=
    ⟨fun C hC a ha b hb hab ↦ by revert C hC a ha b hb hab; decide,
     fun u v huv ↦ by revert u v huv; decide⟩
  have hnot_empty : ¬ IsKVertexCut p3PlusK1Graph 3 ∅ := by
    rw [isKVertexCut_iff, remainingComponents_eq_compRootsList p3PlusK1Nbrs_iff (fun u ↦ u.1)
      (cut := fun _ ↦ false) (by simp) 2 (by decide)]
    decide
  have hcut1 : IsKVertexCut p3PlusK1Graph 3 {1} := by
    rw [isKVertexCut_iff, remainingComponents_eq_compRootsList p3PlusK1Nbrs_iff (fun u ↦ u.1)
      (cut := fun u ↦ decide (u ∈ ({1} : Finset (Fin 4)))) (by simp) 1 (by decide)]
    decide
  have hopt : IsOptKVertexCut p3PlusK1Graph (fun _ ↦ 1) 3 {1} :=
    ⟨hcut1, fun V₀' hcut' ↦ by
      rw [cutCost_const_one, cutCost_const_one]
      have hne : V₀'.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦ hnot_empty (he ▸ hcut')
      exact_mod_cast hne.card_pos⟩
  have hsol : IsZigBaseStarSol p3PlusK1Cliques 3 (fun _ ↦ 0) p3PlusK1Lam := by
    let supp : Finset (Finset (Fin 4)) := {{0, 1, 2}, {3}}
    have h3ne : ({3} : Finset (Fin 4)) ≠ {0, 1, 2} := by decide
    refine isZigBaseStarSol_of_support supp (by decide)
      (fun S hS ↦ by
        rw [p3PlusK1Lam_apply]; split_ifs with h1 h2
        · exact absurd (h1 ▸ Finset.mem_insert_self _ _) hS
        · exact absurd (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hS
        · rfl)
      (fun _ ↦ .inl rfl)
      (fun S _ ↦ by rw [p3PlusK1Lam_apply]; split_ifs <;> norm_num)
      (by rw [Finset.sum_pair h3ne.symm]; simp [p3PlusK1Lam_apply, h3ne]; norm_num)
      (fun v ↦ by
        have hnn : ∀ S ∈ supp.filter (fun S ↦ v ∈ S), 0 ≤ p3PlusK1Lam S := fun S _ ↦ by
          rw [p3PlusK1Lam_apply]; split_ifs <;> norm_num
        by_cases hv : v ∈ ({0, 1, 2} : Finset (Fin 4))
        · have hge := Finset.single_le_sum hnn
            (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hv⟩)
          have h1 : p3PlusK1Lam {0, 1, 2} = 1 := by simp [p3PlusK1Lam_apply]
          linarith
        · have hv3 : v ∈ ({3} : Finset (Fin 4)) := by fin_cases v <;> simp_all
          have hge := Finset.single_le_sum hnn
            (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hv3⟩)
          have h2 : p3PlusK1Lam {3} = 2 := by simp [p3PlusK1Lam_apply, h3ne]
          linarith)
      (fun C hC ↦ ?_)
    have hsub : supp.filter (fun S ↦ (S ∩ C).Nonempty) ⊆ {{0, 1, 2}} := by
      revert C hC; decide
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ ↦ by
      rw [p3PlusK1Lam_apply]; split_ifs <;> norm_num).trans (by simp [p3PlusK1Lam_apply])
  exact ⟨hC', hopt, by simp [cutCost_def], hsol, by simp, hnot_empty⟩

end ZigBaseStarCounterexamples

/-! ## Section 2: Counterexamples for Full `(x, λ)` Automorphism Invariance -/

section SymmetryCounterexamples

/-- Complete tripartite graph `K_{2,2,2}` on `Fin 6` with color classes `{0, 1}`, `{2, 3}`,
`{4, 5}`. -/
def k222Graph : SimpleGraph (Fin 6) where
  Adj u v := u.1 / 2 ≠ v.1 / 2
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Decidable adjacency on `k222Graph`. -/
instance instDecidableRelK222GraphAdj : DecidableRel k222Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 / 2 ≠ v.1 / 2))

@[simp, grind =]
lemma k222Graph_adj (u v : Fin 6) : k222Graph.Adj u v ↔ u.1 / 2 ≠ v.1 / 2 := Iff.rfl

/-- Vertex-and-edge-covering clique family on `k222Graph`: `{0, 2, 4}` together with all 12
2-element edge cliques `{u, v}`. -/
def k222Cliques : Finset (Finset (Fin 6)) :=
  insert {0, 2, 4}
    (((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 6 × Fin 6 ↦ p.1.1 / 2 < p.2.1 / 2).image
      fun p ↦ ({p.1, p.2} : Finset (Fin 6)))

lemma k222Cliques_def : k222Cliques = insert {0, 2, 4}
    (((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 6 × Fin 6 ↦ p.1.1 / 2 < p.2.1 / 2).image
      fun p ↦ ({p.1, p.2} : Finset (Fin 6))) := (rfl)

/-- Graph automorphism of `k222Graph` swapping `0 ↔ 1` and `2 ↔ 3` while fixing `4` and `5`. -/
def k222Auto : k222Graph ≃g k222Graph where
  toEquiv := Equiv.swap 0 1 * Equiv.swap 2 3
  map_rel_iff' := by decide

/-- Fractional cluster weights on `k222Graph`: `1 / 2` on `{1}, {3}, {4}, {5}` and `0` elsewhere.
-/
noncomputable def k222Lam (S : Finset (Fin 6)) : ℝ :=
  if S ∈ ({{1}, {3}, {4}, {5}} : Finset (Finset (Fin 6))) then 1 / 2 else 0

lemma k222Lam_def : k222Lam = fun S : Finset (Fin 6) ↦
    if S ∈ ({{1}, {3}, {4}, {5}} : Finset (Finset (Fin 6))) then 1 / 2 else 0 := (rfl)

@[simp, grind =]
lemma k222Lam_apply (S : Finset (Fin 6)) :
    k222Lam S = if S ∈ ({{1}, {3}, {4}, {5}} : Finset (Finset (Fin 6))) then 1 / 2 else 0 := (rfl)

/-- On `K_{2,2,2}` (`k = 2`, `c ≡ 1`) with vertex-and-edge-covering cliques `k222Cliques` and cost
automorphism `k222Auto`, `(fun _ ↦ 1, k222Lam)` satisfies `IsZigBaseStarSol` whereas its
automorphism image `(permVec k222Auto.toEquiv (fun _ ↦ 1), permLambda k222Auto.toEquiv k222Lam)`
violates `IsZigBaseStarSol`. -/
theorem k222_symmetry_counterexample :
    IsVertexAndEdgeCoveringCliques k222Graph k222Cliques ∧
    IsCostAutomorphism k222Graph (fun _ ↦ 1) k222Auto ∧
    IsZigBaseStarSol k222Cliques 2 (fun _ ↦ 1) k222Lam ∧
    ¬ IsZigBaseStarSol k222Cliques 2
      (permVec k222Auto.toEquiv (fun _ ↦ 1)) (permLambda k222Auto.toEquiv k222Lam) := by
  have hC' : IsVertexAndEdgeCoveringCliques k222Graph k222Cliques :=
    ⟨⟨fun C hC a ha b hb hab ↦ by revert C hC a ha b hb hab; decide,
      fun u v huv ↦ by revert u v huv; decide⟩, fun v ↦ by revert v; decide⟩
  have hauto : IsCostAutomorphism k222Graph (fun _ ↦ 1) k222Auto :=
    isCostAutomorphism_iff.mpr fun _ ↦ rfl
  have hsol : IsZigBaseStarSol k222Cliques 2 (fun _ ↦ 1) k222Lam := by
    let supp : Finset (Finset (Fin 6)) := {{1}, {3}, {4}, {5}}
    refine isZigBaseStarSol_of_support supp (by decide)
      (fun S hS ↦ by dsimp only [supp] at hS; simp only [k222Lam_apply, hS, ↓reduceIte])
      (fun _ ↦ .inr rfl)
      (fun S hS ↦ by
        dsimp only [supp] at hS; simp only [k222Lam_apply, hS, ↓reduceIte]; norm_num)
      (by
        have hsum : ∑ S ∈ supp, k222Lam S = ∑ _ ∈ supp, (1 / 2 : ℝ) :=
          Finset.sum_congr rfl fun S hS ↦ by
            dsimp only [supp] at hS; simp only [k222Lam_apply, hS, ↓reduceIte]
        rw [hsum, Finset.sum_const, show supp.card = 4 by decide]; norm_num)
      (fun v ↦ by
        have hnn : ∀ S ∈ supp.filter (v ∈ ·), 0 ≤ k222Lam S := fun S _ ↦ by
          rw [k222Lam_apply]; split_ifs <;> norm_num
        linarith [Finset.sum_nonneg hnn])
      (fun C hC ↦ ?_)
    rw [k222Cliques_def] at hC
    rcases Finset.mem_insert.mp hC with rfl | hCedge
    · have hf : supp.filter (fun S ↦ (S ∩ {0, 2, 4}).Nonempty) = {{4}} := by decide
      rw [hf]; simp [k222Lam_apply]; norm_num
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hCedge
      have hsing_supp : ∀ S ∈ supp, ∃ z : Fin 6, S = {z} := by decide
      have hsub : supp.filter (fun S ↦ (S ∩ {p.1, p.2}).Nonempty) ⊆ {{p.1}, {p.2}} := by
        intro S hS
        obtain ⟨hSs, w, hw⟩ := Finset.mem_filter.mp hS
        obtain ⟨z, rfl⟩ := hsing_supp S hSs
        obtain ⟨hwz, hwp⟩ := Finset.mem_inter.mp hw
        rw [Finset.mem_singleton.mp hwz] at hwp
        rcases Finset.mem_insert.mp hwp with rfl | hzp
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (by simp [Finset.mem_singleton.mp hzp])
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := k222Lam) fun S _ _ ↦ by
        rw [k222Lam_apply]; split_ifs <;> norm_num
      have hle2 : ∑ S ∈ ({{p.1}, {p.2}} : Finset (Finset (Fin 6))), k222Lam S ≤
          ∑ _ ∈ ({{p.1}, {p.2}} : Finset (Finset (Fin 6))), (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun S _ ↦ by rw [k222Lam_apply]; split_ifs <;> norm_num
      rw [Finset.sum_const, nsmul_eq_mul] at hle2
      have hc : (({{p.1}, {p.2}} : Finset (Finset (Fin 6))).card : ℝ) ≤ 2 := by
        exact_mod_cast Finset.card_insert_le {p.1} {{p.2}}
      linarith
  have hfail : ¬ IsZigBaseStarSol k222Cliques 2
      (permVec k222Auto.toEquiv (fun _ ↦ 1)) (permLambda k222Auto.toEquiv k222Lam) := by
    rintro ⟨_, _, hnn, _, _, hC⟩
    have hl0 : permLambda k222Auto.toEquiv k222Lam {0} = 1 / 2 := by
      rw [permLambda_apply, show ({0} : Finset (Fin 6)).map k222Auto.toEquiv.symm.toEmbedding =
        {1} by decide, k222Lam_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    have hl2 : permLambda k222Auto.toEquiv k222Lam {2} = 1 / 2 := by
      rw [permLambda_apply, show ({2} : Finset (Fin 6)).map k222Auto.toEquiv.symm.toEmbedding =
        {3} by decide, k222Lam_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    have hl4 : permLambda k222Auto.toEquiv k222Lam {4} = 1 / 2 := by
      rw [permLambda_apply, show ({4} : Finset (Fin 6)).map k222Auto.toEquiv.symm.toEmbedding =
        {4} by decide, k222Lam_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    have hsub : ({{0}, {2}, {4}} : Finset (Finset (Fin 6))) ⊆
        intersectingSubsets ({0, 2, 4} : Finset (Fin 6)) := by
      intro S hS; rw [mem_intersectingSubsets_iff]; revert S hS; decide
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun S hSC _ ↦
      hnn S (mem_nonemptySubsets_iff.mpr (mem_intersectingSubsets_iff.mp hSC).1)).trans
      (hC {0, 2, 4} (by rw [k222Cliques_def]; exact Finset.mem_insert_self _ _))
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hle
    linarith
  exact ⟨hC', hauto, hsol, hfail⟩

/-- Edge-covering singleton clique family `{{0}}` on the edgeless graph `⊥ : SimpleGraph (Fin 3)`.
-/
def threeK1Cliques : Finset (Finset (Fin 3)) := {{0}}

lemma threeK1Cliques_def : threeK1Cliques = ({{0}} : Finset (Finset (Fin 3))) := (rfl)

/-- Graph automorphism swapping `0 ↔ 1` on `⊥ : SimpleGraph (Fin 3)`. -/
def threeK1Auto : (⊥ : SimpleGraph (Fin 3)) ≃g (⊥ : SimpleGraph (Fin 3)) where
  toEquiv := Equiv.swap 0 1
  map_rel_iff' := Iff.rfl

/-- Binary cut indicator `(1, 0, 0)` on `Fin 3`. -/
noncomputable def threeK1X (v : Fin 3) : ℝ := if v = 0 then 1 else 0

lemma threeK1X_def : threeK1X = fun v : Fin 3 ↦ if v = 0 then 1 else 0 := (rfl)

@[simp, grind =]
lemma threeK1X_apply (v : Fin 3) : threeK1X v = if v = 0 then 1 else 0 := (rfl)

/-- Binary cluster weights on `Fin 3`: `1` on `{1}` and `{1, 2}`, `0` elsewhere. -/
noncomputable def threeK1Lam (S : Finset (Fin 3)) : ℝ := if S = {1} ∨ S = {1, 2} then 1 else 0

lemma threeK1Lam_def :
    threeK1Lam = fun S : Finset (Fin 3) ↦ if S = {1} ∨ S = {1, 2} then 1 else 0 := (rfl)

@[simp, grind =]
lemma threeK1Lam_apply (S : Finset (Fin 3)) :
    threeK1Lam S = if S = {1} ∨ S = {1, 2} then 1 else 0 := (rfl)

/-- On `3 K_1` (`k = 2`, `c ≡ 1`, `C' = {{0}}`), `(threeK1X, threeK1Lam)` is a binary solution
satisfying both `IsZigBaseStarBinarySol` and `IsZigBaseStarSol`, whereas its image under the cost
automorphism `threeK1Auto` violates `IsZigBaseStarSol` (and hence `IsZigBaseStarBinarySol`). -/
theorem threeK1_binary_symmetry_ce :
    IsEdgeCoveringCliques (⊥ : SimpleGraph (Fin 3)) threeK1Cliques ∧
    IsCostAutomorphism (⊥ : SimpleGraph (Fin 3)) (fun _ ↦ 1) threeK1Auto ∧
    IsZigBaseStarBinarySol threeK1Cliques 2 threeK1X threeK1Lam ∧
    IsZigBaseStarSol threeK1Cliques 2 threeK1X threeK1Lam ∧
    ¬ IsZigBaseStarSol threeK1Cliques 2
      (permVec threeK1Auto.toEquiv threeK1X) (permLambda threeK1Auto.toEquiv threeK1Lam) ∧
    ¬ IsZigBaseStarBinarySol threeK1Cliques 2
      (permVec threeK1Auto.toEquiv threeK1X) (permLambda threeK1Auto.toEquiv threeK1Lam) := by
  have hC' : IsEdgeCoveringCliques (⊥ : SimpleGraph (Fin 3)) threeK1Cliques :=
    ⟨fun C hC a ha b hb hab ↦ by revert C hC a ha b hb hab; decide, fun _ _ h ↦ h.elim⟩
  have hauto : IsCostAutomorphism (⊥ : SimpleGraph (Fin 3)) (fun _ ↦ 1) threeK1Auto :=
    isCostAutomorphism_iff.mpr fun _ ↦ rfl
  have hsol : IsZigBaseStarSol threeK1Cliques 2 threeK1X threeK1Lam := by
    let supp : Finset (Finset (Fin 3)) := {{1}, {1, 2}}
    refine isZigBaseStarSol_of_support supp (by decide)
      (fun S hS ↦ by
        rw [threeK1Lam_apply]; split_ifs with h
        · rcases h with rfl | rfl <;> simp [supp] at hS
        · rfl)
      (fun v ↦ by rw [threeK1X_apply]; split_ifs <;> simp)
      (fun S _ ↦ by rw [threeK1Lam_apply]; split_ifs <;> norm_num)
      (by rw [Finset.sum_pair (by decide)]; simp [threeK1Lam_apply]; norm_num)
      (fun v ↦ by
        have hnn : ∀ S ∈ supp.filter (fun S ↦ v ∈ S), 0 ≤ threeK1Lam S := fun S _ ↦ by
          rw [threeK1Lam_apply]; split_ifs <;> norm_num
        by_cases hv0 : v = 0
        · subst hv0
          have hsum_nn := Finset.sum_nonneg hnn
          simp only [threeK1X_apply, ↓reduceIte]; linarith
        · have hv12 : v ∈ ({1, 2} : Finset (Fin 3)) := by fin_cases v <;> simp_all
          have hge := Finset.single_le_sum hnn
            (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hv12⟩)
          have h1 : threeK1Lam {1, 2} = 1 := by simp [threeK1Lam_apply]
          simp only [threeK1X_apply, hv0, ↓reduceIte]; linarith)
      (fun C hC ↦ by
        rw [threeK1Cliques_def] at hC; rw [Finset.mem_singleton.mp hC]
        have hf : supp.filter (fun S ↦ (S ∩ {0}).Nonempty) = ∅ := by decide
        rw [hf]; norm_num)
  have hbin : IsZigBaseStarBinarySol threeK1Cliques 2 threeK1X threeK1Lam := by
    rw [isZigBaseStarBinarySol_def]
    refine ⟨hsol.1, hsol.2.1, fun S _ ↦ ?_, hsol.2.2.2.1, hsol.2.2.2.2.1, hsol.2.2.2.2.2⟩
    rw [threeK1Lam_apply]; split_ifs <;> simp
  have hfail : ¬ IsZigBaseStarSol threeK1Cliques 2
      (permVec threeK1Auto.toEquiv threeK1X) (permLambda threeK1Auto.toEquiv threeK1Lam) := by
    rintro ⟨_, _, hnn, _, _, hC⟩
    have hl0 : permLambda threeK1Auto.toEquiv threeK1Lam {0} = 1 := by
      rw [permLambda_apply, show ({0} : Finset (Fin 3)).map threeK1Auto.toEquiv.symm.toEmbedding =
        {1} by decide, threeK1Lam_apply]; simp
    have hl02 : permLambda threeK1Auto.toEquiv threeK1Lam {0, 2} = 1 := by
      rw [permLambda_apply, show ({0, 2} : Finset (Fin 3)).map
        threeK1Auto.toEquiv.symm.toEmbedding = {1, 2} by decide, threeK1Lam_apply]; simp
    have hsub : ({{0}, {0, 2}} : Finset (Finset (Fin 3))) ⊆
        intersectingSubsets ({0} : Finset (Fin 3)) := by
      intro S hS; rw [mem_intersectingSubsets_iff]; revert S hS; decide
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun S hSC _ ↦
      hnn S (mem_nonemptySubsets_iff.mpr (mem_intersectingSubsets_iff.mp hSC).1)).trans
      (hC {0} (by rw [threeK1Cliques_def]; exact Finset.mem_singleton_self _))
    rw [Finset.sum_pair (by decide)] at hle; linarith
  have hfail_bin : ¬ IsZigBaseStarBinarySol threeK1Cliques 2
      (permVec threeK1Auto.toEquiv threeK1X) (permLambda threeK1Auto.toEquiv threeK1Lam) := by
    rw [isZigBaseStarBinarySol_def]
    rintro ⟨h0, hx, hl01, hc, hv, hC⟩
    exact hfail ⟨h0, hx, fun S hS ↦ (hl01 S hS).elim (·.ge) (· ▸ zero_le_one), hc, hv, hC⟩
  exact ⟨hC', hauto, hbin, hsol, hfail, hfail_bin⟩

end SymmetryCounterexamples

/-! ## Section 3: Counterexamples for the Unconditional Connectivity Cut -/

section ConnectivityCutCounterexamples

/-- Adjacency bitmask for `C_4 ⊔ C_4` on `Fin 8` (`c4DisjointUnionGraph`). -/
def c4DisjointUnionMask (u : Fin 8) : ℕ :=
  match u.1 with
  | 0 => 10 | 1 => 5 | 2 => 10 | 3 => 5
  | 4 => 160 | 5 => 80 | 6 => 160 | 7 => 80 | _ => 0

/-- Disjoint union `C_4 ⊔ C_4` on `Fin 8` (`0-1-2-3-0` and `4-5-6-7-4`). -/
def c4DisjointUnionGraph : SimpleGraph (Fin 8) := maskGraph c4DisjointUnionMask

/-- Decidable adjacency on `c4DisjointUnionGraph`. -/
instance instDecidableRelC4DisjointUnionGraphAdj : DecidableRel c4DisjointUnionGraph.Adj :=
  maskGraphDecidable c4DisjointUnionMask

/-- Cluster weights on `C_4 ⊔ C_4` assigning `1` to `{0, 1, 2, 3}` and `{4, 5, 6, 7}`. -/
noncomputable def c4DisjointUnionLam (S : Finset (Fin 8)) : ℝ :=
  if S = {0, 1, 2, 3} ∨ S = {4, 5, 6, 7} then 1 else 0

lemma c4DisjointUnionLam_def : c4DisjointUnionLam = fun S : Finset (Fin 8) ↦
    if S = {0, 1, 2, 3} ∨ S = {4, 5, 6, 7} then 1 else 0 := (rfl)

@[simp, grind =]
lemma c4DisjointUnionLam_apply (S : Finset (Fin 8)) :
    c4DisjointUnionLam S = if S = {0, 1, 2, 3} ∨ S = {4, 5, 6, 7} then 1 else 0 := (rfl)

private def c4DisjointUnionNbrs (u : Fin 8) : List (Fin 8) :=
  match u.1 with
  | 0 => [1, 3] | 1 => [0, 2] | 2 => [1, 3] | 3 => [0, 2]
  | 4 => [5, 7] | 5 => [4, 6] | 6 => [5, 7] | 7 => [4, 6] | _ => []

private lemma c4DisjointUnionNbrs_iff :
    ∀ u v : Fin 8, v ∈ c4DisjointUnionNbrs u ↔ c4DisjointUnionGraph.Adj u v := by
  intro u; fin_cases u <;> decide

/-- On `C_4 ⊔ C_4` (`k = 2`, `c ≡ 1`), `∅` is an optimal `2`-vertex cut of cost `0` and
`IsZigBaseStarEqVertexSol` attains objective `0`, whereas every component-disconnecting set has
cardinality `≥ 2` and `xi = 2 > 0`. -/
theorem c4DisjointUnion_connectivity_cut_ce :
    remainingComponents c4DisjointUnionGraph ∅ = 2 ∧
    IsOptKVertexCut c4DisjointUnionGraph (fun _ ↦ 1) 2 ∅ ∧
    IsZigBaseStarEqVertexSol (allCliques c4DisjointUnionGraph) 2 (fun _ ↦ 0) c4DisjointUnionLam ∧
    (∀ D : Finset (Fin 8), IsComponentDisconnectingSet c4DisjointUnionGraph D → 2 ≤ D.card) ∧
    xi c4DisjointUnionGraph (fun _ ↦ 1) = 2 ∧
    ∑ _ : Fin 8, (1 : ℝ) * (0 : ℝ) < xi c4DisjointUnionGraph (fun _ ↦ 1) := by
  have hcomp : remainingComponents c4DisjointUnionGraph ∅ = 2 := by
    rw [remainingComponents_eq_compRootsList c4DisjointUnionNbrs_iff (fun u ↦ u.1)
      (cut := fun _ ↦ false) (by simp) 2 (by decide)]
    decide
  have hopt : IsOptKVertexCut c4DisjointUnionGraph (fun _ ↦ 1) 2 ∅ :=
    ⟨isKVertexCut_iff.mpr (by omega), fun _ _ ↦ by simp [cutCost_def]⟩
  have hsol : IsZigBaseStarEqVertexSol (allCliques c4DisjointUnionGraph) 2
      (fun _ ↦ 0) c4DisjointUnionLam := by
    let supp : Finset (Finset (Fin 8)) := {{0, 1, 2, 3}, {4, 5, 6, 7}}
    have hnadj_c4 : ∀ u ∈ ({0, 1, 2, 3} : Finset (Fin 8)), ∀ v ∈ ({4, 5, 6, 7} : Finset (Fin 8)),
        u ≠ v ∧ ¬ c4DisjointUnionGraph.Adj u v := by decide
    have h04ne : ({0, 1, 2, 3} : Finset (Fin 8)) ≠ {4, 5, 6, 7} := fun h ↦ by
      have h0 := Finset.ext_iff.mp h 0; simp at h0
    have hbase : IsZigBaseStarSol (allCliques c4DisjointUnionGraph) 2
        (fun _ ↦ 0) c4DisjointUnionLam := by
      refine isZigBaseStarSol_of_support supp
        (fun S hS ↦ (Finset.mem_insert.mp hS).elim
          (fun h ↦ h ▸ ⟨0, by simp⟩) fun h ↦ (Finset.mem_singleton.mp h) ▸ ⟨4, by simp⟩)
        (fun S hS ↦ by
          rw [c4DisjointUnionLam_apply]; split_ifs with h
          · rcases h with rfl | rfl <;> simp [supp] at hS
          · rfl)
        (fun _ ↦ .inl rfl)
        (fun S _ ↦ by rw [c4DisjointUnionLam_apply]; split_ifs <;> norm_num)
        (by rw [Finset.sum_pair h04ne]; simp [c4DisjointUnionLam_apply, h04ne]; norm_num)
        (fun v ↦ by
          have hnn : ∀ S ∈ supp.filter (fun S ↦ v ∈ S), 0 ≤ c4DisjointUnionLam S := fun S _ ↦ by
            rw [c4DisjointUnionLam_apply]; split_ifs <;> norm_num
          by_cases hv : v ∈ ({0, 1, 2, 3} : Finset (Fin 8))
          · have hge := Finset.single_le_sum hnn
              (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hv⟩)
            have h1 : c4DisjointUnionLam {0, 1, 2, 3} = 1 := by simp [c4DisjointUnionLam_apply]
            linarith
          · have hv4 : v ∈ ({4, 5, 6, 7} : Finset (Fin 8)) := by fin_cases v <;> simp_all
            have hge := Finset.single_le_sum hnn
              (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hv4⟩)
            have h1 : c4DisjointUnionLam {4, 5, 6, 7} = 1 := by simp [c4DisjointUnionLam_apply]
            linarith)
        (fun C hCmem ↦ ?_)
      have hC := mem_allCliques_iff.mp hCmem
      by_cases hhit : (({0, 1, 2, 3} : Finset (Fin 8)) ∩ C).Nonempty
      · obtain ⟨u, hu⟩ := hhit; obtain ⟨hu0, huC⟩ := Finset.mem_inter.mp hu
        have hnot2 : ¬ (({4, 5, 6, 7} : Finset (Fin 8)) ∩ C).Nonempty := fun ⟨v, hv⟩ ↦ by
          obtain ⟨hv4, hvC⟩ := Finset.mem_inter.mp hv
          exact (hnadj_c4 u hu0 v hv4).2 (hC huC hvC (hnadj_c4 u hu0 v hv4).1)
        have hsub : supp.filter (fun S ↦ (S ∩ C).Nonempty) ⊆ {{0, 1, 2, 3}} := fun S hS ↦ by
          obtain ⟨hSs, hSC⟩ := Finset.mem_filter.mp hS
          rcases Finset.mem_insert.mp hSs with rfl | h4
          · exact Finset.mem_singleton_self _
          · exact absurd (Finset.mem_singleton.mp h4 ▸ hSC) hnot2
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (f := c4DisjointUnionLam) fun S _ _ ↦ by
          rw [c4DisjointUnionLam_apply]; split_ifs <;> norm_num).trans
          (by rw [Finset.sum_singleton, c4DisjointUnionLam_apply]; simp)
      · have hsub : supp.filter (fun S ↦ (S ∩ C).Nonempty) ⊆ {{4, 5, 6, 7}} := fun S hS ↦ by
          obtain ⟨hSs, hSC⟩ := Finset.mem_filter.mp hS
          exact (Finset.mem_insert.mp hSs).elim (fun h0 ↦ absurd (h0 ▸ hSC) hhit) id
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (f := c4DisjointUnionLam) fun S _ _ ↦ by
          rw [c4DisjointUnionLam_apply]; split_ifs <;> norm_num).trans
          (by rw [Finset.sum_singleton, c4DisjointUnionLam_apply]; simp)
    rw [isZigBaseStarEqVertexSol_def]
    refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, fun v ↦ ?_, hbase.2.2.2.2.2⟩
    have hsum_v : ∑ S ∈ vertexSubsets v, c4DisjointUnionLam S =
        ∑ S ∈ supp.filter (v ∈ ·), c4DisjointUnionLam S :=
      (Finset.sum_subset (fun S hS ↦ mem_vertexSubsets_iff.mpr (Finset.mem_filter.mp hS).2)
        fun S hSv hSn ↦ by
          rw [c4DisjointUnionLam_apply]; split_ifs with h
          · exfalso; refine hSn (Finset.mem_filter.mpr ⟨?_, mem_vertexSubsets_iff.mp hSv⟩)
            rcases h with rfl | rfl <;> simp [supp]
          · rfl).symm
    rw [hsum_v]
    have hdisj : Disjoint ({0, 1, 2, 3} : Finset (Fin 8)) {4, 5, 6, 7} :=
      Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by fin_cases w <;> simp_all
    by_cases hv : v ∈ ({0, 1, 2, 3} : Finset (Fin 8))
    · have hv4 : v ∉ ({4, 5, 6, 7} : Finset (Fin 8)) := Finset.disjoint_left.mp hdisj hv
      have hf : supp.filter (fun S ↦ v ∈ S) = {{0, 1, 2, 3}} := by
        ext S; simp only [supp, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hvS⟩
          · rfl
          · exact absurd hvS hv4
        · rintro rfl; exact ⟨.inl rfl, hv⟩
      rw [hf, Finset.sum_singleton, c4DisjointUnionLam_apply]; simp
    · have hv4 : v ∈ ({4, 5, 6, 7} : Finset (Fin 8)) := by fin_cases v <;> simp_all
      have hf : supp.filter (fun S ↦ v ∈ S) = {{4, 5, 6, 7}} := by
        ext S; simp only [supp, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hvS⟩
          · exact absurd hvS hv
          · rfl
        · rintro rfl; exact ⟨.inr rfl, hv4⟩
      rw [hf, Finset.sum_singleton, c4DisjointUnionLam_apply]; simp
  have hno1 : ∀ x : Fin 8, ¬ IsComponentDisconnectingSet c4DisjointUnionGraph {x} := by
    intro x h; rw [isComponentDisconnectingSet_iff] at h
    obtain ⟨u, hu, v, hv, ⟨w⟩, hnr⟩ := h
    have hstep : ∀ a b : Fin 8, c4DisjointUnionGraph.Adj a b → (a.1 < 4 ↔ b.1 < 4) := by decide
    have hblock : ∀ {a b : Fin 8}, c4DisjointUnionGraph.Walk a b → (a.1 < 4 ↔ b.1 < 4) := by
      intro a b w'; induction w' with
      | nil => exact Iff.rfl
      | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
    have hu_b := hblock w
    by_cases hu4 : u.1 < 4
    · have hv4 : v.1 < 4 := hu_b.mp hu4
      exact hnr (four_cycle_single_cut_reachable (a₀ := 0) (a₁ := 1) (a₂ := 2) (a₃ := 3)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by fin_cases u <;> simp_all) (by fin_cases v <;> simp_all)
        hu hv)
    · have hv4 : ¬ v.1 < 4 := fun hv4 ↦ hu4 (hu_b.mpr hv4)
      exact hnr (four_cycle_single_cut_reachable (a₀ := 4) (a₁ := 5) (a₂ := 6) (a₃ := 7)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by fin_cases u <;> simp_all) (by fin_cases v <;> simp_all)
        hu hv)
  have hD₀ : IsComponentDisconnectingSet c4DisjointUnionGraph {0, 2} := by
    rw [isComponentDisconnectingSet_iff]
    refine ⟨1, by decide, 3, by decide,
      (SimpleGraph.Adj.reachable (by decide : c4DisjointUnionGraph.Adj 1 0)).trans
        (SimpleGraph.Adj.reachable (by decide : c4DisjointUnionGraph.Adj 0 3)), ?_⟩
    rintro ⟨w⟩
    have hadj1 : ∀ z : Fin 8,
        c4DisjointUnionGraph.Adj 1 z → z ∈ ({0, 2} : Finset (Fin 8)) := by decide
    cases w with
    | @cons _ z _ hadj _ => exact z.2 (hadj1 z.1 hadj)
  obtain ⟨hdisc_card, hxi⟩ := xi_const_one_eq_two hno1 (D₀ := {0, 2}) (by decide) hD₀
  exact ⟨hcomp, hopt, hsol, hdisc_card, hxi, by simp [hxi]⟩

/-- Adjacency bitmask for `C_4 ⊔ K_1` on `Fin 5` (`c4PlusK1Graph`). -/
def c4PlusK1Mask (u : Fin 5) : ℕ :=
  match u.1 with
  | 0 => 10 | 1 => 5 | 2 => 10 | 3 => 5 | _ => 0

/-- Graph `C_4 ⊔ K_1` on `Fin 5` (`0-1-2-3-0` and isolated vertex `4`). -/
def c4PlusK1Graph : SimpleGraph (Fin 5) := maskGraph c4PlusK1Mask

/-- Decidable adjacency on `c4PlusK1Graph`. -/
instance instDecidableRelC4PlusK1GraphAdj : DecidableRel c4PlusK1Graph.Adj :=
  maskGraphDecidable c4PlusK1Mask

/-- Edge-covering clique family `{{0, 1}, {1, 2}, {2, 3}, {3, 0}}` on `c4PlusK1Graph`. -/
def c4PlusK1Cliques : Finset (Finset (Fin 5)) := {{0, 1}, {1, 2}, {2, 3}, {3, 0}}

lemma c4PlusK1Cliques_def :
    c4PlusK1Cliques = ({{0, 1}, {1, 2}, {2, 3}, {3, 0}} : Finset (Finset (Fin 5))) := (rfl)

/-- Cluster weights on `C_4 ⊔ K_1`: `1` on `{0, 1, 2, 3}` and `2` on `{4}`. -/
noncomputable def c4PlusK1Lam (S : Finset (Fin 5)) : ℝ :=
  if S = {0, 1, 2, 3} then 1 else if S = {4} then 2 else 0

lemma c4PlusK1Lam_def : c4PlusK1Lam = fun S : Finset (Fin 5) ↦
    if S = {0, 1, 2, 3} then 1 else if S = {4} then 2 else 0 := (rfl)

@[simp, grind =]
lemma c4PlusK1Lam_apply (S : Finset (Fin 5)) :
    c4PlusK1Lam S = if S = {0, 1, 2, 3} then 1 else if S = {4} then 2 else 0 := (rfl)

private def c4PlusK1Nbrs (u : Fin 5) : List (Fin 5) :=
  match u.1 with
  | 0 => [1, 3] | 1 => [0, 2] | 2 => [1, 3] | 3 => [0, 2] | _ => []

private lemma c4PlusK1Nbrs_iff :
    ∀ u v : Fin 5, v ∈ c4PlusK1Nbrs u ↔ c4PlusK1Graph.Adj u v := by decide

/-- On `C_4 ⊔ K_1` (`k = 3`, `c ≡ 1`) with edge-covering cliques `c4PlusK1Cliques`,
`remainingComponents c4PlusK1Graph ∅ = 2 < 3` and `xi = 2`, yet `(0, c4PlusK1Lam)` satisfies
`IsZigBaseStarSol` with objective `0 < 2 = xi`. -/
theorem c4PlusK1_connectivity_cut_ce :
    IsEdgeCoveringCliques c4PlusK1Graph c4PlusK1Cliques ∧
    remainingComponents c4PlusK1Graph ∅ = 2 ∧
    xi c4PlusK1Graph (fun _ ↦ 1) = 2 ∧
    IsZigBaseStarSol c4PlusK1Cliques 3 (fun _ ↦ 0) c4PlusK1Lam ∧
    ∑ _ : Fin 5, (1 : ℝ) * (0 : ℝ) < xi c4PlusK1Graph (fun _ ↦ 1) := by
  have hC' : IsEdgeCoveringCliques c4PlusK1Graph c4PlusK1Cliques :=
    ⟨fun C hC a ha b hb hab ↦ by revert C hC a ha b hb hab; decide,
     fun u v huv ↦ by revert u v huv; decide⟩
  have hcomp : remainingComponents c4PlusK1Graph ∅ = 2 := by
    rw [remainingComponents_eq_compRootsList c4PlusK1Nbrs_iff (fun u ↦ u.1)
      (cut := fun _ ↦ false) (by simp) 2 (by decide)]
    decide
  have hno1 : ∀ x : Fin 5, ¬ IsComponentDisconnectingSet c4PlusK1Graph {x} := by
    intro x h; rw [isComponentDisconnectingSet_iff] at h
    obtain ⟨u, hu, v, hv, ⟨w⟩, hnr⟩ := h
    have hstep : ∀ a b : Fin 5, c4PlusK1Graph.Adj a b → (a = 4 ↔ b = 4) := by decide
    have hiso : ∀ {a b : Fin 5}, c4PlusK1Graph.Walk a b → (a = 4 ↔ b = 4) := by
      intro a b w'; induction w' with
      | nil => exact Iff.rfl
      | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
    have hu_b := hiso w
    by_cases hu4 : u = 4
    · obtain rfl : v = 4 := hu_b.mp hu4; subst hu4; exact hnr (.refl _)
    · have hv4 : v ≠ 4 := fun hv4 ↦ hu4 (hu_b.mpr hv4)
      exact hnr (four_cycle_single_cut_reachable (a₀ := 0) (a₁ := 1) (a₂ := 2) (a₃ := 3)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by fin_cases u <;> simp_all) (by fin_cases v <;> simp_all)
        hu hv)
  have hD₀ : IsComponentDisconnectingSet c4PlusK1Graph {0, 2} := by
    rw [isComponentDisconnectingSet_iff]
    refine ⟨1, by decide, 3, by decide,
      (SimpleGraph.Adj.reachable (by decide : c4PlusK1Graph.Adj 1 0)).trans
        (SimpleGraph.Adj.reachable (by decide : c4PlusK1Graph.Adj 0 3)), ?_⟩
    rintro ⟨w⟩
    have hadj1 : ∀ z : Fin 5, c4PlusK1Graph.Adj 1 z → z ∈ ({0, 2} : Finset (Fin 5)) := by decide
    cases w with
    | @cons _ z _ hadj _ => exact z.2 (hadj1 z.1 hadj)
  obtain ⟨_, hxi⟩ := xi_const_one_eq_two hno1 (D₀ := {0, 2}) (by decide) hD₀
  have hsol : IsZigBaseStarSol c4PlusK1Cliques 3 (fun _ ↦ 0) c4PlusK1Lam := by
    let supp : Finset (Finset (Fin 5)) := {{0, 1, 2, 3}, {4}}
    have h4ne : ({4} : Finset (Fin 5)) ≠ {0, 1, 2, 3} := by decide
    refine isZigBaseStarSol_of_support supp (by decide)
      (fun S hS ↦ by
        rw [c4PlusK1Lam_apply]; split_ifs with h1 h2
        · exact absurd (h1 ▸ Finset.mem_insert_self _ _) hS
        · exact absurd (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hS
        · rfl)
      (fun _ ↦ .inl rfl)
      (fun S _ ↦ by rw [c4PlusK1Lam_apply]; split_ifs <;> norm_num)
      (by rw [Finset.sum_pair h4ne.symm]; simp [c4PlusK1Lam_apply, h4ne]; norm_num)
      (fun v ↦ by
        have hnn : ∀ S ∈ supp.filter (fun S ↦ v ∈ S), 0 ≤ c4PlusK1Lam S := fun S _ ↦ by
          rw [c4PlusK1Lam_apply]; split_ifs <;> norm_num
        by_cases hv : v ∈ ({0, 1, 2, 3} : Finset (Fin 5))
        · have hge := Finset.single_le_sum hnn
            (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hv⟩)
          have h1 : c4PlusK1Lam {0, 1, 2, 3} = 1 := by simp [c4PlusK1Lam_apply]
          linarith
        · have hv4 : v ∈ ({4} : Finset (Fin 5)) := by fin_cases v <;> simp_all
          have hge := Finset.single_le_sum hnn
            (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hv4⟩)
          have h2 : c4PlusK1Lam {4} = 2 := by simp [c4PlusK1Lam_apply, h4ne]
          linarith)
      (fun C hC ↦ ?_)
    have hsub : supp.filter (fun S ↦ (S ∩ C).Nonempty) ⊆ {{0, 1, 2, 3}} := by
      revert C hC; decide
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ ↦ by
      rw [c4PlusK1Lam_apply]; split_ifs <;> norm_num).trans (by simp [c4PlusK1Lam_apply])
  exact ⟨hC', hcomp, hxi, hsol, by simp [hxi]⟩

end ConnectivityCutCounterexamples

end Papers.arxiv_2602_04984
