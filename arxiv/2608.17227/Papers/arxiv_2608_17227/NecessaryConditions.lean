module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Pournader, "Completing the Boundary
   Case of the Mahmoodian-Mirzakhani Conjecture and 117 New Computational 5-Cycle Decompositions
   of Complete Tripartite Graphs", arXiv:2608.17227 (arXiv:2608.17227v1),
   https://arxiv.org/abs/2608.17227v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17227.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Necessary Conditions for 5-Cycle Decompositions of Complete Tripartite Graphs

Formalization of the Mahmoodian–Mirzakhani necessary conditions for $K_{r,s,t}$ to admit a
$5$-cycle decomposition, together with the forced singleton-type edge-counting equations.

## Main declarations

* `Papers.arxiv_2608_17227.partVertexCount`, `Papers.arxiv_2608_17227.singletonPart`: number
  of vertices of a closed walk in each partite set of `completeTripartiteGraph r s t`, and the
  unique singleton part of a $5$-cycle.
* `Papers.arxiv_2608_17227.getVert_injective_of_isCycle_five`,
  `Papers.arxiv_2608_17227.consecutive_parts_ne_of_isCycle_five`,
  `Papers.arxiv_2608_17227.partVertexCount_le_two_of_isCycle_five`,
  `Papers.arxiv_2608_17227.partVertexCount_sum_eq_five_of_isCycle_five`,
  `Papers.arxiv_2608_17227.singletonPart_eq_iff_partVertexCount_eq_one`,
  `Papers.arxiv_2608_17227.partVertexCount_singletonPart`,
  `Papers.arxiv_2608_17227.partVertexCount_of_ne_singletonPart`: vertex-distribution $(2, 2, 1)$
  lemmas for every $5$-cycle in `completeTripartiteGraph r s t`.
* `Papers.arxiv_2608_17227.card_edgesFinset_filter_map_fst_zero_one`,
  `Papers.arxiv_2608_17227.card_edgesFinset_filter_map_fst_zero_two`,
  `Papers.arxiv_2608_17227.card_edgesFinset_filter_map_fst_one_two`: exact bipartite edge counts
  of a $5$-cycle across `AB`, `AC`, and `BC` determined by its singleton part.
* `Papers.arxiv_2608_17227.decompCountA`, `Papers.arxiv_2608_17227.decompCountB`,
  `Papers.arxiv_2608_17227.decompCountC`: counts of $5$-cycles in a decomposition whose
  singleton vertex lies in part `A`, `B`, or `C`.
* `Papers.arxiv_2608_17227.three_mul_decompCountA_add`,
  `Papers.arxiv_2608_17227.decompCountA_add_three_mul`,
  `Papers.arxiv_2608_17227.decompCountA_add_add_three_mul`: the edge-counting linear system
  `3x + y + z = st`, `x + 3y + z = rt`, `x + y + 3z = rs`.
* `Papers.arxiv_2608_17227.decompCountA_eq_forcedSingletonA`,
  `Papers.arxiv_2608_17227.decompCountB_eq_forcedSingletonB`,
  `Papers.arxiv_2608_17227.decompCountC_eq_forcedSingletonC`,
  `Papers.arxiv_2608_17227.four_mul_le_of_isFiveCycleDecomp`,
  `Papers.arxiv_2608_17227.decompCountC_eq_zero_of_boundary`: forced singleton formulas,
  Mahmoodian–Mirzakhani inequalities, and vanishing of `z` on the boundary.
* `Papers.arxiv_2608_17227.mahmoodianMirzakhani_necessary_conditions`: full proof that existence
  of a $5$-cycle decomposition of `completeTripartiteGraph r s t` (for `0 < r, s, t`) implies
  `IsMahmoodianMirzakhaniAdmissible r s t`.

## Source correspondence

Anchored to `tripartite_5_cycle.tex` (arXiv:2608.17227v1):

* Section 1, lines 66–81, equations `(1)`–`(3)`: `mahmoodianMirzakhani_necessary_conditions`.
* Section 1, lines 138–165, equations `(5)`–`(6)`: `three_mul_decompCountA_add`,
  `decompCountA_add_three_mul`, `decompCountA_add_add_three_mul`,
  `decompCountA_eq_forcedSingletonA`, `decompCountB_eq_forcedSingletonB`,
  `decompCountC_eq_forcedSingletonC`, `four_mul_le_of_isFiveCycleDecomp`,
  `decompCountC_eq_zero_of_boundary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17227

open SimpleGraph Finset

section FiveCycleAnalysis

private lemma walk_length_five_exists {V : Type*} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hlen : c.length = 5) :
    ∃ (v₁ v₂ v₃ v₄ : V) (h₀₁ : G.Adj u v₁) (h₁₂ : G.Adj v₁ v₂)
      (h₂₃ : G.Adj v₂ v₃) (h₃₄ : G.Adj v₃ v₄) (h₄₀ : G.Adj v₄ u),
      c = Walk.cons h₀₁ (Walk.cons h₁₂ (Walk.cons h₂₃ (Walk.cons h₃₄ (Walk.cons h₄₀ .nil)))) := by
  cases c with
  | nil => simp at hlen
  | cons h₀₁ c₁ =>
    cases c₁ with
    | nil => simp at hlen
    | cons h₁₂ c₂ =>
      cases c₂ with
      | nil => simp at hlen
      | cons h₂₃ c₃ =>
        cases c₃ with
        | nil => simp at hlen
        | cons h₃₄ c₄ =>
          cases c₄ with
          | nil => simp at hlen
          | cons h₄₀ c₅ =>
            cases c₅ with
            | nil => exact ⟨_, _, _, _, h₀₁, h₁₂, h₂₃, h₃₄, h₄₀, rfl⟩
            | cons _ _ => simp at hlen

/-- The 5 vertices `c.getVert 0, ..., c.getVert 4` of a $5$-cycle are pairwise distinct. -/
theorem getVert_injective_of_isCycle_five {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hlen : c.length = 5) :
    Function.Injective (fun i : Fin 5 ↦ c.getVert i) := by
  intro i j hij
  have hinj := hc.getVert_injOn'
  have hi : (i : ℕ) ≤ c.length - 1 := by omega
  have hj : (j : ℕ) ≤ c.length - 1 := by omega
  exact Fin.ext (hinj hi hj hij)

/-- Consecutive vertices (modulo `5`) of a $5$-cycle in `completeTripartiteGraph r s t` lie in
distinct parts. -/
theorem consecutive_parts_ne_of_isCycle_five {r s t : ℕ}
    {u : Σ i : Fin 3, TripartitePart r s t i}
    {c : (completeTripartiteGraph r s t).Walk u u} (hlen : c.length = 5) (i : Fin 5) :
    (c.getVert i).1 ≠ (c.getVert (i + 1 : Fin 5)).1 := by
  obtain ⟨v₁, v₂, v₃, v₄, h₀₁, h₁₂, h₂₃, h₃₄, h₄₀, rfl⟩ := walk_length_five_exists c hlen
  rw [completeTripartiteGraph_adj] at h₀₁ h₁₂ h₂₃ h₃₄ h₄₀
  fin_cases i
  · exact h₀₁
  · exact h₁₂
  · exact h₂₃
  · exact h₃₄
  · exact h₄₀

/-- Number of vertices of a closed walk `c` in `completeTripartiteGraph r s t` whose part index
equals `p` (counting `c.support.tail`, which visits each vertex of a cycle once). -/
def partVertexCount {r s t : ℕ} {u : Σ i : Fin 3, TripartitePart r s t i}
    (c : (completeTripartiteGraph r s t).Walk u u) (p : Fin 3) : ℕ :=
  c.support.tail.countP (fun v ↦ decide (v.1 = p))

/-- Definitional expansion of `partVertexCount`. -/
theorem partVertexCount_def {r s t : ℕ} {u : Σ i : Fin 3, TripartitePart r s t i}
    (c : (completeTripartiteGraph r s t).Walk u u) (p : Fin 3) :
    partVertexCount c p = c.support.tail.countP (fun v ↦ decide (v.1 = p)) := by
  rfl

/-- The unique part containing only one vertex of a $5$-cycle in `completeTripartiteGraph r s t`
(returning `2` as fallback when the walk is not a $5$-cycle). -/
def singletonPart {r s t : ℕ} {u : Σ i : Fin 3, TripartitePart r s t i}
    (c : (completeTripartiteGraph r s t).Walk u u) : Fin 3 :=
  if partVertexCount c 0 = 1 then 0
  else if partVertexCount c 1 = 1 then 1
  else 2

/-- Definitional expansion of `singletonPart`. -/
theorem singletonPart_def {r s t : ℕ} {u : Σ i : Fin 3, TripartitePart r s t i}
    (c : (completeTripartiteGraph r s t).Walk u u) :
    singletonPart c =
      (if partVertexCount c 0 = 1 then 0
       else if partVertexCount c 1 = 1 then 1
       else 2) := by
  rfl

private def partInd (a b : Fin 3) : ℕ :=
  if a = b then 1 else 0

private def pairPartInd (x y a b : Fin 3) : ℕ :=
  if s(x, y) = s(a, b) then 1 else 0

private lemma partInd_add_le_one {x y q : Fin 3} (hxy : x ≠ y) :
    partInd x q + partInd y q ≤ 1 := by
  fin_cases x <;> fin_cases y <;> fin_cases q <;> simp_all [partInd]

private lemma partInd_add_eq_pairPartInd_zero {x y : Fin 3} (hxy : x ≠ y) :
    partInd x 0 + partInd y 0 = pairPartInd x y 0 1 + pairPartInd x y 0 2 := by
  fin_cases x <;> fin_cases y <;> simp_all [partInd, pairPartInd]

private lemma partInd_add_eq_pairPartInd_one {x y : Fin 3} (hxy : x ≠ y) :
    partInd x 1 + partInd y 1 = pairPartInd x y 0 1 + pairPartInd x y 1 2 := by
  fin_cases x <;> fin_cases y <;> simp_all [partInd, pairPartInd]

private lemma partInd_add_eq_pairPartInd_two {x y : Fin 3} (hxy : x ≠ y) :
    partInd x 2 + partInd y 2 = pairPartInd x y 0 2 + pairPartInd x y 1 2 := by
  fin_cases x <;> fin_cases y <;> simp_all [partInd, pairPartInd]

private lemma partInd_sum_three (p : Fin 3) :
    partInd p 0 + partInd p 1 + partInd p 2 = 1 := by
  fin_cases p <;> decide

private lemma partVertexCount_eq_sum_partInd {r s t : ℕ}
    {u v₁ v₂ v₃ v₄ : Σ i : Fin 3, TripartitePart r s t i}
    {h₀₁ : (completeTripartiteGraph r s t).Adj u v₁}
    {h₁₂ : (completeTripartiteGraph r s t).Adj v₁ v₂}
    {h₂₃ : (completeTripartiteGraph r s t).Adj v₂ v₃}
    {h₃₄ : (completeTripartiteGraph r s t).Adj v₃ v₄}
    {h₄₀ : (completeTripartiteGraph r s t).Adj v₄ u} (q : Fin 3) :
    partVertexCount
        (Walk.cons h₀₁ (Walk.cons h₁₂ (Walk.cons h₂₃ (Walk.cons h₃₄ (Walk.cons h₄₀ .nil))))) q =
      partInd u.1 q + partInd v₁.1 q + partInd v₂.1 q + partInd v₃.1 q + partInd v₄.1 q := by
  rw [partVertexCount_def, Walk.support_cons, List.tail_cons]
  simp only [Walk.support_cons, Walk.support_nil, List.countP_cons, List.countP_nil,
    decide_eq_true_eq]
  simp [partInd]
  omega

private lemma card_edgesFinset_filter_eq_sum {r s t : ℕ}
    {u v₁ v₂ v₃ v₄ : Σ i : Fin 3, TripartitePart r s t i}
    {h₀₁ : (completeTripartiteGraph r s t).Adj u v₁}
    {h₁₂ : (completeTripartiteGraph r s t).Adj v₁ v₂}
    {h₂₃ : (completeTripartiteGraph r s t).Adj v₂ v₃}
    {h₃₄ : (completeTripartiteGraph r s t).Adj v₃ v₄}
    {h₄₀ : (completeTripartiteGraph r s t).Adj v₄ u}
    (ht : (Walk.cons h₀₁ (Walk.cons h₁₂ (Walk.cons h₂₃
      (Walk.cons h₃₄ (Walk.cons h₄₀ .nil))))).IsTrail)
    (a b : Fin 3) :
    #{e ∈ ht.edgesFinset | e.map Sigma.fst = s(a, b)} =
      pairPartInd u.1 v₁.1 a b + pairPartInd v₁.1 v₂.1 a b + pairPartInd v₂.1 v₃.1 a b +
        pairPartInd v₃.1 v₄.1 a b + pairPartInd v₄.1 u.1 a b := by
  have hcard :
      #{e ∈ ht.edgesFinset | e.map Sigma.fst = s(a, b)} =
        (Walk.cons h₀₁ (Walk.cons h₁₂ (Walk.cons h₂₃
          (Walk.cons h₃₄ (Walk.cons h₄₀ .nil))))).edges.countP
          (fun e ↦ decide (e.map Sigma.fst = s(a, b))) := by
    rw [Finset.card_def, Finset.filter_val, ← Multiset.countP_eq_card_filter,
      Multiset.coe_countP]
  rw [hcard]
  simp only [Walk.edges_cons, Walk.edges_nil, List.countP_cons, List.countP_nil,
    Sym2.map_mk, Sym2.eq_iff, decide_eq_true_eq]
  simp [pairPartInd]
  omega

/-- No single partite set contains `3` vertices of a $5$-cycle in `completeTripartiteGraph r s t`.
-/
theorem partVertexCount_le_two_of_isCycle_five {r s t : ℕ}
    {u : Σ i : Fin 3, TripartitePart r s t i}
    {c : (completeTripartiteGraph r s t).Walk u u} (hlen : c.length = 5) (p : Fin 3) :
    partVertexCount c p ≤ 2 := by
  obtain ⟨v₁, v₂, v₃, v₄, h₀₁, h₁₂, h₂₃, h₃₄, h₄₀, rfl⟩ := walk_length_five_exists c hlen
  rw [completeTripartiteGraph_adj] at h₀₁ h₁₂ h₂₃ h₃₄ h₄₀
  rw [partVertexCount_eq_sum_partInd]
  have e0 := partInd_add_le_one (q := p) h₀₁
  have e1 := partInd_add_le_one (q := p) h₁₂
  have e2 := partInd_add_le_one (q := p) h₂₃
  have e3 := partInd_add_le_one (q := p) h₃₄
  have e4 := partInd_add_le_one (q := p) h₄₀
  omega

/-- The vertex counts of a $5$-cycle in `completeTripartiteGraph r s t` across the three parts sum
to `5`. -/
theorem partVertexCount_sum_eq_five_of_isCycle_five {r s t : ℕ}
    {u : Σ i : Fin 3, TripartitePart r s t i}
    {c : (completeTripartiteGraph r s t).Walk u u} (hlen : c.length = 5) :
    partVertexCount c 0 + partVertexCount c 1 + partVertexCount c 2 = 5 := by
  obtain ⟨v₁, v₂, v₃, v₄, h₀₁, h₁₂, h₂₃, h₃₄, h₄₀, rfl⟩ := walk_length_five_exists c hlen
  rw [partVertexCount_eq_sum_partInd 0, partVertexCount_eq_sum_partInd 1,
    partVertexCount_eq_sum_partInd 2]
  have s0 := partInd_sum_three u.1
  have s1 := partInd_sum_three v₁.1
  have s2 := partInd_sum_three v₂.1
  have s3 := partInd_sum_three v₃.1
  have s4 := partInd_sum_three v₄.1
  omega

/-- A part `p` is the `singletonPart` of a $5$-cycle in `completeTripartiteGraph r s t` if and
only if it contains exactly `1` vertex of the cycle. -/
theorem singletonPart_eq_iff_partVertexCount_eq_one {r s t : ℕ}
    {u : Σ i : Fin 3, TripartitePart r s t i}
    {c : (completeTripartiteGraph r s t).Walk u u} (hlen : c.length = 5) (p : Fin 3) :
    singletonPart c = p ↔ partVertexCount c p = 1 := by
  have h0 := partVertexCount_le_two_of_isCycle_five hlen 0
  have h1 := partVertexCount_le_two_of_isCycle_five hlen 1
  have h2 := partVertexCount_le_two_of_isCycle_five hlen 2
  have hsum := partVertexCount_sum_eq_five_of_isCycle_five hlen
  rw [singletonPart_def]
  rcases p with ⟨_ | _ | _ | _, hp⟩
  · change (if partVertexCount c 0 = 1 then (0 : Fin 3)
        else if partVertexCount c 1 = 1 then 1 else 2) = 0 ↔ partVertexCount c 0 = 1
    split_ifs <;> simp_all
  · change (if partVertexCount c 0 = 1 then (0 : Fin 3)
        else if partVertexCount c 1 = 1 then 1 else 2) = 1 ↔ partVertexCount c 1 = 1
    split_ifs <;> simp_all
    omega
  · change (if partVertexCount c 0 = 1 then (0 : Fin 3)
        else if partVertexCount c 1 = 1 then 1 else 2) = 2 ↔ partVertexCount c 2 = 1
    split_ifs <;> simp_all <;> omega
  · omega

/-- The `singletonPart` of a $5$-cycle in `completeTripartiteGraph r s t` contains `1` vertex of
the cycle. -/
theorem partVertexCount_singletonPart {r s t : ℕ}
    {u : Σ i : Fin 3, TripartitePart r s t i}
    {c : (completeTripartiteGraph r s t).Walk u u} (hlen : c.length = 5) :
    partVertexCount c (singletonPart c) = 1 :=
  (singletonPart_eq_iff_partVertexCount_eq_one hlen (singletonPart c)).mp rfl

/-- Each of the two non-singleton parts of a $5$-cycle in `completeTripartiteGraph r s t`
contains `2` vertices of the cycle. -/
theorem partVertexCount_of_ne_singletonPart {r s t : ℕ}
    {u : Σ i : Fin 3, TripartitePart r s t i}
    {c : (completeTripartiteGraph r s t).Walk u u} (hlen : c.length = 5)
    {p : Fin 3} (hp : p ≠ singletonPart c) :
    partVertexCount c p = 2 := by
  have h0 := partVertexCount_le_two_of_isCycle_five hlen 0
  have h1 := partVertexCount_le_two_of_isCycle_five hlen 1
  have h2 := partVertexCount_le_two_of_isCycle_five hlen 2
  have hsum := partVertexCount_sum_eq_five_of_isCycle_five hlen
  have hne : partVertexCount c p ≠ 1 := fun heq ↦
    hp ((singletonPart_eq_iff_partVertexCount_eq_one hlen p).mpr heq).symm
  have hs := partVertexCount_singletonPart hlen
  rcases (show singletonPart c = 0 ∨ singletonPart c = 1 ∨ singletonPart c = 2 by omega) with
    hsp | hsp | hsp <;> rw [hsp] at hs <;>
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl <;>
    omega

private lemma cycle_edge_balance {r s t : ℕ}
    {u : Σ i : Fin 3, TripartitePart r s t i}
    {c : (completeTripartiteGraph r s t).Walk u u} (hc : c.IsCycle) (hlen : c.length = 5) :
    let ht := hc.isTrail
    #{e ∈ ht.edgesFinset | e.map Sigma.fst = s(0, 1)} +
        #{e ∈ ht.edgesFinset | e.map Sigma.fst = s(0, 2)} = 2 * partVertexCount c 0 ∧
      #{e ∈ ht.edgesFinset | e.map Sigma.fst = s(0, 1)} +
        #{e ∈ ht.edgesFinset | e.map Sigma.fst = s(1, 2)} = 2 * partVertexCount c 1 ∧
      #{e ∈ ht.edgesFinset | e.map Sigma.fst = s(0, 2)} +
        #{e ∈ ht.edgesFinset | e.map Sigma.fst = s(1, 2)} = 2 * partVertexCount c 2 := by
  obtain ⟨v₁, v₂, v₃, v₄, h₀₁, h₁₂, h₂₃, h₃₄, h₄₀, rfl⟩ := walk_length_five_exists c hlen
  have ht := hc.isTrail
  dsimp only
  rw [completeTripartiteGraph_adj] at h₀₁ h₁₂ h₂₃ h₃₄ h₄₀
  rw [card_edgesFinset_filter_eq_sum ht 0 1, card_edgesFinset_filter_eq_sum ht 0 2,
    card_edgesFinset_filter_eq_sum ht 1 2,
    partVertexCount_eq_sum_partInd 0, partVertexCount_eq_sum_partInd 1,
    partVertexCount_eq_sum_partInd 2]
  have a01 := partInd_add_eq_pairPartInd_zero h₀₁
  have a12 := partInd_add_eq_pairPartInd_zero h₁₂
  have a23 := partInd_add_eq_pairPartInd_zero h₂₃
  have a34 := partInd_add_eq_pairPartInd_zero h₃₄
  have a40 := partInd_add_eq_pairPartInd_zero h₄₀
  have b01 := partInd_add_eq_pairPartInd_one h₀₁
  have b12 := partInd_add_eq_pairPartInd_one h₁₂
  have b23 := partInd_add_eq_pairPartInd_one h₂₃
  have b34 := partInd_add_eq_pairPartInd_one h₃₄
  have b40 := partInd_add_eq_pairPartInd_one h₄₀
  have c01 := partInd_add_eq_pairPartInd_two h₀₁
  have c12 := partInd_add_eq_pairPartInd_two h₁₂
  have c23 := partInd_add_eq_pairPartInd_two h₂₃
  have c34 := partInd_add_eq_pairPartInd_two h₃₄
  have c40 := partInd_add_eq_pairPartInd_two h₄₀
  refine ⟨by omega, by omega, by omega⟩

private lemma cycle_edge_counts_of_isCycle_five {r s t : ℕ}
    {u : Σ i : Fin 3, TripartitePart r s t i}
    {c : (completeTripartiteGraph r s t).Walk u u} (hc : c.IsCycle) (hlen : c.length = 5) :
    #{e ∈ hc.isTrail.edgesFinset | e.map Sigma.fst = s(0, 1)} =
        (if singletonPart c = 2 then 3 else 1) ∧
      #{e ∈ hc.isTrail.edgesFinset | e.map Sigma.fst = s(0, 2)} =
        (if singletonPart c = 1 then 3 else 1) ∧
      #{e ∈ hc.isTrail.edgesFinset | e.map Sigma.fst = s(1, 2)} =
        (if singletonPart c = 0 then 3 else 1) := by
  have ⟨hb0, hb1, hb2⟩ := cycle_edge_balance hc hlen
  have h0 := partVertexCount_le_two_of_isCycle_five hlen 0
  have h1 := partVertexCount_le_two_of_isCycle_five hlen 1
  have h2 := partVertexCount_le_two_of_isCycle_five hlen 2
  have hsum := partVertexCount_sum_eq_five_of_isCycle_five hlen
  have hs := partVertexCount_singletonPart hlen
  rcases (show singletonPart c = 0 ∨ singletonPart c = 1 ∨ singletonPart c = 2 by omega) with
    hsp | hsp | hsp <;>
    exact ⟨by simp [hsp] at hs ⊢; omega, by simp [hsp] at hs ⊢; omega,
      by simp [hsp] at hs ⊢; omega⟩

/-- Number of `AB`-edges in a $5$-cycle `c` of `completeTripartiteGraph r s t`: `3` if
`singletonPart c = 2`, and `1` otherwise. -/
theorem card_edgesFinset_filter_map_fst_zero_one {r s t : ℕ}
    {u : Σ i : Fin 3, TripartitePart r s t i}
    {c : (completeTripartiteGraph r s t).Walk u u} (hc : c.IsCycle) (hlen : c.length = 5) :
    #{e ∈ hc.isTrail.edgesFinset | e.map Sigma.fst = s(0, 1)} =
      if singletonPart c = 2 then 3 else 1 :=
  (cycle_edge_counts_of_isCycle_five hc hlen).1

/-- Number of `AC`-edges in a $5$-cycle `c` of `completeTripartiteGraph r s t`: `3` if
`singletonPart c = 1`, and `1` otherwise. -/
theorem card_edgesFinset_filter_map_fst_zero_two {r s t : ℕ}
    {u : Σ i : Fin 3, TripartitePart r s t i}
    {c : (completeTripartiteGraph r s t).Walk u u} (hc : c.IsCycle) (hlen : c.length = 5) :
    #{e ∈ hc.isTrail.edgesFinset | e.map Sigma.fst = s(0, 2)} =
      if singletonPart c = 1 then 3 else 1 :=
  (cycle_edge_counts_of_isCycle_five hc hlen).2.1

/-- Number of `BC`-edges in a $5$-cycle `c` of `completeTripartiteGraph r s t`: `3` if
`singletonPart c = 0`, and `1` otherwise. -/
theorem card_edgesFinset_filter_map_fst_one_two {r s t : ℕ}
    {u : Σ i : Fin 3, TripartitePart r s t i}
    {c : (completeTripartiteGraph r s t).Walk u u} (hc : c.IsCycle) (hlen : c.length = 5) :
    #{e ∈ hc.isTrail.edgesFinset | e.map Sigma.fst = s(1, 2)} =
      if singletonPart c = 0 then 3 else 1 :=
  (cycle_edge_counts_of_isCycle_five hc hlen).2.2

end FiveCycleAnalysis

section EdgeCounting

/-- Number of cycles in a family `c` whose singleton vertex lies in part `A` (`0`). -/
def decompCountA {r s t k : ℕ} {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    (c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)) : ℕ :=
  #{i : Fin k | singletonPart (c i) = 0}

/-- Definitional expansion of `decompCountA`. -/
theorem decompCountA_def {r s t k : ℕ} {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    (c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)) :
    decompCountA c = #{i : Fin k | singletonPart (c i) = 0} := by
  rfl

/-- Number of cycles in a family `c` whose singleton vertex lies in part `B` (`1`). -/
def decompCountB {r s t k : ℕ} {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    (c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)) : ℕ :=
  #{i : Fin k | singletonPart (c i) = 1}

/-- Definitional expansion of `decompCountB`. -/
theorem decompCountB_def {r s t k : ℕ} {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    (c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)) :
    decompCountB c = #{i : Fin k | singletonPart (c i) = 1} := by
  rfl

/-- Number of cycles in a family `c` whose singleton vertex lies in part `C` (`2`). -/
def decompCountC {r s t k : ℕ} {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    (c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)) : ℕ :=
  #{i : Fin k | singletonPart (c i) = 2}

/-- Definitional expansion of `decompCountC`. -/
theorem decompCountC_def {r s t k : ℕ} {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    (c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)) :
    decompCountC c = #{i : Fin k | singletonPart (c i) = 2} := by
  rfl

/-- The three singleton-type counts partition the `k` cycles of the family. -/
theorem decompCountA_add_decompCountB_add_decompCountC {r s t k : ℕ}
    {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    (c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)) :
    decompCountA c + decompCountB c + decompCountC c = k := by
  rw [decompCountA_def, decompCountB_def, decompCountC_def]
  simp only [Finset.card_filter]
  have hpt : ∀ i : Fin k,
      (if singletonPart (c i) = 0 then 1 else 0) +
        (if singletonPart (c i) = 1 then 1 else 0) +
        (if singletonPart (c i) = 2 then 1 else 0) = 1 := fun i ↦ by
    rcases (show singletonPart (c i) = 0 ∨ singletonPart (c i) = 1 ∨
        singletonPart (c i) = 2 by omega) with hsp | hsp | hsp <;> simp [hsp]
  calc
    ∑ i : Fin k, (if singletonPart (c i) = 0 then 1 else 0) +
        ∑ i : Fin k, (if singletonPart (c i) = 1 then 1 else 0) +
        ∑ i : Fin k, (if singletonPart (c i) = 2 then 1 else 0)
      = ∑ i : Fin k,
          ((if singletonPart (c i) = 0 then 1 else 0) +
            (if singletonPart (c i) = 1 then 1 else 0) +
            (if singletonPart (c i) = 2 then 1 else 0)) := by
          simp [Finset.sum_add_distrib]
    _ = ∑ _ : Fin k, 1 := Finset.sum_congr rfl fun i _ ↦ hpt i
    _ = k := by simp

private lemma card_completeTripartiteGraph_edgeFinset_filter_map_fst (r s t : ℕ)
    {a b : Fin 3} (hab : a ≠ b) :
    #{e ∈ (completeTripartiteGraph r s t).edgeFinset | e.map Sigma.fst = s(a, b)} =
      Fintype.card (TripartitePart r s t a) * Fintype.card (TripartitePart r s t b) := by
  rw [← Fintype.card_prod, ← Finset.card_univ]
  refine (Finset.card_bij
    (fun (p : TripartitePart r s t a × TripartitePart r s t b) _ ↦
      s(⟨a, p.1⟩, ⟨b, p.2⟩)) ?_ ?_ ?_).symm
  · intro p _
    rw [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, completeTripartiteGraph_adj]
    exact ⟨hab, rfl⟩
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hx, hy⟩ | ⟨hxy, _⟩
    · have hx' : x₁ = x₂ := eq_of_heq (Sigma.ext_iff.mp hx).2
      have hy' : y₁ = y₂ := eq_of_heq (Sigma.ext_iff.mp hy).2
      exact Prod.ext hx' hy'
    · exact (hab (congrArg Sigma.fst hxy)).elim
  · intro e he
    rw [Finset.mem_filter] at he
    induction e using Sym2.ind with | _ u v
    rcases u with ⟨i, x⟩
    rcases v with ⟨j, y⟩
    have hij : s(i, j) = s(a, b) := he.2
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(x, y), Finset.mem_univ _, rfl⟩
    · exact ⟨(y, x), Finset.mem_univ _, Sym2.eq_swap⟩

private lemma card_filter_map_fst_eq_sum_of_decomp {r s t k : ℕ}
    {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    {c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)}
    (hc : IsFiveCycleDecomp (completeTripartiteGraph r s t) u c) (p : Sym2 (Fin 3)) :
    #{e ∈ (completeTripartiteGraph r s t).edgeFinset | e.map Sigma.fst = p} =
      ∑ i : Fin k, #{e ∈ ((isFiveCycleDecomp_iff _ _ _).mp hc |>.1 i).1.isTrail.edgesFinset |
        e.map Sigma.fst = p} := by
  rcases (isFiveCycleDecomp_iff _ _ _).mp hc with ⟨hcyc, hdisj, hunion⟩
  let E : Fin k → Finset (Sym2 (Σ i : Fin 3, TripartitePart r s t i)) :=
    fun i ↦ ((hcyc i).1.isTrail.edgesFinset).filter (fun e ↦ e.map Sigma.fst = p)
  have hE_disj : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint E := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hei hej
    rw [Finset.mem_filter] at hei hej
    exact Set.disjoint_left.mp (hdisj hij) hei.1 hej.1
  have hEq :
      {e ∈ (completeTripartiteGraph r s t).edgeFinset | e.map Sigma.fst = p} =
        Finset.univ.disjiUnion E hE_disj := by
    ext e
    rw [Finset.mem_filter, mem_edgeFinset, ← hunion, Set.mem_iUnion, Finset.mem_disjiUnion]
    constructor
    · rintro ⟨⟨i, hi⟩, hp⟩
      exact ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hi, hp⟩⟩
    · rintro ⟨i, _, hi⟩
      rw [Finset.mem_filter] at hi
      exact ⟨⟨i, hi.1⟩, hi.2⟩
  rw [hEq, Finset.card_disjiUnion]

private lemma sum_ite_singletonPart {r s t k : ℕ}
    {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    (c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i))
    (a b c₀ : ℕ) (p : Fin 3)
    (hpt : ∀ x : Fin 3, (if x = p then 3 else 1) =
      a * (if x = 0 then 1 else 0) + b * (if x = 1 then 1 else 0) +
        c₀ * (if x = 2 then 1 else 0)) :
    (∑ i : Fin k, if singletonPart (c i) = p then 3 else 1) =
      a * decompCountA c + b * decompCountB c + c₀ * decompCountC c := by
  rw [decompCountA_def, decompCountB_def, decompCountC_def]
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hpt (singletonPart (c i))

/-- First edge-counting identity: `3 * decompCountA c + decompCountB c + decompCountC c = s * t`
for any $5$-cycle decomposition of `completeTripartiteGraph r s t`. -/
theorem three_mul_decompCountA_add {r s t k : ℕ}
    {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    {c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)}
    (hc : IsFiveCycleDecomp (completeTripartiteGraph r s t) u c) :
    3 * decompCountA c + decompCountB c + decompCountC c = s * t := by
  have hleft := card_completeTripartiteGraph_edgeFinset_filter_map_fst r s t (a := 1) (b := 2)
    (by decide)
  rw [Fintype.card_fin, Fintype.card_fin] at hleft
  dsimp at hleft
  rw [card_filter_map_fst_eq_sum_of_decomp hc s(1, 2)] at hleft
  have hcyc := ((isFiveCycleDecomp_iff _ _ _).mp hc).1
  have hsum :
      ∑ i : Fin k, #{e ∈ (hcyc i).1.isTrail.edgesFinset | e.map Sigma.fst = s(1, 2)} =
        3 * decompCountA c + decompCountB c + decompCountC c := by
    calc
      ∑ i : Fin k, #{e ∈ (hcyc i).1.isTrail.edgesFinset | e.map Sigma.fst = s(1, 2)}
        = ∑ i : Fin k, (if singletonPart (c i) = 0 then 3 else 1) :=
            Finset.sum_congr rfl fun i _ ↦
              card_edgesFinset_filter_map_fst_one_two (hcyc i).1 (hcyc i).2
      _ = 3 * decompCountA c + 1 * decompCountB c + 1 * decompCountC c :=
            sum_ite_singletonPart c 3 1 1 0 fun x ↦ by
              rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;> decide
      _ = 3 * decompCountA c + decompCountB c + decompCountC c := by omega
  exact hsum.symm.trans hleft

/-- Second edge-counting identity: `decompCountA c + 3 * decompCountB c + decompCountC c = r * t`
for any $5$-cycle decomposition of `completeTripartiteGraph r s t`. -/
theorem decompCountA_add_three_mul {r s t k : ℕ}
    {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    {c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)}
    (hc : IsFiveCycleDecomp (completeTripartiteGraph r s t) u c) :
    decompCountA c + 3 * decompCountB c + decompCountC c = r * t := by
  have hleft := card_completeTripartiteGraph_edgeFinset_filter_map_fst r s t (a := 0) (b := 2)
    (by decide)
  rw [Fintype.card_fin, Fintype.card_fin] at hleft
  dsimp at hleft
  rw [card_filter_map_fst_eq_sum_of_decomp hc s(0, 2)] at hleft
  have hcyc := ((isFiveCycleDecomp_iff _ _ _).mp hc).1
  have hsum :
      ∑ i : Fin k, #{e ∈ (hcyc i).1.isTrail.edgesFinset | e.map Sigma.fst = s(0, 2)} =
        decompCountA c + 3 * decompCountB c + decompCountC c := by
    calc
      ∑ i : Fin k, #{e ∈ (hcyc i).1.isTrail.edgesFinset | e.map Sigma.fst = s(0, 2)}
        = ∑ i : Fin k, (if singletonPart (c i) = 1 then 3 else 1) :=
            Finset.sum_congr rfl fun i _ ↦
              card_edgesFinset_filter_map_fst_zero_two (hcyc i).1 (hcyc i).2
      _ = 1 * decompCountA c + 3 * decompCountB c + 1 * decompCountC c :=
            sum_ite_singletonPart c 1 3 1 1 fun x ↦ by
              rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;> decide
      _ = decompCountA c + 3 * decompCountB c + decompCountC c := by omega
  exact hsum.symm.trans hleft

/-- Third edge-counting identity: `decompCountA c + decompCountB c + 3 * decompCountC c = r * s`
for any $5$-cycle decomposition of `completeTripartiteGraph r s t`. -/
theorem decompCountA_add_add_three_mul {r s t k : ℕ}
    {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    {c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)}
    (hc : IsFiveCycleDecomp (completeTripartiteGraph r s t) u c) :
    decompCountA c + decompCountB c + 3 * decompCountC c = r * s := by
  have hleft := card_completeTripartiteGraph_edgeFinset_filter_map_fst r s t (a := 0) (b := 1)
    (by decide)
  rw [Fintype.card_fin, Fintype.card_fin] at hleft
  dsimp at hleft
  rw [card_filter_map_fst_eq_sum_of_decomp hc s(0, 1)] at hleft
  have hcyc := ((isFiveCycleDecomp_iff _ _ _).mp hc).1
  have hsum :
      ∑ i : Fin k, #{e ∈ (hcyc i).1.isTrail.edgesFinset | e.map Sigma.fst = s(0, 1)} =
        decompCountA c + decompCountB c + 3 * decompCountC c := by
    calc
      ∑ i : Fin k, #{e ∈ (hcyc i).1.isTrail.edgesFinset | e.map Sigma.fst = s(0, 1)}
        = ∑ i : Fin k, (if singletonPart (c i) = 2 then 3 else 1) :=
            Finset.sum_congr rfl fun i _ ↦
              card_edgesFinset_filter_map_fst_zero_one (hcyc i).1 (hcyc i).2
      _ = 1 * decompCountA c + 1 * decompCountB c + 3 * decompCountC c :=
            sum_ite_singletonPart c 1 1 3 2 fun x ↦ by
              rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;> decide
      _ = decompCountA c + decompCountB c + 3 * decompCountC c := by omega
  exact hsum.symm.trans hleft

private lemma decomp_int_system {r s t k : ℕ}
    {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    {c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)}
    (hc : IsFiveCycleDecomp (completeTripartiteGraph r s t) u c) :
    3 * (decompCountA c : ℤ) + decompCountB c + decompCountC c = s * t ∧
      (decompCountA c : ℤ) + 3 * decompCountB c + decompCountC c = r * t ∧
      (decompCountA c : ℤ) + decompCountB c + 3 * decompCountC c = r * s :=
  ⟨by exact_mod_cast three_mul_decompCountA_add hc,
   by exact_mod_cast decompCountA_add_three_mul hc,
   by exact_mod_cast decompCountA_add_add_three_mul hc⟩

/-- In any $5$-cycle decomposition of `completeTripartiteGraph r s t`, the count of `A`-singleton
cycles equals `forcedSingletonA r s t`. -/
theorem decompCountA_eq_forcedSingletonA {r s t k : ℕ}
    {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    {c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)}
    (hc : IsFiveCycleDecomp (completeTripartiteGraph r s t) u c) :
    (decompCountA c : ℤ) = forcedSingletonA r s t := by
  obtain ⟨h1, h2, h3⟩ := decomp_int_system hc
  have h10 : 4 * (s : ℤ) * t - r * s - r * t = 10 * (decompCountA c : ℤ) := by linarith
  rw [forcedSingletonA_def, h10]
  exact (Int.mul_ediv_cancel_left (decompCountA c : ℤ) (by decide : (10 : ℤ) ≠ 0)).symm

/-- In any $5$-cycle decomposition of `completeTripartiteGraph r s t`, the count of `B`-singleton
cycles equals `forcedSingletonB r s t`. -/
theorem decompCountB_eq_forcedSingletonB {r s t k : ℕ}
    {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    {c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)}
    (hc : IsFiveCycleDecomp (completeTripartiteGraph r s t) u c) :
    (decompCountB c : ℤ) = forcedSingletonB r s t := by
  obtain ⟨h1, h2, h3⟩ := decomp_int_system hc
  have h10 : 4 * (r : ℤ) * t - r * s - s * t = 10 * (decompCountB c : ℤ) := by linarith
  rw [forcedSingletonB_def, h10]
  exact (Int.mul_ediv_cancel_left (decompCountB c : ℤ) (by decide : (10 : ℤ) ≠ 0)).symm

/-- In any $5$-cycle decomposition of `completeTripartiteGraph r s t`, the count of `C`-singleton
cycles equals `forcedSingletonC r s t`. -/
theorem decompCountC_eq_forcedSingletonC {r s t k : ℕ}
    {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    {c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)}
    (hc : IsFiveCycleDecomp (completeTripartiteGraph r s t) u c) :
    (decompCountC c : ℤ) = forcedSingletonC r s t := by
  obtain ⟨h1, h2, h3⟩ := decomp_int_system hc
  have h10 : 4 * (r : ℤ) * s - r * t - s * t = 10 * (decompCountC c : ℤ) := by linarith
  rw [forcedSingletonC_def, h10]
  exact (Int.mul_ediv_cancel_left (decompCountC c : ℤ) (by decide : (10 : ℤ) ≠ 0)).symm

/-- Any $5$-cycle decomposition of `completeTripartiteGraph r s t` satisfies the
Mahmoodian–Mirzakhani inequality `t * (r + s) ≤ 4 * r * s`. -/
theorem four_mul_le_of_isFiveCycleDecomp {r s t k : ℕ}
    {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    {c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)}
    (hc : IsFiveCycleDecomp (completeTripartiteGraph r s t) u c) :
    t * (r + s) ≤ 4 * r * s := by
  have h1 := three_mul_decompCountA_add hc
  have h2 := decompCountA_add_three_mul hc
  have h3 := decompCountA_add_add_three_mul hc
  have hid : t * (r + s) + 10 * decompCountC c = 4 * r * s := by
    calc
      t * (r + s) + 10 * decompCountC c = r * t + s * t + 10 * decompCountC c := by ring
      _ = 4 * (decompCountA c + decompCountB c + 3 * decompCountC c) := by linarith
      _ = 4 * r * s := by rw [h3]; ring
  omega

/-- Any $5$-cycle decomposition of `completeTripartiteGraph r s t` satisfies `s * (r + t) ≤
4 * r * t`. -/
theorem four_mul_le_middle_of_isFiveCycleDecomp {r s t k : ℕ}
    {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    {c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)}
    (hc : IsFiveCycleDecomp (completeTripartiteGraph r s t) u c) :
    s * (r + t) ≤ 4 * r * t := by
  have h1 := three_mul_decompCountA_add hc
  have h2 := decompCountA_add_three_mul hc
  have h3 := decompCountA_add_add_three_mul hc
  have hid : s * (r + t) + 10 * decompCountB c = 4 * r * t := by
    calc
      s * (r + t) + 10 * decompCountB c = r * s + s * t + 10 * decompCountB c := by ring
      _ = 4 * (decompCountA c + 3 * decompCountB c + decompCountC c) := by linarith
      _ = 4 * r * t := by rw [h2]; ring
  omega

/-- Any $5$-cycle decomposition of `completeTripartiteGraph r s t` satisfies `r * (s + t) ≤
4 * s * t`. -/
theorem four_mul_le_left_of_isFiveCycleDecomp {r s t k : ℕ}
    {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    {c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)}
    (hc : IsFiveCycleDecomp (completeTripartiteGraph r s t) u c) :
    r * (s + t) ≤ 4 * s * t := by
  have h1 := three_mul_decompCountA_add hc
  have h2 := decompCountA_add_three_mul hc
  have h3 := decompCountA_add_add_three_mul hc
  have hid : r * (s + t) + 10 * decompCountA c = 4 * s * t := by
    calc
      r * (s + t) + 10 * decompCountA c = r * s + r * t + 10 * decompCountA c := by ring
      _ = 4 * (3 * decompCountA c + decompCountB c + decompCountC c) := by linarith
      _ = 4 * s * t := by rw [h1]; ring
  omega

/-- On the extremal boundary `t * (r + s) = 4 * r * s`, every $5$-cycle decomposition of
`completeTripartiteGraph r s t` has zero `C`-singleton cycles. -/
theorem decompCountC_eq_zero_of_boundary {r s t k : ℕ}
    {u : Fin k → Σ i : Fin 3, TripartitePart r s t i}
    {c : ∀ i, (completeTripartiteGraph r s t).Walk (u i) (u i)}
    (hc : IsFiveCycleDecomp (completeTripartiteGraph r s t) u c)
    (hbd : t * (r + s) = 4 * r * s) :
    decompCountC c = 0 := by
  have hz : (decompCountC c : ℤ) = forcedSingletonC r s t := decompCountC_eq_forcedSingletonC hc
  rw [forcedSingletonC_eq_zero_of_boundary hbd] at hz
  exact Int.ofNat.inj hz

end EdgeCounting

section NecessaryConditions

/-- Mahmoodian–Mirzakhani necessary conditions: if `completeTripartiteGraph r s t` with positive
part sizes `r, s, t` admits a $5$-cycle decomposition, then `r, s, t` have the same parity,
`5 ∣ r * s + r * t + s * t`, and `t * (r + s) ≤ 4 * r * s`, `s * (r + t) ≤ 4 * r * t`,
`r * (s + t) ≤ 4 * s * t`. -/
theorem mahmoodianMirzakhani_necessary_conditions {r s t : ℕ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hdecomp : HasFiveCycleDecomposition (completeTripartiteGraph r s t)) :
    IsMahmoodianMirzakhaniAdmissible r s t := by
  let x₀ : TripartitePart r s t 0 := (⟨0, hr⟩ : Fin r)
  let x₁ : TripartitePart r s t 1 := (⟨0, hs⟩ : Fin s)
  have hev0 : Even ((completeTripartiteGraph r s t).degree ⟨0, x₀⟩) :=
    hdecomp.even_degree ⟨0, x₀⟩
  have hev1 : Even ((completeTripartiteGraph r s t).degree ⟨1, x₁⟩) :=
    hdecomp.even_degree ⟨1, x₁⟩
  rw [degree_completeTripartiteGraph_zero] at hev0
  rw [degree_completeTripartiteGraph_one] at hev1
  have hst_par : s % 2 = t % 2 := by
    rcases hev0 with ⟨m, hm⟩
    omega
  have hrt_par : r % 2 = t % 2 := by
    rcases hev1 with ⟨m, hm⟩
    omega
  have hpar : r % 2 = s % 2 ∧ s % 2 = t % 2 := ⟨hrt_par.trans hst_par.symm, hst_par⟩
  have hdvd : 5 ∣ (r * s + r * t + s * t) := by
    simpa [card_edgeFinset_completeTripartiteGraph] using hdecomp.five_dvd_card_edgeFinset
  obtain ⟨k, u, c, hc⟩ :=
    (hasFiveCycleDecomposition_iff_exists_isFiveCycleDecomp _).mp hdecomp
  refine (isMahmoodianMirzakhaniAdmissible_iff r s t).mpr
    ⟨hr, hs, ht, hpar, hdvd,
      four_mul_le_of_isFiveCycleDecomp hc,
      four_mul_le_middle_of_isFiveCycleDecomp hc,
      four_mul_le_left_of_isFiveCycleDecomp hc⟩

end NecessaryConditions

end Papers.arxiv_2608_17227
