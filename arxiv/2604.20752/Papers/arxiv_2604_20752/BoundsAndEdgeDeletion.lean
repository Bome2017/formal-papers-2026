module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtas, Magda Dettlaff, Hanna
   Furmanczyk, Aleksandra Laskowska, "Majority C-coloring of graphs", arXiv:2604.20752,
   https://arxiv.org/abs/2604.20752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Rat.Init
public import Papers.arxiv_2604_20752.Basic

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Rat.Cast.Order

/-!
# General Degree Upper Bounds and Edge Deletion Bounds

This module formalizes Section 2.1 (`prop:upperboundDelta`, `col:upperbounddelta`) and the
single-edge deletion inequalities of Section 2.2 (`prop:G-e`) from Csilla Bujtás, Magda Dettlaff,
Hanna Furmańczyk, and Aleksandra Laskowska, *"Majority C-coloring of graphs"* (`arXiv:2604.20752`).

## Main declarations

- `majorityCChromaticNum_le_maxDegree_minDegree`,
  `majorityCChromaticNum_le_maxDegree_minDegree_rat`:
  degree-based upper bound
  $\overline{\chi}_{\geqslant}(G) \le
    1 + \frac{n - \lceil \Delta(G)/2 \rceil - 1}{\lceil \delta(G)/2 \rceil + 1}$
  in both natural-number product/floor and rational forms.
- `majorityCChromaticNum_le_minDegree`, `majorityCChromaticNum_le_minDegree_rat`:
  minimum-degree upper bound
  $\overline{\chi}_{\geqslant}(G) \le \frac{n}{\lceil \delta(G)/2 \rceil + 1}$.
- `majorityCChromaticNum_deleteEdge_le`, `le_majorityCChromaticNum_deleteEdge`:
  single-edge deletion bounds
  $\overline{\chi}_{\geqslant}(G) - 2 \le
    \overline{\chi}_{\geqslant}(G - e) \le \overline{\chi}_{\geqslant}(G) + 1$.

## Source correspondence

Corresponds to Sections 2.1 and 2.2 (`prop:upperboundDelta`, `col:upperbounddelta`, and the
inequalities of `prop:G-e`, lines 370–416) of `arXiv:2604.20752`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_20752

open SimpleGraph

/-! ### Degree Upper Bounds (`prop:upperboundDelta`, `col:upperbounddelta`) -/

section DegreeBounds

/-- Natural-number form of `prop:upperboundDelta`: for a nonempty finite graph `G`,
`(majorityCChromaticNum G - 1) * ((G.minDegree + 1) / 2 + 1) ≤
  Fintype.card V - (G.maxDegree + 1) / 2 - 1`. -/
theorem majorityCChromaticNum_le_maxDegree_minDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (majorityCChromaticNum G - 1) * ((G.minDegree + 1) / 2 + 1) ≤
      Fintype.card V - (G.maxDegree + 1) / 2 - 1 := by
  classical
  obtain ⟨φ, hφ⟩ := exists_isMaxMajorityCColoring G
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  let k := majorityCChromaticNum G
  let c₀ : Fin k := φ v₀
  have hV₁ : (G.maxDegree + 1) / 2 + 1 ≤ #{u : V | φ u = c₀} := by
    rw [hv₀]
    exact hφ.2.card_colorClass_ge v₀
  have hVi : ∀ c : Fin k, c ≠ c₀ → (G.minDegree + 1) / 2 + 1 ≤ #{u : V | φ u = c} := by
    intro c _
    obtain ⟨v, _, hv⟩ := hφ.card_colorClass_ge c
    have hmin : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
    have hdiv : (G.minDegree + 1) / 2 + 1 ≤ (G.degree v + 1) / 2 + 1 := by omega
    exact hdiv.trans hv
  have hsum : ∑ c : Fin k, #{u : V | φ u = c} = Fintype.card V := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ]
  have hsplit : #{u : V | φ u = c₀} +
      ∑ c ∈ Finset.univ.erase c₀, #{u : V | φ u = c} = Fintype.card V := by
    rw [Finset.add_sum_erase Finset.univ (fun c ↦ #{u : V | φ u = c}) (Finset.mem_univ c₀)]
    exact hsum
  have herase_card : #(Finset.univ.erase c₀) = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_fin]
  have hrest_ge : (k - 1) * ((G.minDegree + 1) / 2 + 1) ≤
      ∑ c ∈ Finset.univ.erase c₀, #{u : V | φ u = c} := by
    calc (k - 1) * ((G.minDegree + 1) / 2 + 1)
        = ∑ _c ∈ Finset.univ.erase c₀, ((G.minDegree + 1) / 2 + 1) := by
          rw [Finset.sum_const, smul_eq_mul, herase_card]
      _ ≤ ∑ c ∈ Finset.univ.erase c₀, #{u : V | φ u = c} := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          exact hVi c (Finset.mem_erase.mp hc).1
  change (k - 1) * ((G.minDegree + 1) / 2 + 1) ≤ Fintype.card V - (G.maxDegree + 1) / 2 - 1
  omega

/-- Floor-division form of `prop:upperboundDelta`: for a nonempty finite graph `G`,
`majorityCChromaticNum G ≤
  1 + (Fintype.card V - (G.maxDegree + 1) / 2 - 1) / ((G.minDegree + 1) / 2 + 1)`. -/
theorem majorityCChromaticNum_le_maxDegree_minDegree_div {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    majorityCChromaticNum G ≤
      1 + (Fintype.card V - (G.maxDegree + 1) / 2 - 1) / ((G.minDegree + 1) / 2 + 1) := by
  have h := majorityCChromaticNum_le_maxDegree_minDegree G
  have hpos : 0 < (G.minDegree + 1) / 2 + 1 := Nat.succ_pos _
  have hdiv : majorityCChromaticNum G - 1 ≤
      (Fintype.card V - (G.maxDegree + 1) / 2 - 1) / ((G.minDegree + 1) / 2 + 1) :=
    (Nat.le_div_iff_mul_le hpos).mpr h
  omega

/-- Exact rational form of `prop:upperboundDelta`:
`(majorityCChromaticNum G : ℚ) ≤ 1 + (n - ⌈Δ(G)/2⌉ - 1) / (⌈δ(G)/2⌉ + 1)`. -/
theorem majorityCChromaticNum_le_maxDegree_minDegree_rat {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (majorityCChromaticNum G : ℚ) ≤
      1 + ((Fintype.card V : ℚ) - ((G.maxDegree + 1) / 2 : ℕ) - 1) /
        ((((G.minDegree + 1) / 2 : ℕ) : ℚ) + 1) := by
  have hnat := majorityCChromaticNum_le_maxDegree_minDegree G
  have h1 : 1 ≤ majorityCChromaticNum G := one_le_majorityCChromaticNum G
  have hmax_lt : G.maxDegree < Fintype.card V := by
    obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
    rw [hv₀, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hss : G.neighborFinset v₀ ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      exact ⟨v₀, Finset.mem_univ v₀, G.notMem_neighborFinset_self v₀⟩
    simpa [Finset.card_univ] using Finset.card_lt_card hss
  have hmax : (G.maxDegree + 1) / 2 + 1 ≤ Fintype.card V := by omega
  have hnat' : (majorityCChromaticNum G - 1) * ((G.minDegree + 1) / 2 + 1) +
      ((G.maxDegree + 1) / 2 + 1) ≤ Fintype.card V := by omega
  have hq_nat : ((majorityCChromaticNum G - 1 : ℕ) : ℚ) *
        ((((G.minDegree + 1) / 2 : ℕ) : ℚ) + 1) +
      ((((G.maxDegree + 1) / 2 : ℕ) : ℚ) + 1) ≤ (Fintype.card V : ℚ) := by
    exact_mod_cast hnat'
  have hk_sub : ((majorityCChromaticNum G - 1 : ℕ) : ℚ) =
      (majorityCChromaticNum G : ℚ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [hk_sub] at hq_nat
  have hq : ((majorityCChromaticNum G : ℚ) - 1) * ((((G.minDegree + 1) / 2 : ℕ) : ℚ) + 1) ≤
      (Fintype.card V : ℚ) - ((G.maxDegree + 1) / 2 : ℕ) - 1 := by linarith
  have hpos : (0 : ℚ) < (((G.minDegree + 1) / 2 : ℕ) : ℚ) + 1 := by positivity
  rw [← sub_le_iff_le_add']
  exact (le_div_iff₀ hpos).mpr hq

/-- Natural-number form of `col:upperbounddelta`:
`majorityCChromaticNum G * ((G.minDegree + 1) / 2 + 1) ≤ Fintype.card V`. -/
theorem majorityCChromaticNum_le_minDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    majorityCChromaticNum G * ((G.minDegree + 1) / 2 + 1) ≤ Fintype.card V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Fintype.card_eq_zero]
  · have h := majorityCChromaticNum_le_maxDegree_minDegree G
    have hmin_max : (G.minDegree + 1) / 2 ≤ (G.maxDegree + 1) / 2 := by
      obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      have hle : G.minDegree ≤ G.maxDegree := hv ▸ G.degree_le_maxDegree v
      omega
    have hmax_lt : G.maxDegree < Fintype.card V := by
      obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
      rw [hv₀, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hss : G.neighborFinset v₀ ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
        exact ⟨v₀, Finset.mem_univ v₀, G.notMem_neighborFinset_self v₀⟩
      simpa [Finset.card_univ] using Finset.card_lt_card hss
    have hmax : (G.maxDegree + 1) / 2 + 1 ≤ Fintype.card V := by omega
    calc majorityCChromaticNum G * ((G.minDegree + 1) / 2 + 1)
        = (majorityCChromaticNum G - 1) * ((G.minDegree + 1) / 2 + 1) +
            ((G.minDegree + 1) / 2 + 1) := by
          cases hmc : majorityCChromaticNum G with
          | zero =>
            have h1 := one_le_majorityCChromaticNum G
            omega
          | succ k => simp [Nat.succ_mul]
      _ ≤ (Fintype.card V - (G.maxDegree + 1) / 2 - 1) + ((G.maxDegree + 1) / 2 + 1) := by
          omega
      _ = Fintype.card V := by omega

/-- Rational form of `col:upperbounddelta`:
`(majorityCChromaticNum G : ℚ) ≤ (Fintype.card V : ℚ) / (((G.minDegree + 1) / 2 : ℕ) + 1)`. -/
theorem majorityCChromaticNum_le_minDegree_rat {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (majorityCChromaticNum G : ℚ) ≤
      (Fintype.card V : ℚ) / ((((G.minDegree + 1) / 2 : ℕ) : ℚ) + 1) := by
  have hpos : (0 : ℚ) < (((G.minDegree + 1) / 2 : ℕ) : ℚ) + 1 := by positivity
  refine (le_div_iff₀ hpos).mpr ?_
  have hq : (majorityCChromaticNum G : ℚ) * ((((G.minDegree + 1) / 2 : ℕ) : ℚ) + 1) ≤
      (Fintype.card V : ℚ) := by
    exact_mod_cast majorityCChromaticNum_le_minDegree G
  exact hq

end DegreeBounds

/-! ### Edge Deletion Bounds (`prop:G-e`) -/

section EdgeDeletion

private lemma degree_deleteEdge_eq_of_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₁ v₂ u : V} (hu1 : u ≠ v₁) (hu2 : u ≠ v₂) :
    (G.deleteEdges {s(v₁, v₂)}).degree u = G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    Sym2.eq_iff]
  constructor
  · exact And.left
  · intro hadj
    refine ⟨hadj, ?_⟩
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact hu1 rfl
    · exact hu2 rfl

private lemma degree_deleteEdge_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₁ v₂ : V} (hadj : G.Adj v₁ v₂) :
    (G.deleteEdges {s(v₁, v₂)}).degree v₁ + 1 = G.degree v₁ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hinsert : insert v₂ ((G.deleteEdges {s(v₁, v₂)}).neighborFinset v₁) =
      G.neighborFinset v₁ := by
    ext w
    simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro (rfl | ⟨h, _⟩)
      · exact hadj
      · exact h
    · intro h
      by_cases hw : w = v₂
      · exact Or.inl hw
      · refine Or.inr ⟨h, ?_⟩
        rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hw h2
        · exact hadj.ne h1
  have hnotMem : v₂ ∉ (G.deleteEdges {s(v₁, v₂)}).neighborFinset v₁ := by
    simp [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
  rw [← hinsert, Finset.card_insert_of_notMem hnotMem]

private lemma degree_deleteEdge_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₁ v₂ : V} (hadj : G.Adj v₁ v₂) :
    (G.deleteEdges {s(v₁, v₂)}).degree v₂ + 1 = G.degree v₂ := by
  rw [Sym2.eq_swap]
  exact degree_deleteEdge_left G hadj.symm

private lemma filter_neighborFinset_deleteEdge_of_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [DecidableEq α] (φ : V → α)
    {v₁ v₂ u : V} (hu1 : u ≠ v₁) (hu2 : u ≠ v₂) :
    {w ∈ (G.deleteEdges {s(v₁, v₂)}).neighborFinset u | φ w = φ u} =
      {w ∈ G.neighborFinset u | φ w = φ u} := by
  ext w
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
    Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨⟨h, _⟩, hcol⟩
    exact ⟨h, hcol⟩
  · rintro ⟨h, hcol⟩
    refine ⟨⟨h, ?_⟩, hcol⟩
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact hu1 rfl
    · exact hu2 rfl

private lemma card_filter_neighborFinset_deleteEdge_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [DecidableEq α] (φ : V → α)
    {v₁ v₂ : V} (u : V) :
    #{w ∈ G.neighborFinset u | φ w = φ u} ≤
      #{w ∈ (G.deleteEdges {s(v₁, v₂)}).neighborFinset u | φ w = φ u} + 1 := by
  by_cases hu1 : u = v₁
  · subst hu1
    have hsub1 : {w ∈ G.neighborFinset u | φ w = φ u} ⊆
        insert v₂ {w ∈ (G.deleteEdges {s(u, v₂)}).neighborFinset u | φ w = φ u} := by
      intro w hw
      obtain ⟨hadj, hcol⟩ := Finset.mem_filter.mp hw
      by_cases hw2 : w = v₂
      · exact hw2 ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, hcol⟩)
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
        refine ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp hadj, ?_⟩
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact hw2 h2
        · subst h2; exact (G.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hadj)) rfl
    exact (Finset.card_le_card hsub1).trans (Finset.card_insert_le _ _)
  · by_cases hu2 : u = v₂
    · subst hu2
      have hsub2 : {w ∈ G.neighborFinset u | φ w = φ u} ⊆
          insert v₁ {w ∈ (G.deleteEdges {s(v₁, u)}).neighborFinset u | φ w = φ u} := by
        intro w hw
        obtain ⟨hadj, hcol⟩ := Finset.mem_filter.mp hw
        by_cases hw1 : w = v₁
        · exact hw1 ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, hcol⟩)
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
          refine ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp hadj, ?_⟩
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨_, h2⟩
          · subst h2; exact (G.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hadj)) rfl
          · exact hw1 h2
      exact (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)
    · rw [filter_neighborFinset_deleteEdge_of_not_mem G φ hu1 hu2]
      exact Nat.le_succ _

private def mergeColors {k : ℕ} (hk : 2 ≤ k) (a b : Fin k) (hab : a ≠ b) :
    Fin k → Fin (k - 1) :=
  let e : Equiv.Perm (Fin k) := Equiv.swap b ⟨k - 1, by omega⟩
  fun c ↦
    let c' := e c
    if h : c'.val < k - 1 then ⟨c'.val, h⟩
    else ⟨(e a).val, by
      have hne : e a ≠ e b := e.injective.ne hab
      have heb : e b = ⟨k - 1, by omega⟩ := Equiv.swap_apply_left _ _
      have hlt := (e a).isLt
      have hneq : (e a).val ≠ k - 1 := fun hv ↦ hne (heb ▸ Fin.ext hv)
      omega⟩

private lemma mergeColors_surjective {k : ℕ} (hk : 2 ≤ k) (a b : Fin k) (hab : a ≠ b) :
    Function.Surjective (mergeColors hk a b hab) := by
  intro j
  let e : Equiv.Perm (Fin k) := Equiv.swap b ⟨k - 1, by omega⟩
  refine ⟨e.symm ⟨j.val, by omega⟩, ?_⟩
  dsimp [mergeColors]
  change (if h : (e (e.symm ⟨j.val, by omega⟩)).val < k - 1 then
      ⟨(e (e.symm ⟨j.val, by omega⟩)).val, h⟩ else _) = j
  simp [Equiv.apply_symm_apply, j.isLt]

private lemma mergeColors_eq {k : ℕ} (hk : 2 ≤ k) (a b : Fin k) (hab : a ≠ b) :
    mergeColors hk a b hab a = mergeColors hk a b hab b := by
  let e : Equiv.Perm (Fin k) := Equiv.swap b ⟨k - 1, by omega⟩
  have hne : e a ≠ e b := e.injective.ne hab
  have heb : e b = ⟨k - 1, by omega⟩ := Equiv.swap_apply_left _ _
  have hlt_a : (e a).val < k - 1 := by
    have hlt := (e a).isLt
    have hneq : (e a).val ≠ k - 1 := fun hv ↦ hne (heb ▸ Fin.ext hv)
    omega
  have hnot_b : ¬ (e b).val < k - 1 := by
    rw [heb]
    simp
  dsimp only [mergeColors]
  rw [dite_eq_left_of_eq_true (eq_true hlt_a), dite_eq_right_of_eq_false (eq_false hnot_b)]

/-- Upper edge-deletion bound (`prop:G-e`): for any graph `G` and edge `e = s(v₁, v₂)` in `G`,
`majorityCChromaticNum (G.deleteEdges {e}) ≤ majorityCChromaticNum G + 1`. -/
theorem majorityCChromaticNum_deleteEdge_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {v₁ v₂ : V} (hadj : G.Adj v₁ v₂) :
    majorityCChromaticNum (G.deleteEdges {s(v₁, v₂)}) ≤ majorityCChromaticNum G + 1 := by
  classical
  have _ : Nonempty V := ⟨v₁⟩
  obtain ⟨φ', hφ'⟩ := exists_isMaxMajorityCColoring (G.deleteEdges {s(v₁, v₂)})
  let k' := majorityCChromaticNum (G.deleteEdges {s(v₁, v₂)})
  by_cases hvalid : IsMajorityCColoring G φ'
  · have hle : k' ≤ majorityCChromaticNum G :=
      IsMajorityCKColoring.le_majorityCChromaticNum ⟨hφ'.1, hvalid⟩
    omega
  · by_cases hsame : φ' v₁ = φ' v₂
    · exfalso
      apply hvalid
      rw [isMajorityCColoring_iff_card]
      have hmaj' := isMajorityCColoring_iff_card.mp hφ'.2
      intro u
      by_cases hu1 : u = v₁
      · subst hu1
        have hdeg := degree_deleteEdge_left G hadj
        have hmaj_u := hmaj' u
        have hsub : insert v₂ {w ∈ (G.deleteEdges {s(u, v₂)}).neighborFinset u | φ' w = φ' u} ⊆
            {w ∈ G.neighborFinset u | φ' w = φ' u} := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u w).mpr hadj, hsame.symm⟩
          · obtain ⟨hw_adj, hw_col⟩ := Finset.mem_filter.mp hw'
            rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hw_adj
            exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u w).mpr hw_adj.1, hw_col⟩
        have hnotMem : v₂ ∉ {w ∈ (G.deleteEdges {s(u, v₂)}).neighborFinset u | φ' w = φ' u} := by
          simp [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
        have hcard : #{w ∈ (G.deleteEdges {s(u, v₂)}).neighborFinset u | φ' w = φ' u} + 1 ≤
            #{w ∈ G.neighborFinset u | φ' w = φ' u} := by
          rw [← Finset.card_insert_of_notMem hnotMem]
          exact Finset.card_le_card hsub
        omega
      · by_cases hu2 : u = v₂
        · subst hu2
          have hdeg := degree_deleteEdge_right G hadj
          have hmaj_u := hmaj' u
          have hsub : insert v₁ {w ∈ (G.deleteEdges {s(v₁, u)}).neighborFinset u | φ' w = φ' u} ⊆
              {w ∈ G.neighborFinset u | φ' w = φ' u} := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u w).mpr hadj.symm, hsame⟩
            · obtain ⟨hw_adj, hw_col⟩ := Finset.mem_filter.mp hw'
              rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hw_adj
              exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u w).mpr hw_adj.1, hw_col⟩
          have hnotMem : v₁ ∉ {w ∈ (G.deleteEdges {s(v₁, u)}).neighborFinset u | φ' w = φ' u} := by
            simp [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
          have hcard : #{w ∈ (G.deleteEdges {s(v₁, u)}).neighborFinset u | φ' w = φ' u} + 1 ≤
              #{w ∈ G.neighborFinset u | φ' w = φ' u} := by
            rw [← Finset.card_insert_of_notMem hnotMem]
            exact Finset.card_le_card hsub
          omega
        · rw [← degree_deleteEdge_eq_of_not_mem G hu1 hu2,
            ← filter_neighborFinset_deleteEdge_of_not_mem G φ' hu1 hu2]
          exact hmaj' u
    · have hk2 : 2 ≤ k' := by
        by_contra hk1
        have hv1 := (φ' v₁).isLt
        have hv2 := (φ' v₂).isLt
        exact hsame (Fin.ext (by omega))
      let g := mergeColors hk2 (φ' v₁) (φ' v₂) hsame
      let φ : V → Fin (k' - 1) := g ∘ φ'
      have hsurj : Function.Surjective φ := (mergeColors_surjective hk2 _ _ hsame).comp hφ'.1
      have hcol_eq : φ v₁ = φ v₂ := mergeColors_eq hk2 _ _ hsame
      have hmaj : IsMajorityCColoring G φ := by
        rw [isMajorityCColoring_iff_card]
        have hmaj' := isMajorityCColoring_iff_card.mp hφ'.2
        intro u
        by_cases hu1 : u = v₁
        · subst hu1
          have hdeg := degree_deleteEdge_left G hadj
          have hmaj_u := hmaj' u
          have hsub : insert v₂ {w ∈ (G.deleteEdges {s(u, v₂)}).neighborFinset u | φ' w = φ' u} ⊆
              {w ∈ G.neighborFinset u | φ w = φ u} := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u w).mpr hadj, hcol_eq.symm⟩
            · obtain ⟨hw_adj, hw_col⟩ := Finset.mem_filter.mp hw'
              rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hw_adj
              exact Finset.mem_filter.mpr
                ⟨(G.mem_neighborFinset u w).mpr hw_adj.1, congrArg g hw_col⟩
          have hnotMem :
              v₂ ∉ {w ∈ (G.deleteEdges {s(u, v₂)}).neighborFinset u | φ' w = φ' u} := by
            simp [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
          have hcard : #{w ∈ (G.deleteEdges {s(u, v₂)}).neighborFinset u | φ' w = φ' u} + 1 ≤
              #{w ∈ G.neighborFinset u | φ w = φ u} := by
            rw [← Finset.card_insert_of_notMem hnotMem]
            exact Finset.card_le_card hsub
          omega
        · by_cases hu2 : u = v₂
          · subst hu2
            have hdeg := degree_deleteEdge_right G hadj
            have hmaj_u := hmaj' u
            have hsub : insert v₁ {w ∈ (G.deleteEdges {s(v₁, u)}).neighborFinset u | φ' w = φ' u} ⊆
                {w ∈ G.neighborFinset u | φ w = φ u} := by
              intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u w).mpr hadj.symm, hcol_eq⟩
              · obtain ⟨hw_adj, hw_col⟩ := Finset.mem_filter.mp hw'
                rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hw_adj
                exact Finset.mem_filter.mpr
                  ⟨(G.mem_neighborFinset u w).mpr hw_adj.1, congrArg g hw_col⟩
            have hnotMem :
                v₁ ∉ {w ∈ (G.deleteEdges {s(v₁, u)}).neighborFinset u | φ' w = φ' u} := by
              simp [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
            have hcard : #{w ∈ (G.deleteEdges {s(v₁, u)}).neighborFinset u | φ' w = φ' u} + 1 ≤
                #{w ∈ G.neighborFinset u | φ w = φ u} := by
              rw [← Finset.card_insert_of_notMem hnotMem]
              exact Finset.card_le_card hsub
            omega
          · have hsub : {w ∈ (G.deleteEdges {s(v₁, v₂)}).neighborFinset u | φ' w = φ' u} ⊆
                {w ∈ G.neighborFinset u | φ w = φ u} := by
              intro w hw
              obtain ⟨hw_adj, hw_col⟩ := Finset.mem_filter.mp hw
              rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hw_adj
              exact Finset.mem_filter.mpr
                ⟨(G.mem_neighborFinset u w).mpr hw_adj.1, congrArg g hw_col⟩
            rw [← degree_deleteEdge_eq_of_not_mem G hu1 hu2]
            exact (hmaj' u).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
      have hle : k' - 1 ≤ majorityCChromaticNum G :=
        IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj, hmaj⟩
      omega

private lemma merge_colors_for_vertex_deleteEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₁ v₂ : V} (hadj : G.Adj v₁ v₂)
    {k : ℕ} {φ : V → Fin k} (hφ : IsMajorityCKColoring G k φ)
    (hfail : ¬ (G.deleteEdges {s(v₁, v₂)}).degree v₁ ≤
      2 * #{w ∈ (G.deleteEdges {s(v₁, v₂)}).neighborFinset v₁ | φ w = φ v₁}) :
    ∃ (c₁ c₂ : Fin k), c₁ ≠ c₂ ∧ φ v₁ = c₁ ∧
      ∃ u₁ ∈ (G.deleteEdges {s(v₁, v₂)}).neighborFinset v₁, φ u₁ = c₂ := by
  have hmaj_v₁ := isMajorityCColoring_iff_card.mp hφ.2 v₁
  have hdeg := degree_deleteEdge_left G hadj
  have hcard := card_filter_neighborFinset_deleteEdge_ge G φ (v₁ := v₁) (v₂ := v₂) v₁
  have hsum : #{w ∈ (G.deleteEdges {s(v₁, v₂)}).neighborFinset v₁ | φ w = φ v₁} +
      #{w ∈ (G.deleteEdges {s(v₁, v₂)}).neighborFinset v₁ | φ w ≠ φ v₁} =
      (G.deleteEdges {s(v₁, v₂)}).degree v₁ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_filter_add_card_filter_not (fun w ↦ φ w = φ v₁)
  have hpos_diff : 0 < #{w ∈ (G.deleteEdges {s(v₁, v₂)}).neighborFinset v₁ | φ w ≠ φ v₁} := by
    omega
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hpos_diff
  obtain ⟨hu₁_adj, hu₁_ne⟩ := Finset.mem_filter.mp hu₁
  exact ⟨φ v₁, φ u₁, hu₁_ne.symm, rfl, u₁, hu₁_adj, rfl⟩

/-- Lower edge-deletion bound (`prop:G-e`): for any graph `G` and edge `e = s(v₁, v₂)` in `G`,
`majorityCChromaticNum G - 2 ≤ majorityCChromaticNum (G.deleteEdges {e})`. -/
theorem le_majorityCChromaticNum_deleteEdge {V : Type*} [Fintype V] (G : SimpleGraph V)
    {v₁ v₂ : V} (hadj : G.Adj v₁ v₂) :
    majorityCChromaticNum G - 2 ≤ majorityCChromaticNum (G.deleteEdges {s(v₁, v₂)}) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_isMaxMajorityCColoring G
  let G' := G.deleteEdges {s(v₁, v₂)}
  let k := majorityCChromaticNum G
  have hfix_other : ∀ {m : ℕ} (f : Fin k → Fin m) (u : V), u ≠ v₁ → u ≠ v₂ →
      G'.degree u ≤ 2 * #{w ∈ G'.neighborFinset u | (f ∘ φ) w = (f ∘ φ) u} := by
    intro m f u hu1 hu2
    have hmaj := isMajorityCColoring_iff_card.mp (hφ.2.comp f) u
    rwa [← degree_deleteEdge_eq_of_not_mem G hu1 hu2,
      ← filter_neighborFinset_deleteEdge_of_not_mem G (f ∘ φ) hu1 hu2] at hmaj
  have hfix_ge : ∀ {m : ℕ} (f : Fin k → Fin m) (u : V),
      G'.degree u ≤ 2 * #{w ∈ G'.neighborFinset u | φ w = φ u} →
      G'.degree u ≤ 2 * #{w ∈ G'.neighborFinset u | (f ∘ φ) w = (f ∘ φ) u} := by
    intro m f u hok
    refine hok.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
    intro w hw
    obtain ⟨ha, hc⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨ha, congrArg f hc⟩
  have hfix_with_diff : ∀ {m : ℕ} (f : Fin k → Fin m) (u : V),
      (∃ w ∈ G'.neighborFinset u, φ w ≠ φ u ∧ f (φ w) = f (φ u)) →
      G'.degree u ≤ 2 * #{w ∈ G'.neighborFinset u | (f ∘ φ) w = (f ∘ φ) u} := by
    intro m f u ⟨w₀, hw₀_adj, hw₀_ne, hw₀_eq⟩
    have hmaj := isMajorityCColoring_iff_card.mp hφ.2 u
    have hdeg_le : G'.degree u ≤ G.degree u :=
      SimpleGraph.degree_le_of_le (SimpleGraph.deleteEdges_le _)
    have hcard_ge : #{w ∈ G.neighborFinset u | φ w = φ u} ≤
        #{w ∈ G'.neighborFinset u | φ w = φ u} + 1 :=
      card_filter_neighborFinset_deleteEdge_ge G φ u
    have hsub : insert w₀ {w ∈ G'.neighborFinset u | φ w = φ u} ⊆
        {w ∈ G'.neighborFinset u | (f ∘ φ) w = (f ∘ φ) u} := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_filter.mpr ⟨hw₀_adj, hw₀_eq⟩
      · obtain ⟨ha, hc⟩ := Finset.mem_filter.mp hw'
        exact Finset.mem_filter.mpr ⟨ha, congrArg f hc⟩
    have hw₀_notMem : w₀ ∉ {w ∈ G'.neighborFinset u | φ w = φ u} := fun hm ↦
      hw₀_ne (Finset.mem_filter.mp hm).2
    have hcard2 : #{w ∈ G'.neighborFinset u | φ w = φ u} + 1 ≤
        #{w ∈ G'.neighborFinset u | (f ∘ φ) w = (f ∘ φ) u} := by
      rw [← Finset.card_insert_of_notMem hw₀_notMem]
      exact Finset.card_le_card hsub
    omega
  by_cases h1 : G'.degree v₁ ≤ 2 * #{w ∈ G'.neighborFinset v₁ | φ w = φ v₁}
  · by_cases h2 : G'.degree v₂ ≤ 2 * #{w ∈ G'.neighborFinset v₂ | φ w = φ v₂}
    · have hmaj' : IsMajorityCColoring G' φ := by
        rw [isMajorityCColoring_iff_card]
        intro u
        by_cases hu1 : u = v₁
        · rwa [hu1]
        · by_cases hu2 : u = v₂
          · rwa [hu2]
          · simpa using hfix_other id u hu1 hu2
      have hle : k ≤ majorityCChromaticNum G' :=
        IsMajorityCKColoring.le_majorityCChromaticNum ⟨hφ.1, hmaj'⟩
      change k - 2 ≤ majorityCChromaticNum G'
      omega
    · have h2' : ¬ (G.deleteEdges {s(v₂, v₁)}).degree v₂ ≤
          2 * #{w ∈ (G.deleteEdges {s(v₂, v₁)}).neighborFinset v₂ | φ w = φ v₂} := by
        rw [Sym2.eq_swap]
        exact h2
      obtain ⟨c₂, d₂, hne2, hφv₂, u₂, hu₂_adj, hu₂_col⟩ :=
        merge_colors_for_vertex_deleteEdge G hadj.symm hφ h2'
      have hu₂_adj' : u₂ ∈ G'.neighborFinset v₂ := by simpa [G', Sym2.eq_swap] using hu₂_adj
      have hk2 : 2 ≤ k := by
        by_contra hk1
        have hv2lt := c₂.isLt
        have hd2lt := d₂.isLt
        exact hne2 (Fin.ext (by omega))
      let f := mergeColors hk2 c₂ d₂ hne2
      have hsurj : Function.Surjective (f ∘ φ) := (mergeColors_surjective hk2 _ _ hne2).comp hφ.1
      have hmaj' : IsMajorityCColoring G' (f ∘ φ) := by
        rw [isMajorityCColoring_iff_card]
        intro u
        by_cases hu1 : u = v₁
        · subst hu1
          exact hfix_ge f u h1
        · by_cases hu2 : u = v₂
          · subst hu2
            refine hfix_with_diff f u ⟨u₂, hu₂_adj', ?_, ?_⟩
            · rw [hφv₂, hu₂_col]
              exact hne2.symm
            · rw [hφv₂, hu₂_col]
              exact (mergeColors_eq hk2 c₂ d₂ hne2).symm
          · exact hfix_other f u hu1 hu2
      have hle : k - 1 ≤ majorityCChromaticNum G' :=
        IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj, hmaj'⟩
      change k - 2 ≤ majorityCChromaticNum G'
      omega
  · obtain ⟨c₁, d₁, hne1, hφv₁, u₁, hu₁_adj, hu₁_col⟩ :=
      merge_colors_for_vertex_deleteEdge G hadj hφ h1
    have hk2 : 2 ≤ k := by
      by_contra hk1
      have hv1lt := c₁.isLt
      have hd1lt := d₁.isLt
      exact hne1 (Fin.ext (by omega))
    let f₁ := mergeColors hk2 c₁ d₁ hne1
    let φ₁ : V → Fin (k - 1) := f₁ ∘ φ
    have hsurj₁ : Function.Surjective φ₁ := (mergeColors_surjective hk2 _ _ hne1).comp hφ.1
    have h1_fixed : G'.degree v₁ ≤ 2 * #{w ∈ G'.neighborFinset v₁ | φ₁ w = φ₁ v₁} := by
      refine hfix_with_diff f₁ v₁ ⟨u₁, hu₁_adj, ?_, ?_⟩
      · rw [hφv₁, hu₁_col]
        exact hne1.symm
      · rw [hφv₁, hu₁_col]
        exact (mergeColors_eq hk2 c₁ d₁ hne1).symm
    by_cases h2 : G'.degree v₂ ≤ 2 * #{w ∈ G'.neighborFinset v₂ | φ₁ w = φ₁ v₂}
    · have hmaj₁ : IsMajorityCColoring G' φ₁ := by
        rw [isMajorityCColoring_iff_card]
        intro u
        by_cases hu1 : u = v₁
        · rwa [hu1]
        · by_cases hu2 : u = v₂
          · rwa [hu2]
          · exact hfix_other f₁ u hu1 hu2
      have hle : k - 1 ≤ majorityCChromaticNum G' :=
        IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj₁, hmaj₁⟩
      change k - 2 ≤ majorityCChromaticNum G'
      omega
    · have h2_orig_fail : ¬ G'.degree v₂ ≤ 2 * #{w ∈ G'.neighborFinset v₂ | φ w = φ v₂} := by
        intro h2ok
        apply h2
        exact hfix_ge f₁ v₂ h2ok
      have h2' : ¬ (G.deleteEdges {s(v₂, v₁)}).degree v₂ ≤
          2 * #{w ∈ (G.deleteEdges {s(v₂, v₁)}).neighborFinset v₂ | φ w = φ v₂} := by
        rw [Sym2.eq_swap]
        exact h2_orig_fail
      obtain ⟨c₂, d₂, hne2, hφv₂, u₂, hu₂_adj, hu₂_col⟩ :=
        merge_colors_for_vertex_deleteEdge G hadj.symm hφ h2'
      have hu₂_adj' : u₂ ∈ G'.neighborFinset v₂ := by simpa [G', Sym2.eq_swap] using hu₂_adj
      have hk3 : 3 ≤ k := by
        by_contra hk2_le
        have hk_eq : k = 2 := by omega
        have hcol_ne : φ₁ v₂ ≠ φ₁ u₂ := by
          intro heq
          apply h2
          have hok_sub : {w ∈ G'.neighborFinset v₂ | φ₁ w = φ₁ v₂} = G'.neighborFinset v₂ := by
            ext w
            simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro _
            apply Fin.ext
            have h1w := (φ₁ w).isLt
            have h1v := (φ₁ v₂).isLt
            omega
          rw [hok_sub, SimpleGraph.card_neighborFinset_eq_degree]
          omega
        exact hcol_ne (by
          apply Fin.ext
          have h1u := (φ₁ u₂).isLt
          have h1v := (φ₁ v₂).isLt
          omega)
      have hne12 : φ₁ v₂ ≠ φ₁ u₂ := by
        intro heq
        apply h2
        refine (hfix_with_diff f₁ v₂ ⟨u₂, hu₂_adj', ?_, ?_⟩)
        · rw [hφv₂, hu₂_col]
          exact hne2.symm
        · exact heq.symm
      have hk1_ge2 : 2 ≤ k - 1 := by omega
      let f₂ := mergeColors hk1_ge2 (φ₁ v₂) (φ₁ u₂) hne12
      let φ₂ : V → Fin (k - 1 - 1) := f₂ ∘ φ₁
      have hsurj₂ : Function.Surjective φ₂ :=
        (mergeColors_surjective hk1_ge2 _ _ hne12).comp hsurj₁
      have hmaj₂ : IsMajorityCColoring G' φ₂ := by
        rw [isMajorityCColoring_iff_card]
        intro u
        by_cases hu1 : u = v₁
        · subst hu1
          refine h1_fixed.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
          intro w hw
          obtain ⟨ha, hc⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨ha, congrArg f₂ hc⟩
        · by_cases hu2 : u = v₂
          · have hmaj_v₂ := isMajorityCColoring_iff_card.mp hφ.2 v₂
            have hdeg_le : G'.degree v₂ ≤ G.degree v₂ :=
              SimpleGraph.degree_le_of_le (SimpleGraph.deleteEdges_le _)
            have hcard_ge : #{w ∈ G.neighborFinset v₂ | φ w = φ v₂} ≤
                #{w ∈ G'.neighborFinset v₂ | φ w = φ v₂} + 1 :=
              card_filter_neighborFinset_deleteEdge_ge G φ v₂
            have hsub1 : {w ∈ G'.neighborFinset v₂ | φ w = φ v₂} ⊆
                {w ∈ G'.neighborFinset v₂ | φ₁ w = φ₁ v₂} := by
              intro w hw
              obtain ⟨ha, hc⟩ := Finset.mem_filter.mp hw
              exact Finset.mem_filter.mpr ⟨ha, congrArg f₁ hc⟩
            have hsub2 : insert u₂ {w ∈ G'.neighborFinset v₂ | φ₁ w = φ₁ v₂} ⊆
                {w ∈ G'.neighborFinset v₂ | φ₂ w = φ₂ v₂} := by
              intro w hw
              rcases Finset.mem_insert.mp hw with hw_eq | hw'
              · rw [hw_eq]
                exact Finset.mem_filter.mpr
                  ⟨hu₂_adj', (mergeColors_eq hk1_ge2 (φ₁ v₂) (φ₁ u₂) hne12).symm⟩
              · obtain ⟨ha, hc⟩ := Finset.mem_filter.mp hw'
                exact Finset.mem_filter.mpr ⟨ha, congrArg f₂ hc⟩
            have hu₂_notMem : u₂ ∉ {w ∈ G'.neighborFinset v₂ | φ₁ w = φ₁ v₂} := fun hm ↦
              hne12 (Finset.mem_filter.mp hm).2.symm
            have hcard_step1 : #{w ∈ G'.neighborFinset v₂ | φ w = φ v₂} ≤
                #{w ∈ G'.neighborFinset v₂ | φ₁ w = φ₁ v₂} :=
              Finset.card_le_card hsub1
            have hcard_step2 : #{w ∈ G'.neighborFinset v₂ | φ₁ w = φ₁ v₂} + 1 ≤
                #{w ∈ G'.neighborFinset v₂ | φ₂ w = φ₂ v₂} := by
              rw [← Finset.card_insert_of_notMem hu₂_notMem]
              exact Finset.card_le_card hsub2
            subst hu2
            omega
          · exact hfix_other (f₂ ∘ f₁) u hu1 hu2
      have hle : k - 1 - 1 ≤ majorityCChromaticNum G' :=
        IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj₂, hmaj₂⟩
      change k - 2 ≤ majorityCChromaticNum G'
      omega

end EdgeDeletion

end Papers.arxiv_2604_20752
