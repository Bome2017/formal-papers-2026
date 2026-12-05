module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Wang, "On the hitting time of
   Hamiltonicity in bipartite Dirac graphs", arXiv:2606.11992v1, https://arxiv.org/abs/2606.11992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11992.Defs
public import Papers.arxiv_2606_11992.RandomModels
public import Papers.arxiv_2606_11992.TwoFactors

import Mathlib.Probability.UniformOn

/-!
# Counterexample at the Moon–Moser Minimum-Degree Threshold

This module formalizes Proposition 4.1 (lines 824–835) of arXiv:2606.11992v1
(*On the hitting time of Hamiltonicity in bipartite Dirac graphs*, Yiting Wang):
pushing the minimum-degree condition of Theorem 1.2 all the way down to the Moon–Moser threshold
`(n + 1)/2` no longer guarantees `τ_2(G) = τ_ℋ(G)` with high probability.

Specifically, for every `m ≥ 3` and `n = 2 * m + 1`, we construct the balanced bipartite graph
`G = moonMoserCounterexampleGraph m` on `4 * m + 2 = 2 * n` vertices with bipartition
`A = A₀ ∪ A₁` (`|A₀| = m`, `|A₁| = m + 1`) and `B = B₀ ∪ B₁` (`|B₀| = m + 1`, `|B₁| = m`),
complete bipartite between `(A₀, B₀)`, `(A₁, B₀)`, and `(A₁, B₁)` and empty between `(A₀, B₁)`:

1. `G` is a balanced bipartite graph with part size `n = 2 * m + 1` and minimum degree
   `δ(G) = m + 1 = (n + 1) / 2`.
2. Any spanning subgraph `H ≤ G` in which at least `3` vertices of `B₀` have at most `1` neighbor
   in `A₀` is non-Hamiltonian, by double counting edges incident to `A₀` in a Hamilton cycle.
3. Under the uniform random edge ordering `edgeOrderMeasure G`, the event `τ_2(G) < τ_ℋ(G)` has
   strictly positive probability.

## Main declarations

* `Papers.«arxiv-2606.11992».leftPart`, `Papers.«arxiv-2606.11992».rightPart`,
  `Papers.«arxiv-2606.11992».counterexampleA₀`, `Papers.«arxiv-2606.11992».counterexampleA₁`,
  `Papers.«arxiv-2606.11992».counterexampleB₀`, `Papers.«arxiv-2606.11992».counterexampleB₁`,
  `Papers.«arxiv-2606.11992».moonMoserCounterexampleGraph`: vertex partition and construction of
  the counterexample graph on `4 * m + 2` vertices.
* `Papers.«arxiv-2606.11992».moonMoserCounterexampleGraph_isBalancedBipartite`,
  `Papers.«arxiv-2606.11992».moonMoserCounterexampleGraph_minDeg`: verification that
  `moonMoserCounterexampleGraph m` is balanced bipartite with part size `2 * m + 1` and minimum
  degree `m + 1`.
* `Papers.«arxiv-2606.11992».not_isHamiltonian_of_three_low_deg_B₀`: double-counting obstruction
  preventing Hamiltonicity whenever at least `3` vertices in `B₀` send at most `1` edge to `A₀`.
* `Papers.«arxiv-2606.11992».tauTwo_lt_tauHam_moonMoserCounterexample`,
  `Papers.«arxiv-2606.11992».prop_counter_example`: positive probability of `τ_2(G) < τ_ℋ(G)` at
  the Moon–Moser minimum-degree threshold `δ(G) = (n + 1) / 2`.

## Source correspondence

* `arxiv__1_.tex`: Proposition 4.1 (lines 824–835).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_11992

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

/-! ### 1. Vertex Partition and Graph Construction -/

section GraphConstruction

/-- Left color class `Finset.univ.image Sum.inl` in `Fin n ⊕ Fin n`. -/
def leftPart {n : ℕ} : Finset (Fin n ⊕ Fin n) :=
  Finset.univ.image Sum.inl

/-- Right color class `Finset.univ.image Sum.inr` in `Fin n ⊕ Fin n`. -/
def rightPart {n : ℕ} : Finset (Fin n ⊕ Fin n) :=
  Finset.univ.image Sum.inr

/-- The subset `A₀ = {Sum.inl i | i.val < m}` of `leftPart` of cardinality `m`. -/
def counterexampleA₀ (m : ℕ) : Finset (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) :=
  (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ i.val < m).image Sum.inl

/-- The subset `A₁ = {Sum.inl i | m ≤ i.val}` of `leftPart` of cardinality `m + 1`. -/
def counterexampleA₁ (m : ℕ) : Finset (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) :=
  (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ m ≤ i.val).image Sum.inl

/-- The subset `B₀ = {Sum.inr j | j.val < m + 1}` of `rightPart` of cardinality `m + 1`. -/
def counterexampleB₀ (m : ℕ) : Finset (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) :=
  (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ j.val < m + 1).image Sum.inr

/-- The subset `B₁ = {Sum.inr j | m + 1 ≤ j.val}` of `rightPart` of cardinality `m`. -/
def counterexampleB₁ (m : ℕ) : Finset (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) :=
  (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ m + 1 ≤ j.val).image Sum.inr

/-- Balanced bipartite graph on `4 * m + 2 = 2 * (2 * m + 1)` vertices with parts `A = A₀ ∪ A₁`
(`#A₀ = m`, `#A₁ = m + 1`) and `B = B₀ ∪ B₁` (`#B₀ = m + 1`, `#B₁ = m`), complete bipartite
between `(A₀, B₀)`, `(A₁, B₀)`, and `(A₁, B₁)`, and with no edges between `A₀` and `B₁`. -/
def moonMoserCounterexampleGraph (m : ℕ) :
    SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inr j => i.val < m → j.val < m + 1
    | Sum.inr j, Sum.inl i => i.val < m → j.val < m + 1
    | _, _ => False
  symm := ⟨fun x y h ↦ by rcases x with i | j <;> rcases y with i' | j' <;> exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with i | j <;> exact h⟩

@[simp]
theorem mem_leftPart_inl {n : ℕ} (i : Fin n) : Sum.inl i ∈ (leftPart : Finset (Fin n ⊕ Fin n)) :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

@[simp]
theorem not_mem_leftPart_inr {n : ℕ} (j : Fin n) :
    Sum.inr j ∉ (leftPart : Finset (Fin n ⊕ Fin n)) := by
  simp [leftPart]

@[simp]
theorem mem_rightPart_inr {n : ℕ} (j : Fin n) :
    Sum.inr j ∈ (rightPart : Finset (Fin n ⊕ Fin n)) :=
  Finset.mem_image_of_mem _ (Finset.mem_univ j)

@[simp]
theorem not_mem_rightPart_inl {n : ℕ} (i : Fin n) :
    Sum.inl i ∉ (rightPart : Finset (Fin n ⊕ Fin n)) := by
  simp [rightPart]

@[simp]
theorem card_leftPart (n : ℕ) : #(leftPart : Finset (Fin n ⊕ Fin n)) = n := by
  rw [leftPart, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
    Fintype.card_fin]

@[simp]
theorem card_rightPart (n : ℕ) : #(rightPart : Finset (Fin n ⊕ Fin n)) = n := by
  rw [rightPart, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
    Fintype.card_fin]

@[simp]
theorem mem_counterexampleA₀_inl (m : ℕ) (i : Fin (2 * m + 1)) :
    Sum.inl i ∈ counterexampleA₀ m ↔ i.val < m := by
  simp [counterexampleA₀]

@[simp]
theorem not_mem_counterexampleA₀_inr (m : ℕ) (j : Fin (2 * m + 1)) :
    Sum.inr j ∉ counterexampleA₀ m := by
  simp [counterexampleA₀]

@[simp]
theorem mem_counterexampleA₁_inl (m : ℕ) (i : Fin (2 * m + 1)) :
    Sum.inl i ∈ counterexampleA₁ m ↔ m ≤ i.val := by
  simp [counterexampleA₁]

@[simp]
theorem not_mem_counterexampleA₁_inr (m : ℕ) (j : Fin (2 * m + 1)) :
    Sum.inr j ∉ counterexampleA₁ m := by
  simp [counterexampleA₁]

@[simp]
theorem mem_counterexampleB₀_inr (m : ℕ) (j : Fin (2 * m + 1)) :
    Sum.inr j ∈ counterexampleB₀ m ↔ j.val < m + 1 := by
  simp [counterexampleB₀]

@[simp]
theorem not_mem_counterexampleB₀_inl (m : ℕ) (i : Fin (2 * m + 1)) :
    Sum.inl i ∉ counterexampleB₀ m := by
  simp [counterexampleB₀]

@[simp]
theorem mem_counterexampleB₁_inr (m : ℕ) (j : Fin (2 * m + 1)) :
    Sum.inr j ∈ counterexampleB₁ m ↔ m + 1 ≤ j.val := by
  simp [counterexampleB₁]

private lemma card_fin_filter_lt {N k : ℕ} (hk : k ≤ N) :
    #(Finset.univ.filter fun i : Fin N ↦ i.val < k) = k := by
  refine (Finset.card_bij
    (s := Finset.univ.filter fun i : Fin N ↦ i.val < k)
    (t := (Finset.univ : Finset (Fin k)))
    (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)).trans ?_
  simp

private lemma card_fin_filter_ge {N k d : ℕ} (hk : k + d = N) :
    #(Finset.univ.filter fun i : Fin N ↦ k ≤ i.val) = d := by
  refine (Finset.card_bij
    (s := Finset.univ.filter fun i : Fin N ↦ k ≤ i.val)
    (t := (Finset.univ : Finset (Fin d)))
    (fun i hi ↦ ⟨i.val - k, by have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hv := Fin.mk.inj h
      exact Fin.ext (by omega))
    (fun j _ ↦ ⟨⟨k + j.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp)⟩)).trans ?_
  simp

/-- Cardinality `#(counterexampleA₀ m) = m`. -/
theorem card_counterexampleA₀ (m : ℕ) : #(counterexampleA₀ m) = m := by
  rw [counterexampleA₀, Finset.card_image_of_injective _ Sum.inl_injective]
  exact card_fin_filter_lt (by omega)

/-- Cardinality `#(counterexampleA₁ m) = m + 1`. -/
theorem card_counterexampleA₁ (m : ℕ) : #(counterexampleA₁ m) = m + 1 := by
  rw [counterexampleA₁, Finset.card_image_of_injective _ Sum.inl_injective]
  exact card_fin_filter_ge (by omega)

/-- Cardinality `#(counterexampleB₀ m) = m + 1`. -/
theorem card_counterexampleB₀ (m : ℕ) : #(counterexampleB₀ m) = m + 1 := by
  rw [counterexampleB₀, Finset.card_image_of_injective _ Sum.inr_injective]
  exact card_fin_filter_lt (by omega)

/-- Cardinality `#(counterexampleB₁ m) = m`. -/
theorem card_counterexampleB₁ (m : ℕ) : #(counterexampleB₁ m) = m := by
  rw [counterexampleB₁, Finset.card_image_of_injective _ Sum.inr_injective]
  exact card_fin_filter_ge (by omega)

@[simp]
theorem moonMoserCounterexampleGraph_adj_inl_inl (m : ℕ) (i₁ i₂ : Fin (2 * m + 1)) :
    ¬ (moonMoserCounterexampleGraph m).Adj (Sum.inl i₁) (Sum.inl i₂) :=
  not_false

@[simp]
theorem moonMoserCounterexampleGraph_adj_inr_inr (m : ℕ) (j₁ j₂ : Fin (2 * m + 1)) :
    ¬ (moonMoserCounterexampleGraph m).Adj (Sum.inr j₁) (Sum.inr j₂) :=
  not_false

@[simp]
theorem moonMoserCounterexampleGraph_adj_inl_inr (m : ℕ) (i j : Fin (2 * m + 1)) :
    (moonMoserCounterexampleGraph m).Adj (Sum.inl i) (Sum.inr j) ↔ (i.val < m → j.val < m + 1) :=
  Iff.rfl

@[simp]
theorem moonMoserCounterexampleGraph_adj_inr_inl (m : ℕ) (j i : Fin (2 * m + 1)) :
    (moonMoserCounterexampleGraph m).Adj (Sum.inr j) (Sum.inl i) ↔ (i.val < m → j.val < m + 1) :=
  Iff.rfl

end GraphConstruction

/-! ### 2. Bipartiteness and Minimum Degree of the Counterexample Graph -/

section BipartiteAndMinDeg

/-- Degree of a vertex as the cardinality of its filtered adjacency finset. -/
theorem degree_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.degree v = #(Finset.univ.filter fun w ↦ G.Adj v w) := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

/-- `moonMoserCounterexampleGraph m` is a balanced bipartite graph on `2 * (2 * m + 1)` vertices
with color classes `leftPart` and `rightPart` of size `2 * m + 1`. -/
theorem moonMoserCounterexampleGraph_isBalancedBipartite (m : ℕ) :
    IsBalancedBipartite (moonMoserCounterexampleGraph m) leftPart rightPart (2 * m + 1) := by
  refine ⟨⟨?_, ?_⟩, ?_, card_leftPart (2 * m + 1), card_rightPart (2 * m + 1)⟩
  · rw [Set.disjoint_left]
    intro x hxL hxR
    rcases x with i | j
    · exact not_mem_rightPart_inl i (Finset.mem_coe.mp hxR)
    · exact not_mem_leftPart_inr j (Finset.mem_coe.mp hxL)
  · intro x y hadj
    rcases x with i | j <;> rcases y with i' | j'
    · exact (moonMoserCounterexampleGraph_adj_inl_inl m i i' hadj).elim
    · exact Or.inl ⟨Finset.mem_coe.mpr (mem_leftPart_inl i),
        Finset.mem_coe.mpr (mem_rightPart_inr j')⟩
    · exact Or.inr ⟨Finset.mem_coe.mpr (mem_rightPart_inr j),
        Finset.mem_coe.mpr (mem_leftPart_inl i')⟩
    · exact (moonMoserCounterexampleGraph_adj_inr_inr m j j' hadj).elim
  · ext x
    rcases x with i | j <;> simp

private lemma moonMoserCounterexampleGraph_degree_eq (m : ℕ)
    [DecidableRel (moonMoserCounterexampleGraph m).Adj]
    (v : Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) :
    (moonMoserCounterexampleGraph m).degree v =
      match v with
      | Sum.inl i => if i.val < m then m + 1 else 2 * m + 1
      | Sum.inr j => if j.val < m + 1 then 2 * m + 1 else m + 1 := by
  rw [degree_eq_card_filter]
  rcases v with i | j <;> dsimp only
  · by_cases hi : i.val < m
    · have hnbr : (Finset.univ.filter fun y ↦
          (moonMoserCounterexampleGraph m).Adj (Sum.inl i) y) = counterexampleB₀ m := by
        ext y; rcases y with i' | j' <;> simp [hi]
      rw [hnbr, card_counterexampleB₀]; simp [hi]
    · have hnbr : (Finset.univ.filter fun y ↦
          (moonMoserCounterexampleGraph m).Adj (Sum.inl i) y) = rightPart := by
        ext y; rcases y with i' | j' <;> simp [hi]
      rw [hnbr, card_rightPart]; simp [hi]
  · by_cases hj : j.val < m + 1
    · have hnbr : (Finset.univ.filter fun y ↦
          (moonMoserCounterexampleGraph m).Adj (Sum.inr j) y) = leftPart := by
        ext y; rcases y with i' | j' <;> simp [hj]
      rw [hnbr, card_leftPart]; simp [hj]
    · have hnbr : (Finset.univ.filter fun y ↦
          (moonMoserCounterexampleGraph m).Adj (Sum.inr j) y) = counterexampleA₁ m := by
        ext y
        rcases y with i' | j'
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            moonMoserCounterexampleGraph_adj_inr_inl, mem_counterexampleA₁_inl]
          constructor <;> intro h <;> omega
        · simp [counterexampleA₁]
      rw [hnbr, card_counterexampleA₁]; simp [hj]

/-- The minimum degree of `moonMoserCounterexampleGraph m` equals `m + 1` (which is
`((2 * m + 1) + 1) / 2`, matching the Moon–Moser threshold `(n + 1) / 2`). -/
theorem moonMoserCounterexampleGraph_minDeg (m : ℕ) :
    minDeg (moonMoserCounterexampleGraph m) = m + 1 := by
  classical
  let G := moonMoserCounterexampleGraph m
  have hge : ∀ v : Fin (2 * m + 1) ⊕ Fin (2 * m + 1), m + 1 ≤ G.degree v := by
    intro v
    rw [moonMoserCounterexampleGraph_degree_eq]
    rcases v with i | j <;> dsimp only <;> split_ifs <;> omega
  let v₀ : Fin (2 * m + 1) ⊕ Fin (2 * m + 1) := Sum.inl ⟨0, by omega⟩
  have hv₀_deg : G.degree v₀ = m + 1 := by
    rw [moonMoserCounterexampleGraph_degree_eq]
    dsimp only [v₀]
    split_ifs <;> omega
  have : Nonempty (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) := ⟨v₀⟩
  obtain ⟨vmin, _⟩ := G.exists_minimal_degree_vertex
  have hmin_ge : m + 1 ≤ G.minDegree := by
    have := G.minDegree_le_degree vmin; have := hge vmin; omega
  have hmin_le : G.minDegree ≤ m + 1 := hv₀_deg ▸ G.minDegree_le_degree v₀
  change G.minDegree = m + 1
  omega

end BipartiteAndMinDeg

/-! ### 3. Non-Hamiltonicity Obstruction via Double Counting on `A₀` -/

section NonHamiltonianObstruction

private lemma cycleGraph_degree_eq_two {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    (cycleGraph n).degree x = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

private lemma exists_twoRegular_le_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hN : 3 ≤ Fintype.card V) (hH : H.IsHamiltonian) :
    ∃ (C : SimpleGraph V) (_ : DecidableRel C.Adj),
      C ≤ H ∧ ∀ v : V, #(Finset.univ.filter fun w ↦ C.Adj v w) = 2 := by
  classical
  let N := Fintype.card V
  obtain ⟨f⟩ := (isHamiltonian_iff_cycleGraph_isContained hN).mp hH
  let e : Fin N ≃ V :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp⟩)
  let C : SimpleGraph V := (cycleGraph N).map e.toEmbedding
  refine ⟨C, inferInstance, ?_, ?_⟩
  · intro u v huv
    rw [map_adj] at huv
    obtain ⟨x, y, hxy, rfl, rfl⟩ := huv
    exact f.1.map_rel hxy
  · intro v
    have hdeg_eq : #(Finset.univ.filter fun w ↦ C.Adj v w) =
        (cycleGraph N).degree (e.symm v) := by
      rw [degree_eq_card_filter]
      refine Finset.card_bij (fun w _ ↦ e.symm w) (fun w hw ↦ ?_)
        (fun _ _ _ _ h ↦ e.symm.injective h)
        (fun x hx ↦ ⟨e x, ?_, e.symm_apply_apply x⟩)
      · rw [Finset.mem_filter, map_adj] at hw
        obtain ⟨_, x, y, hxy, hxv, hyw⟩ := hw
        have hx : e.symm v = x := e.symm_apply_eq.mpr hxv.symm
        have hy : e.symm w = y := e.symm_apply_eq.mpr hyw.symm
        rw [Finset.mem_filter, hx, hy]
        exact ⟨Finset.mem_univ _, hxy⟩
      · rw [Finset.mem_filter] at hx ⊢
        rw [map_adj]
        exact ⟨Finset.mem_univ _, e.symm v, x, hx.2, e.apply_symm_apply v, rfl⟩
    rw [hdeg_eq]
    exact cycleGraph_degree_eq_two hN (e.symm v)

/-- **Double-counting obstruction for Proposition 4.1**: If `H ≤ moonMoserCounterexampleGraph m`
contains at least `3` distinct vertices in `B₀` each having at most `1` neighbor in `A₀`, then
`H` is not Hamiltonian. -/
theorem not_isHamiltonian_of_three_low_deg_B₀ {m : ℕ}
    {H : SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1))} [DecidableRel H.Adj]
    (hHG : H ≤ moonMoserCounterexampleGraph m)
    {S : Finset (Fin (2 * m + 1) ⊕ Fin (2 * m + 1))}
    (hSB₀ : S ⊆ counterexampleB₀ m) (hScard : 3 ≤ #S)
    (hSlow : ∀ b ∈ S, #((counterexampleA₀ m).filter fun a ↦ H.Adj a b) ≤ 1) :
    ¬ H.IsHamiltonian := by
  classical
  intro hHam
  have hS_le_B₀ : #S ≤ m + 1 := card_counterexampleB₀ m ▸ Finset.card_le_card hSB₀
  have hm2 : 2 ≤ m := by omega
  have hcardV : 3 ≤ Fintype.card (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨C, instC, hCH, hCdeg⟩ := exists_twoRegular_le_of_isHamiltonian hcardV hHam
  let A₀ := counterexampleA₀ m
  let B₀ := counterexampleB₀ m
  have hsum_A₀ : ∑ a ∈ A₀, #(Finset.univ.filter fun b ↦ C.Adj a b) = 2 * m := by
    rw [Finset.sum_congr rfl (fun a _ ↦ hCdeg a), Finset.sum_const, smul_eq_mul,
      card_counterexampleA₀, mul_comm]
  have hdbl : ∑ a ∈ A₀, #(Finset.univ.filter fun b ↦ C.Adj a b) =
      ∑ b ∈ B₀, #(A₀.filter fun a ↦ C.Adj a b) := by
    have hfib : ∀ a ∈ A₀,
        #(Finset.univ.filter fun b ↦ C.Adj a b) = #(B₀.filter fun b ↦ C.Adj a b) := by
      intro a ha
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hadj ↦ ⟨?_, hadj⟩, fun h ↦ h.2⟩
      have hadjG := hHG (hCH hadj)
      rcases a with i | j
      · have hi : i.val < m := (mem_counterexampleA₀_inl m i).mp ha
        rcases b with i' | j'
        · exact (moonMoserCounterexampleGraph_adj_inl_inl m i i' hadjG).elim
        · exact (mem_counterexampleB₀_inr m j').mpr (hadjG hi)
      · exact (not_mem_counterexampleA₀_inr m j ha).elim
    rw [Finset.sum_congr rfl hfib]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  have hsplit_B₀ : ∑ b ∈ B₀, #(A₀.filter fun a ↦ C.Adj a b) =
      (∑ b ∈ S, #(A₀.filter fun a ↦ C.Adj a b)) +
        ∑ b ∈ B₀ \ S, #(A₀.filter fun a ↦ C.Adj a b) :=
    (Finset.sum_sdiff (s₁ := S) (s₂ := B₀) hSB₀).symm.trans (add_comm _ _)
  have hsum_S : ∑ b ∈ S, #(A₀.filter fun a ↦ C.Adj a b) ≤ #S := by
    calc
      ∑ b ∈ S, #(A₀.filter fun a ↦ C.Adj a b)
          ≤ ∑ _b ∈ S, 1 := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            have hleH : #(A₀.filter fun a ↦ C.Adj a b) ≤ #(A₀.filter fun a ↦ H.Adj a b) :=
              Finset.card_le_card fun a ha ↦ Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp ha).1, hCH (Finset.mem_filter.mp ha).2⟩
            exact hleH.trans (hSlow b hb)
      _ = #S := by simp
  have hsum_rest : ∑ b ∈ B₀ \ S, #(A₀.filter fun a ↦ C.Adj a b) ≤ 2 * (m + 1 - #S) := by
    calc
      ∑ b ∈ B₀ \ S, #(A₀.filter fun a ↦ C.Adj a b)
          ≤ ∑ _b ∈ B₀ \ S, 2 := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            have hleN : #(A₀.filter fun a ↦ C.Adj a b) ≤
                #(Finset.univ.filter fun a ↦ C.Adj b a) :=
              Finset.card_le_card fun a ha ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.symm⟩
            have hCb := hCdeg b
            omega
      _ = 2 * #(B₀ \ S) := by simp [mul_comm]
      _ = 2 * (m + 1 - #S) := by
            rw [Finset.card_sdiff_of_subset hSB₀, card_counterexampleB₀]
  omega

end NonHamiltonianObstruction

/-! ### 4. Witness Subgraph, Edge Permutation, and Positive Probability (`τ_2 < τ_ℋ`) -/

section PositiveProbability

/-- Concrete spanning subgraph `H₀ ≤ moonMoserCounterexampleGraph m` (for `m ≥ 3`) having
minimum degree at least `2` while restricting each of the `3` vertices `Sum.inr 0`, `Sum.inr 1`,
`Sum.inr 2` in `B₀` to at most `1` neighbor in `A₀`. -/
private def counterexampleWitnessSubgraph (m : ℕ) :
    SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inr j =>
        (m ≤ i.val) ∨ (j.val < m + 1 ∧ (j.val < 3 → i.val = j.val))
    | Sum.inr j, Sum.inl i =>
        (m ≤ i.val) ∨ (j.val < m + 1 ∧ (j.val < 3 → i.val = j.val))
    | _, _ => False
  symm := ⟨fun x y h ↦ by rcases x with i | j <;> rcases y with i' | j' <;> exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with i | j <;> exact h⟩

private lemma counterexampleWitnessSubgraph_le (m : ℕ) :
    counterexampleWitnessSubgraph m ≤ moonMoserCounterexampleGraph m := by
  intro x y hadj
  rcases x with i | j <;> rcases y with i' | j' <;>
    simp only [counterexampleWitnessSubgraph, moonMoserCounterexampleGraph] at hadj ⊢
  · intro hi; rcases hadj with hm | ⟨hj, _⟩ <;> [omega; exact hj]
  · intro hi; rcases hadj with hm | ⟨hj, _⟩ <;> [omega; exact hj]

private lemma two_le_degree_of_two_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (w₁ : V) (w₂ : V) (hne : w₁ ≠ w₂)
    (h₁ : G.Adj v w₁) (h₂ : G.Adj v w₂) :
    2 ≤ G.degree v := by
  classical
  rw [degree_eq_card_filter]
  have hsub : ({w₁, w₂} : Finset V) ⊆ Finset.univ.filter fun w ↦ G.Adj v w := by
    intro w hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact h₁
    · rw [Finset.mem_singleton.mp hw']; exact h₂
  calc
    2 = #({w₁, w₂} : Finset V) := (Finset.card_pair hne).symm
    _ ≤ #(Finset.univ.filter fun w ↦ G.Adj v w) := Finset.card_le_card hsub

private lemma two_le_minDeg_counterexampleWitnessSubgraph {m : ℕ} (hm : 3 ≤ m) :
    2 ≤ minDeg (counterexampleWitnessSubgraph m) := by
  classical
  let H₀ := counterexampleWitnessSubgraph m
  have hdeg_ge2 : ∀ v : Fin (2 * m + 1) ⊕ Fin (2 * m + 1), 2 ≤ H₀.degree v := by
    intro v
    rcases v with i | j
    · by_cases hi : i.val < m
      · by_cases hi3 : i.val < 3
        · refine two_le_degree_of_two_adj
            (Sum.inr ⟨i.val, by omega⟩) (Sum.inr ⟨3, by omega⟩) ?_ ?_ ?_
          · intro h; injection h with hj; have := Fin.mk.inj hj; omega
          · simp [H₀, counterexampleWitnessSubgraph, hi3]; omega
          · simp [H₀, counterexampleWitnessSubgraph]; omega
        · refine two_le_degree_of_two_adj
            (Sum.inr ⟨3, by omega⟩) (Sum.inr ⟨4, by omega⟩) ?_ ?_ ?_
          · intro h; injection h with hj; have := Fin.mk.inj hj; omega
          · simp [H₀, counterexampleWitnessSubgraph]; omega
          · simp [H₀, counterexampleWitnessSubgraph]; omega
      · refine two_le_degree_of_two_adj
          (Sum.inr ⟨0, by omega⟩) (Sum.inr ⟨1, by omega⟩) ?_ ?_ ?_
        · intro h; injection h with hj; have := Fin.mk.inj hj; omega
        · simp [H₀, counterexampleWitnessSubgraph]; omega
        · simp [H₀, counterexampleWitnessSubgraph]; omega
    · refine two_le_degree_of_two_adj
        (Sum.inl ⟨m, by omega⟩) (Sum.inl ⟨m + 1, by omega⟩) ?_ ?_ ?_
      · intro h; injection h with hi; have := Fin.mk.inj hi; omega
      · simp [H₀, counterexampleWitnessSubgraph]
      · simp [H₀, counterexampleWitnessSubgraph]
  have : Nonempty (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) := ⟨Sum.inl ⟨0, by omega⟩⟩
  obtain ⟨vmin, _⟩ := H₀.exists_minimal_degree_vertex
  have h1 := H₀.minDegree_le_degree vmin; have h2 := hdeg_ge2 vmin
  change 2 ≤ H₀.minDegree
  omega

private lemma counterexampleWitnessSubgraph_not_isHamiltonian {m : ℕ} (hm : 3 ≤ m) :
    ¬ (counterexampleWitnessSubgraph m).IsHamiltonian := by
  classical
  let b₀ : Fin (2 * m + 1) ⊕ Fin (2 * m + 1) := Sum.inr ⟨0, by omega⟩
  let b₁ : Fin (2 * m + 1) ⊕ Fin (2 * m + 1) := Sum.inr ⟨1, by omega⟩
  let b₂ : Fin (2 * m + 1) ⊕ Fin (2 * m + 1) := Sum.inr ⟨2, by omega⟩
  let S : Finset (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) := {b₀, b₁, b₂}
  have hb01 : b₀ ≠ b₁ := by intro h; injection h with hj; have := Fin.mk.inj hj; omega
  have hb02 : b₀ ≠ b₂ := by intro h; injection h with hj; have := Fin.mk.inj hj; omega
  have hb12 : b₁ ≠ b₂ := by intro h; injection h with hj; have := Fin.mk.inj hj; omega
  have hScard : #S = 3 := by simp [S, hb01, hb02, hb12]
  have hSB₀ : S ⊆ counterexampleB₀ m := by
    intro b hb
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> simp [b₀, b₁, b₂] <;> omega
  refine not_isHamiltonian_of_three_low_deg_B₀
    (counterexampleWitnessSubgraph_le m) hSB₀ (by omega) ?_
  intro b hb
  have hlow_k : ∀ (k : ℕ) (hk : k < 3),
      #((counterexampleA₀ m).filter fun a ↦
        (counterexampleWitnessSubgraph m).Adj a (Sum.inr ⟨k, by omega⟩)) ≤ 1 := by
    intro k hk
    have hsub : ((counterexampleA₀ m).filter fun a ↦
        (counterexampleWitnessSubgraph m).Adj a (Sum.inr ⟨k, by omega⟩)) ⊆
        {Sum.inl ⟨k, by omega⟩} := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haA₀, hadj⟩
      rcases a with i | j
      · have hi : i.val < m := (mem_counterexampleA₀_inl m i).mp haA₀
        simp only [counterexampleWitnessSubgraph] at hadj
        rcases hadj with hmi | ⟨_, hik⟩
        · omega
        · rw [Finset.mem_singleton]; exact congrArg Sum.inl (Fin.ext (hik hk))
      · exact (not_mem_counterexampleA₀_inr m j haA₀).elim
    exact (Finset.card_le_card hsub).trans (by simp)
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · exact hlow_k 0 (by omega)
  · exact hlow_k 1 (by omega)
  · exact hlow_k 2 (by omega)

private lemma exists_perm_processGraph_eq {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (hHG : H ≤ G) :
    ∃ σ : Equiv.Perm (edgeFin G), processGraph G σ (edgeCount H) = H := by
  classical
  let k := edgeCount H
  have hk : k ≤ edgeCount G := edgeCount_mono hHG
  let eH : edgeFin H ≃ Fin k := edgeFinEquiv H
  let rem : Finset (edgeFin G) := Finset.univ.filter fun e : edgeFin G ↦ e.1 ∉ edgeFin H
  have hrem_card : #rem = edgeCount G - k := by
    let embedE : edgeFin H → edgeFin G := fun e ↦ ⟨e.1, edgeFin_mono hHG e.2⟩
    have hsub_map : (edgeFin H).attach.image embedE =
        Finset.univ.filter fun e : edgeFin G ↦ e.1 ∈ edgeFin H := by
      ext x
      simp only [embedE, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_filter, Finset.mem_univ]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x.1, hx, Subtype.ext rfl⟩⟩
    have hcard_in : #(Finset.univ.filter fun e : edgeFin G ↦ e.1 ∈ edgeFin H) = k := by
      rw [← hsub_map,
        Finset.card_image_of_injective (f := embedE) (edgeFin H).attach (fun a b h ↦ by
          rcases a with ⟨⟨e₁, h₁⟩, _⟩; rcases b with ⟨⟨e₂, h₂⟩, _⟩
          simp only [embedE, Subtype.mk.injEq] at h; simp only [h]),
        Finset.card_attach]
      rfl
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (edgeFin G))) (p := fun e : edgeFin G ↦ e.1 ∈ edgeFin H)
    have huniv_card : #(Finset.univ : Finset (edgeFin G)) = edgeCount G :=
      Finset.card_univ.trans (Fintype.card_coe (edgeFin G))
    rw [huniv_card, hcard_in] at htot
    dsimp only [rem]
    omega
  let eRem : rem ≃ Fin (edgeCount G - k) := Finset.equivFinOfCardEq hrem_card
  let eG : edgeFin G ≃ Fin (edgeCount G) := edgeFinEquiv G
  let splitIdx : Fin (edgeCount G) ≃ Fin k ⊕ Fin (edgeCount G - k) :=
    (finCongr (Nat.add_sub_of_le hk).symm).trans finSumFinEquiv.symm
  let toEdge : Fin k ⊕ Fin (edgeCount G - k) ≃ edgeFin G :=
    { toFun := Sum.elim
        (fun j ↦ ⟨(eH.symm j).1, edgeFin_mono hHG (eH.symm j).2⟩)
        (fun j ↦ (eRem.symm j).1)
      invFun := fun e ↦ if he : e.1 ∈ edgeFin H then
          Sum.inl (eH ⟨e.1, he⟩)
        else
          Sum.inr (eRem ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩)
      left_inv := fun x ↦ by
        cases x with
        | inl j =>
          have hj : (eH.symm j).1 ∈ edgeFin H := (eH.symm j).2; simp [hj]
        | inr j =>
          have hj : ((eRem.symm j).1 : edgeFin G).1 ∉ edgeFin H :=
            (Finset.mem_filter.mp (eRem.symm j).2).2
          simp [hj]
      right_inv := fun e ↦ by by_cases he : e.1 ∈ edgeFin H <;> simp [he] }
  let σ : Equiv.Perm (edgeFin G) := eG.trans (splitIdx.trans toEdge)
  refine ⟨σ, ?_⟩
  have hsub : edgeFin (processGraph G σ k) ⊆ edgeFin H := by
    intro e he
    rw [mem_edgeFin_iff] at he
    change e ∈ (SimpleGraph.fromEdgeSet _).edgeSet at he
    rw [edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq] at he
    obtain ⟨⟨i, hik, rfl⟩, _⟩ := he
    have hsp : splitIdx i = Sum.inl ⟨i.1, hik⟩ := by
      apply splitIdx.symm.injective; ext; simp [splitIdx]
    have hσ_eq : σ ((edgeFinEquiv G).symm i) = toEdge (Sum.inl ⟨i.1, hik⟩) := by
      dsimp only [σ]
      rw [Equiv.trans_apply]
      change toEdge (splitIdx (eG (eG.symm i))) = _
      rw [Equiv.apply_symm_apply, hsp]
    rw [hσ_eq]
    exact (eH.symm ⟨i.1, hik⟩).2
  have hcard_eq : #(edgeFin (processGraph G σ k)) = #(edgeFin H) := by
    change edgeCount (processGraph G σ k) = k
    exact edgeCount_processGraph G σ hk
  have hfin_eq : edgeFin (processGraph G σ k) = edgeFin H :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  ext u v
  have h1 : s(u, v) ∈ edgeFin (processGraph G σ k) ↔ s(u, v) ∈ edgeFin H := by rw [hfin_eq]
  simpa [mem_edgeFin_iff, mem_edgeSet] using h1

/-- Upper bound on `hittingTime G P σ` when `processGraph G σ t` satisfies `P`. -/
theorem hittingTime_le_of_exists {V : Type*} [Fintype V]
    {G : SimpleGraph V} {P : SimpleGraph V → Prop} {σ : Equiv.Perm (edgeFin G)}
    {t : ℕ} (ht : t ≤ edgeCount G) (hPt : P (processGraph G σ t)) :
    hittingTime G P σ ≤ t := by
  classical
  have hex : ∃ s ≤ edgeCount G, P (processGraph G σ s) := ⟨t, ht, hPt⟩
  change (if h : ∃ s ≤ edgeCount G, P (processGraph G σ s) then
    Nat.find h else edgeCount G) ≤ t
  rw [dite_eq_left hex]
  exact Nat.find_min' hex ⟨ht, hPt⟩

/-- Strict lower bound on `hittingTime G P σ` when an increasing property `P` fails at step `t`. -/
theorem lt_hittingTime_of_antitone_not {V : Type*} [Fintype V]
    {G : SimpleGraph V} {P : SimpleGraph V → Prop} (hP : ∀ {H₁ H₂}, H₁ ≤ H₂ → P H₁ → P H₂)
    {σ : Equiv.Perm (edgeFin G)} {t : ℕ} (ht_lt : t < edgeCount G)
    (hnotPt : ¬ P (processGraph G σ t)) :
    t < hittingTime G P σ := by
  classical
  change t < if h : ∃ s ≤ edgeCount G, P (processGraph G σ s) then
    Nat.find h else edgeCount G
  by_cases hex : ∃ s ≤ edgeCount G, P (processGraph G σ s)
  · rw [dite_eq_left hex]
    by_contra! hle
    exact hnotPt (hP (processGraph_mono G σ hle) (Nat.find_spec hex).2)
  · rw [dite_eq_right hex]
    exact ht_lt

/-- **Proposition 4.1 (`prop:counter-example`, fixed-`m` form)**: For every `m ≥ 3`, the balanced
bipartite graph `G = moonMoserCounterexampleGraph m` on `4 * m + 2` vertices satisfies
`ℙ(τ_2(G) < τ_ℋ(G)) > 0` under the uniform edge ordering `edgeOrderMeasure G`. -/
theorem tauTwo_lt_tauHam_moonMoserCounterexample (m : ℕ) (hm : 3 ≤ m) :
    0 < (edgeOrderMeasure (moonMoserCounterexampleGraph m)).real
      {σ : Equiv.Perm (edgeFin (moonMoserCounterexampleGraph m)) |
        tauTwo (moonMoserCounterexampleGraph m) σ < tauHam (moonMoserCounterexampleGraph m) σ} := by
  classical
  let G := moonMoserCounterexampleGraph m
  let H₀ := counterexampleWitnessSubgraph m
  have hH₀G : H₀ ≤ G := counterexampleWitnessSubgraph_le m
  have hH₀_minDeg : 2 ≤ minDeg H₀ := two_le_minDeg_counterexampleWitnessSubgraph hm
  have hH₀_notHam : ¬ H₀.IsHamiltonian := counterexampleWitnessSubgraph_not_isHamiltonian hm
  have hk_lt : edgeCount H₀ < edgeCount G := by
    let e₀ : Sym2 (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) :=
      s(Sum.inl ⟨0, by omega⟩, Sum.inr ⟨1, by omega⟩)
    have he₀G : e₀ ∈ edgeFin G := by
      rw [mem_edgeFin_iff, mem_edgeSet]
      simp [G, moonMoserCounterexampleGraph]
      omega
    have he₀H₀ : e₀ ∉ edgeFin H₀ := by
      rw [mem_edgeFin_iff, mem_edgeSet]
      simp [H₀, counterexampleWitnessSubgraph]
      omega
    exact Finset.card_lt_card ⟨edgeFin_mono hH₀G, fun hsub ↦ he₀H₀ (hsub he₀G)⟩
  obtain ⟨σ₀, hproc⟩ := exists_perm_processGraph_eq hH₀G
  have htau2 : tauTwo G σ₀ ≤ edgeCount H₀ :=
    hittingTime_le_of_exists hk_lt.le (by rw [hproc]; exact hH₀_minDeg)
  have htauHam : edgeCount H₀ < tauHam G σ₀ :=
    lt_hittingTime_of_antitone_not
      (fun hle hH ↦ hH.mono hle) hk_lt (by rw [hproc]; exact hH₀_notHam)
  let E : Set (Equiv.Perm (edgeFin G)) := {σ | tauTwo G σ < tauHam G σ}
  have hσ₀E : σ₀ ∈ E := lt_of_le_of_lt htau2 htauHam
  let _ : MeasurableSpace (Equiv.Perm (edgeFin G)) := ⊤
  have hE_fin : E.Finite := Set.toFinite E
  have hΩ_fin : (Set.univ : Set (Equiv.Perm (edgeFin G))).Finite := Set.toFinite _
  have hcard_inter : #(hΩ_fin.inter_of_left E).toFinset = #hE_fin.toFinset := by
    congr 1; ext σ; simp
  change 0 < (ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm (edgeFin G)))).real E
  rw [measureReal_def, ProbabilityTheory.uniformOn,
    ProbabilityTheory.cond_apply MeasurableSet.univ,
    Measure.count_apply_finite _ hΩ_fin,
    Measure.count_apply_finite _ (hΩ_fin.inter_of_left E),
    hcard_inter, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hE_pos : 0 < (#hE_fin.toFinset : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨σ₀, hE_fin.mem_toFinset.mpr hσ₀E⟩
  have hΩ_pos : 0 < (#hΩ_fin.toFinset : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨σ₀, hΩ_fin.mem_toFinset.mpr (Set.mem_univ σ₀)⟩
  exact mul_pos (inv_pos.mpr hΩ_pos) hE_pos

/-- **Proposition 4.1 (`prop:counter-example`)**: For every `m ≥ 3`, there exists a balanced
bipartite graph `G` on `2 * n` vertices (`n = 2 * m + 1`) with minimum degree `δ(G) ≥ (n + 1) / 2`
such that `ℙ(τ_2(G) < τ_ℋ(G)) > 0`. -/
theorem prop_counter_example :
    ∀ m ≥ 3, ∃ (n : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n)) (A B : Finset (Fin n ⊕ Fin n)),
      IsBalancedBipartite G A B n ∧
      n + 1 ≤ 2 * minDeg G ∧
      0 < (edgeOrderMeasure G).real {σ | tauTwo G σ < tauHam G σ} := by
  intro m hm
  refine ⟨2 * m + 1, moonMoserCounterexampleGraph m, leftPart, rightPart,
    moonMoserCounterexampleGraph_isBalancedBipartite m, ?_,
    tauTwo_lt_tauHam_moonMoserCounterexample m hm⟩
  rw [moonMoserCounterexampleGraph_minDeg m]
  omega

end PositiveProbability

end Papers.arxiv_2606_11992
