module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayanava Dasgupta, Naqueeb Ahmad Warsi,
   Premanshu Chatterjee, "Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum
   U-Statistics", arXiv:2609.08745, https://arxiv.org/abs/2609.08745. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ayanava Dasgupta, Naqueeb Ahmad Warsi, and
Premanshu Chatterjee, "Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum
U-Statistics", arXiv:2609.08745 (v1), https://arxiv.org/abs/2609.08745. Original paper copyright
(c) 2026 the author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_08745/README.md.
-/

public import PaperLib.Combinatorics.Graph.PruferCode
public import PaperLib.Probability.Combinatorics.RandomIntersectionGraph.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Spanning-Tree Leaf-Pruning and Auxiliary Penalty Bounds for Quantum U-Statistics

This module formalizes the combinatorial and analytical core of Section V of arXiv:2609.08745v1:
1. Order-embedding `$k$-subset` supports `supportFinset`, the equivalence
   `orderEmbeddingFinEquivPowersetCard` with `k`-element subsets of `Fin n`, exact vertex-incidence
   counts `card_orderEmbedding_mem_support`, and the tuple intersection graph `intersectionGraph`
   together with the concrete 5-subset witness from Figure 1.
2. The micro-view edge overlap bound `card_overlapping_orderEmbedding_le`, the macro-view
   spanning-tree leaf-pruning recursion `card_treeCompatibleTuples_le` (Algorithm 1, Figure 2),
   and the Cayley spanning-tree bounds `card_connectedIntersectionGraph_le` and
   `connectedIntersectionGraph_normalized_bound`.
3. The auxiliary penalty series `auxPenaltyPsi`, the Stirling-type
   factorial lower bound `div_exp_pow_lt_factorial`, the rational and cubic upper bounds of
   Lemma 11, and the closed-form Bernstein test-parameter rate lower
   bound.

## Main declarations

* `Papers.arxiv_2609_08745.supportFinset`,
  `Papers.arxiv_2609_08745.orderEmbeddingFinEquivPowersetCard`,
  `Papers.arxiv_2609_08745.card_orderEmbeddingFin`,
  `Papers.arxiv_2609_08745.card_orderEmbedding_mem_support`:
  `$k$-subset` support of an order embedding `Fin k ↪o Fin n` and its cardinality and vertex
  incidence formulas.
* `Papers.arxiv_2609_08745.intersectionGraph`,
  `Papers.arxiv_2609_08745.fig1IntersectionTuple`,
  `Papers.arxiv_2609_08745.connected_intersectionGraph_fig1IntersectionTuple`:
  intersection graph $G(\mathbf{\Lambda})$ of an $r$-tuple of $k$-subsets and the connected 5-tuple
  witness from Figure 1.
* `Papers.arxiv_2609_08745.card_overlapping_orderEmbedding_le`,
  `Papers.arxiv_2609_08745.treeCompatibleTuples`,
  `Papers.arxiv_2609_08745.card_treeCompatibleTuples_le`,
  `Papers.arxiv_2609_08745.exists_isTree_le_of_connected`,
  `Papers.arxiv_2609_08745.card_connectedIntersectionGraph_le`,
  `Papers.arxiv_2609_08745.connectedIntersectionGraph_normalized_bound`:
  micro-view edge overlap bound, macro-view tree leaf-pruning bound, and Cayley spanning-tree
  bound on connected $r$-tuples.
* `Papers.arxiv_2609_08745.auxPenaltyTerm`,
  `Papers.arxiv_2609_08745.auxPenaltyPsi`,
  `Papers.arxiv_2609_08745.div_exp_pow_lt_factorial`,
  `Papers.arxiv_2609_08745.pow_sub_two_div_factorial_lt`,
  `Papers.arxiv_2609_08745.summable_auxPenaltyTerm`,
  `Papers.arxiv_2609_08745.auxPenaltyPsi_lt_rational_bound`,
  `Papers.arxiv_2609_08745.auxPenaltyPsi_le_rational_bound`,
  `Papers.arxiv_2609_08745.auxPenaltyPsi_le_cubic_of_le`:
  auxiliary penalty function $\Psi(s)$ and its rational and cubic upper bounds (Lemma 11).
* `Papers.arxiv_2609_08745.bernsteinTestParam`,
  `Papers.arxiv_2609_08745.bernsteinTestParam_pos`,
  `Papers.arxiv_2609_08745.bernsteinTestParam_le_inv_two_mul`,
  `Papers.arxiv_2609_08745.bernsteinTestParam_rate_lower_bound`:
  closed-form Bernstein test-parameter domain and rate lower bound.

## Source correspondence

Source file: `main.tex` (arXiv:2609.08745v1, Section V):

* `\label{fig:intersection_graph_example}`: `intersectionGraph`, `fig1IntersectionTuple`,
  `connected_intersectionGraph_fig1IntersectionTuple`.
* `\label{lemma:spanning_tree_connected_moment}`, `\label{fig:spanning_tree_leaf_pruning}`:
  `card_overlapping_orderEmbedding_le`, `treeCompatibleTuples`, `card_treeCompatibleTuples_le`,
  `exists_isTree_le_of_connected`, `card_connectedIntersectionGraph_le`,
  `connectedIntersectionGraph_normalized_bound`.
* `\label{eq:Psi_definition}`, `\label{eq:psi_s_ub}`:
  `auxPenaltyTerm`, `auxPenaltyPsi`, `div_exp_pow_lt_factorial`, `pow_sub_two_div_factorial_lt`,
  `summable_auxPenaltyTerm`, `auxPenaltyPsi_lt_rational_bound`, `auxPenaltyPsi_le_rational_bound`,
  `auxPenaltyPsi_le_cubic_of_le`.
* `\label{cor:closed_form_conc}`, `\label{eq:raional_lb}`:
  `bernsteinTestParam`, `bernsteinTestParam_pos`, `bernsteinTestParam_le_inv_two_mul`,
  `bernsteinTestParam_rate_lower_bound`.

## Formalization Notes

* In Lemma 11, the stated strict inequality
  $\Psi(s) < \frac{A s^3}{1 - B s}$ requires $s > 0$ (and
  $\left\lVert O^{\text{sym}}_k \right\rVert_\infty > 0$, $k \ge 1$); at the left endpoint $s = 0$
  of the stated half-open interval
  $0 \le s < \frac{1}{2 e k^2 \left\lVert O^{\text{sym}}_k \right\rVert_\infty}$, both sides
  evaluate to $0$. We provide both the strict inequality `auxPenaltyPsi_lt_rational_bound` for
  $s > 0$ and the non-strict inequality `auxPenaltyPsi_le_rational_bound` for $s \ge 0$.
-/

public section

namespace Papers.arxiv_2609_08745

section OrderEmbeddingSupport

/-! ### Order-Embedding `$k$-Subset` Supports and Incidence Counts -/

/-- The `k`-element support finset in `Fin n` of an order embedding `e : Fin k ↪o Fin n`. -/
def supportFinset {k n : ℕ} (e : Fin k ↪o Fin n) : Finset (Fin n) :=
  Finset.univ.image e

/-- Definitional expansion of `supportFinset`. -/
theorem supportFinset_def {k n : ℕ} (e : Fin k ↪o Fin n) :
    supportFinset e = Finset.univ.image e := by
  rfl

@[grind =]
theorem mem_supportFinset {k n : ℕ} (e : Fin k ↪o Fin n) (v : Fin n) :
    v ∈ supportFinset e ↔ ∃ i : Fin k, e i = v := by
  simp [supportFinset]

@[simp, grind =]
theorem coe_supportFinset {k n : ℕ} (e : Fin k ↪o Fin n) :
    (supportFinset e : Set (Fin n)) = Set.range e := by
  ext v
  simp [supportFinset]

/-- The support finset of `e : Fin k ↪o Fin n` has cardinality `k`. -/
@[simp, grind =]
theorem card_supportFinset {k n : ℕ} (e : Fin k ↪o Fin n) :
    (supportFinset e).card = k := by
  rw [supportFinset, Finset.card_image_of_injective _ e.injective, Finset.card_fin]

@[simp, grind =]
theorem supportFinset_orderEmbOfFin {k n : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    supportFinset (s.orderEmbOfFin hs) = s := by
  apply Finset.coe_inj.mp
  rw [coe_supportFinset, Finset.range_orderEmbOfFin]

@[simp, grind =]
theorem orderEmbOfFin_supportFinset {k n : ℕ} (e : Fin k ↪o Fin n) :
    (supportFinset e).orderEmbOfFin (card_supportFinset e) = e := by
  apply DFunLike.coe_injective
  exact (Finset.orderEmbOfFin_unique (card_supportFinset e)
    (fun x : Fin k ↦ (mem_supportFinset e (e x)).mpr ⟨x, rfl⟩) e.strictMono).symm

/-- Two order embeddings `Fin k ↪o Fin n` with equal support finsets are equal. -/
theorem supportFinset_injective {k n : ℕ} :
    Function.Injective (supportFinset : (Fin k ↪o Fin n) → Finset (Fin n)) := by
  intro e₁ e₂ h
  have h₁ := orderEmbOfFin_supportFinset e₁
  have h₂ := orderEmbOfFin_supportFinset e₂
  grind

/-- Canonical equivalence between order embeddings `Fin k ↪o Fin n` and `k`-element subsets of
`Fin n`. -/
def orderEmbeddingFinEquivPowersetCard (k n : ℕ) :
    (Fin k ↪o Fin n) ≃
      {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard k} where
  toFun e :=
    ⟨supportFinset e, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_supportFinset e⟩⟩
  invFun s := s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2
  left_inv e := orderEmbOfFin_supportFinset e
  right_inv s := Subtype.ext (supportFinset_orderEmbOfFin s.1 (Finset.mem_powersetCard.mp s.2).2)

@[simp, grind =]
theorem orderEmbeddingFinEquivPowersetCard_apply_coe {k n : ℕ} (e : Fin k ↪o Fin n) :
    ((orderEmbeddingFinEquivPowersetCard k n e) : Finset (Fin n)) = supportFinset e := by
  rfl

@[simp, grind =]
theorem orderEmbeddingFinEquivPowersetCard_symm_apply {k n : ℕ}
    (s : {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard k}) :
    (orderEmbeddingFinEquivPowersetCard k n).symm s =
      s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2 := by
  rfl

/-- The number of order embeddings `Fin k ↪o Fin n` is `n.choose k`. -/
@[simp, grind =]
theorem card_orderEmbeddingFin (k n : ℕ) :
    Fintype.card (Fin k ↪o Fin n) = n.choose k := by
  rw [Fintype.card_congr (orderEmbeddingFinEquivPowersetCard k n), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ k` and a fixed element `v : Fin n`, the number of order embeddings
`e : Fin k ↪o Fin n` whose support contains `v` is `(n - 1).choose (k - 1)`. -/
theorem card_orderEmbedding_mem_support {k n : ℕ} (hk : 1 ≤ k) (v : Fin n) :
    (Finset.univ.filter fun e : Fin k ↪o Fin n ↦ v ∈ supportFinset e).card =
      (n - 1).choose (k - 1) := by
  have hbij :
      (Finset.univ.filter fun e : Fin k ↪o Fin n ↦ v ∈ supportFinset e).card =
        (((Finset.univ : Finset (Fin n)).erase v).powersetCard (k - 1)).card := by
    refine Finset.card_bij (fun e _ ↦ (supportFinset e).erase v) ?_ ?_ ?_
    · intro e he
      have hv : v ∈ supportFinset e := (Finset.mem_filter.mp he).2
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase v (Finset.subset_univ _), ?_⟩
      have hcard := Finset.card_erase_add_one hv
      have hsupp := card_supportFinset e
      omega
    · intro e₁ he₁ e₂ he₂ h
      have hv₁ : v ∈ supportFinset e₁ := (Finset.mem_filter.mp he₁).2
      have hv₂ : v ∈ supportFinset e₂ := (Finset.mem_filter.mp he₂).2
      apply supportFinset_injective
      rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, h]
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      have hvt : v ∉ t := fun hmem ↦ (Finset.notMem_erase v Finset.univ) (ht.1 hmem)
      have hcard : (insert v t).card = k := by
        rw [Finset.card_insert_of_notMem hvt, ht.2]
        omega
      refine ⟨(insert v t).orderEmbOfFin hcard, ?_, ?_⟩
      · rw [Finset.mem_filter, supportFinset_orderEmbOfFin]
        exact ⟨Finset.mem_univ _, Finset.mem_insert_self v t⟩
      · rw [supportFinset_orderEmbOfFin, Finset.erase_insert hvt]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin]

end OrderEmbeddingSupport

section IntersectionGraph

/-! ### Tuple Intersection Graph $G(\mathbf{\Lambda})$ and Figure 1 Witness -/

/-- The intersection graph $G(\mathbf{\Lambda})$ on `Fin r` associated with an $r$-tuple
`Λ : Fin r → (Fin k ↪o Fin n)` of $k$-subsets of `Fin n`, defined via the canonical
`SimpleGraph.intersectionGraph` of `(supportFinset (Λ i) : Set (Fin n))`. -/
def intersectionGraph {k n r : ℕ} (Λ : Fin r → (Fin k ↪o Fin n)) : SimpleGraph (Fin r) :=
  PaperLib.SimpleGraph.intersectionGraph fun i ↦ (supportFinset (Λ i) : Set (Fin n))

/-- Definitional expansion of `intersectionGraph`. -/
theorem intersectionGraph_def {k n r : ℕ} (Λ : Fin r → (Fin k ↪o Fin n)) :
    intersectionGraph Λ =
      PaperLib.SimpleGraph.intersectionGraph fun i ↦ (supportFinset (Λ i) : Set (Fin n)) := by
  rfl

@[simp, grind =]
theorem intersectionGraph_adj {k n r : ℕ} (Λ : Fin r → (Fin k ↪o Fin n)) (i j : Fin r) :
    (intersectionGraph Λ).Adj i j ↔
      i ≠ j ∧ ¬ Disjoint (supportFinset (Λ i)) (supportFinset (Λ j)) := by
  rw [intersectionGraph_def, PaperLib.SimpleGraph.intersectionGraph_def]
  dsimp only
  rw [← Finset.coe_inter, Finset.coe_nonempty, ← Finset.not_disjoint_iff_nonempty_inter]

theorem intersectionGraph_adj_iff_inter_nonempty {k n r : ℕ}
    (Λ : Fin r → (Fin k ↪o Fin n)) (i j : Fin r) :
    (intersectionGraph Λ).Adj i j ↔
      i ≠ j ∧ (supportFinset (Λ i) ∩ supportFinset (Λ j)).Nonempty := by
  rw [intersectionGraph_adj, Finset.not_disjoint_iff_nonempty_inter]

/-- Decidable adjacency instance for `intersectionGraph Λ`. -/
instance instDecidableRelIntersectionGraphAdj {k n r : ℕ} (Λ : Fin r → (Fin k ↪o Fin n)) :
    DecidableRel (intersectionGraph Λ).Adj :=
  fun i j ↦
    decidable_of_iff'
      (i ≠ j ∧ ¬ Disjoint (supportFinset (Λ i)) (supportFinset (Λ j)))
      (intersectionGraph_adj Λ i j)

/-- Concrete 5-subset family in `Fin 10` realizing Figure 1: four subsets forming the 4-cycle
`0 — 1 — 2 — 3 — 0` together with a fifth subset `4` overlapping exclusively with subset `1`. -/
def fig1Subset : Fin 5 → Finset (Fin 10)
  | 0 => {0, 1, 5}
  | 1 => {1, 2, 4}
  | 2 => {2, 3, 6}
  | 3 => {0, 3, 7}
  | 4 => {4, 8, 9}

@[simp, grind =]
theorem card_fig1Subset (i : Fin 5) : (fig1Subset i).card = 3 := by
  fin_cases i <;> decide

/-- Concrete 5-tuple of order embeddings `Fin 3 ↪o Fin 10` realizing Figure 1. -/
def fig1IntersectionTuple (i : Fin 5) : Fin 3 ↪o Fin 10 :=
  (fig1Subset i).orderEmbOfFin (card_fig1Subset i)

@[simp, grind =]
theorem supportFinset_fig1IntersectionTuple (i : Fin 5) :
    supportFinset (fig1IntersectionTuple i) = fig1Subset i :=
  supportFinset_orderEmbOfFin (fig1Subset i) (card_fig1Subset i)

/-- The Figure 1 witness tuple `fig1IntersectionTuple` has a connected intersection graph on
`Fin 5`, with cycle edges `(0,1), (1,2), (2,3), (3,0)` and pendant edge `(1,4)`. -/
theorem connected_intersectionGraph_fig1IntersectionTuple :
    (intersectionGraph fig1IntersectionTuple).Connected := by
  have hadj01 : (intersectionGraph fig1IntersectionTuple).Adj 0 1 := by
    simp [fig1Subset]
  have hadj12 : (intersectionGraph fig1IntersectionTuple).Adj 1 2 := by
    simp [fig1Subset]
  have hadj23 : (intersectionGraph fig1IntersectionTuple).Adj 2 3 := by
    simp [fig1Subset]
  have hadj14 : (intersectionGraph fig1IntersectionTuple).Adj 1 4 := by
    simp [fig1Subset]
  have hreach : ∀ v : Fin 5, (intersectionGraph fig1IntersectionTuple).Reachable 1 v := by
    intro v
    fin_cases v
    · exact hadj01.symm.reachable
    · exact SimpleGraph.Reachable.refl 1
    · exact hadj12.reachable
    · exact hadj12.reachable.trans hadj23.reachable
    · exact hadj14.reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

end IntersectionGraph

section TreePruning

/-! ### Micro-View Edge Overlap Bound and Macro-View Spanning-Tree Leaf-Pruning -/

/-- **Micro-view edge overlap bound** (Figure 2 Panel B, line 1579): for `1 ≤ k` and any fixed
parent order embedding `ep : Fin k ↪o Fin n`, at most `k * (n - 1).choose (k - 1)` order embeddings
`ei : Fin k ↪o Fin n` have support overlapping `supportFinset ep`. -/
theorem card_overlapping_orderEmbedding_le {k n : ℕ} (hk : 1 ≤ k) (ep : Fin k ↪o Fin n) :
    (Finset.univ.filter fun ei : Fin k ↪o Fin n ↦
      ¬ Disjoint (supportFinset ei) (supportFinset ep)).card ≤
      k * (n - 1).choose (k - 1) := by
  have hsub :
      (Finset.univ.filter fun ei : Fin k ↪o Fin n ↦
        ¬ Disjoint (supportFinset ei) (supportFinset ep)) ⊆
        (supportFinset ep).biUnion
          (fun v ↦ Finset.univ.filter fun ei : Fin k ↪o Fin n ↦ v ∈ supportFinset ei) := by
    intro ei hei
    rw [Finset.mem_filter] at hei
    rw [Finset.not_disjoint_iff] at hei
    obtain ⟨v, hvei, hvep⟩ := hei.2
    exact Finset.mem_biUnion.mpr ⟨v, hvep, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvei⟩⟩
  calc
    (Finset.univ.filter fun ei : Fin k ↪o Fin n ↦
        ¬ Disjoint (supportFinset ei) (supportFinset ep)).card
      ≤ ((supportFinset ep).biUnion
          (fun v ↦ Finset.univ.filter fun ei : Fin k ↪o Fin n ↦ v ∈ supportFinset ei)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ supportFinset ep,
          (Finset.univ.filter fun ei : Fin k ↪o Fin n ↦ v ∈ supportFinset ei).card :=
        Finset.card_biUnion_le
    _ = k * (n - 1).choose (k - 1) := by
        simp [card_orderEmbedding_mem_support hk]

/-- The finset of vertex-indexed tuples `Λ : V → (Fin k ↪o Fin n)` whose support subsets overlap
along every edge of `T : SimpleGraph V` (eq. (14)). -/
noncomputable def treeCompatibleTuples {V : Type*} [Fintype V] [DecidableEq V]
    (k n : ℕ) (T : SimpleGraph V) : Finset (V → (Fin k ↪o Fin n)) := by
  classical
  exact Finset.univ.filter fun Λ ↦
    ∀ u v : V, T.Adj u v → ¬ Disjoint (supportFinset (Λ u)) (supportFinset (Λ v))

/-- Definitional characterization of `treeCompatibleTuples`. -/
theorem treeCompatibleTuples_def {V : Type*} [Fintype V] [DecidableEq V]
    (k n : ℕ) (T : SimpleGraph V) [DecidableRel T.Adj] :
    treeCompatibleTuples k n T =
      Finset.univ.filter fun Λ ↦
        ∀ u v : V, T.Adj u v → ¬ Disjoint (supportFinset (Λ u)) (supportFinset (Λ v)) := by
  unfold treeCompatibleTuples
  congr 1

@[simp, grind =]
theorem mem_treeCompatibleTuples {V : Type*} [Fintype V] [DecidableEq V]
    {k n : ℕ} {T : SimpleGraph V} (Λ : V → (Fin k ↪o Fin n)) :
    Λ ∈ treeCompatibleTuples k n T ↔
      ∀ u v : V, T.Adj u v → ¬ Disjoint (supportFinset (Λ u)) (supportFinset (Λ v)) := by
  classical
  simp [treeCompatibleTuples]

private lemma card_treeCompatibleTuples_le_aux (m : ℕ) {k n : ℕ} (hk : 1 ≤ k) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V],
      Fintype.card V = m + 1 →
      ∀ {T : SimpleGraph V}, T.IsTree →
        (treeCompatibleTuples k n T).card ≤
          n.choose k * (k * (n - 1).choose (k - 1)) ^ m := by
  induction m with
  | zero =>
    intro V _ _ hcard T _
    calc
      (treeCompatibleTuples k n T).card
        ≤ (Finset.univ : Finset (V → (Fin k ↪o Fin n))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = n.choose k * (k * (n - 1).choose (k - 1)) ^ 0 := by
          rw [Finset.card_univ, Fintype.card_fun, card_orderEmbeddingFin, hcard, pow_one,
            pow_zero, mul_one]
  | succ m ih =>
    intro V _ _ hcard T hT
    classical
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨ℓ, _, _, hdeg, _⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨p, hℓp, _⟩ := (T.degree_eq_one_iff_existsUnique_adj (v := ℓ)).mp hdeg
    let V' := ({ℓ}ᶜ : Set V)
    let T' : SimpleGraph V' := T.induce ({ℓ}ᶜ : Set V)
    let p' : V' := ⟨p, hℓp.ne'⟩
    have hcardV' : Fintype.card V' = m + 1 := by
      change Fintype.card ({ℓ}ᶜ : Set V) = m + 1
      rw [Fintype.card_compl_set, Set.card_singleton, hcard]
      rfl
    have hT' : T'.IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce _⟩
    let S : Finset (Σ _ : V' → (Fin k ↪o Fin n), (Fin k ↪o Fin n)) :=
      (treeCompatibleTuples k n T').sigma fun Λ' ↦
        Finset.univ.filter fun ei : Fin k ↪o Fin n ↦
          ¬ Disjoint (supportFinset ei) (supportFinset (Λ' p'))
    let f : (V → (Fin k ↪o Fin n)) → (Σ _ : V' → (Fin k ↪o Fin n), (Fin k ↪o Fin n)) :=
      fun Λ ↦ ⟨fun u ↦ Λ u.1, Λ ℓ⟩
    have hf_maps : ∀ Λ ∈ treeCompatibleTuples k n T, f Λ ∈ S := by
      intro Λ hΛ
      rw [mem_treeCompatibleTuples] at hΛ
      rw [Finset.mem_sigma, mem_treeCompatibleTuples, Finset.mem_filter]
      exact ⟨fun u v huv ↦ hΛ u.1 v.1 huv, Finset.mem_univ _, hΛ ℓ p hℓp⟩
    have hf_inj : Set.InjOn f (treeCompatibleTuples k n T : Set (V → (Fin k ↪o Fin n))) := by
      intro Λ₁ _ Λ₂ _ hfeq
      have hfst : (fun u : V' ↦ Λ₁ u.1) = (fun u : V' ↦ Λ₂ u.1) := congrArg Sigma.fst hfeq
      have hsnd : Λ₁ ℓ = Λ₂ ℓ := congrArg Sigma.snd hfeq
      funext x
      by_cases hx : x = ℓ
      · exact hx ▸ hsnd
      · exact congrFun hfst ⟨x, hx⟩
    calc
      (treeCompatibleTuples k n T).card
        ≤ S.card := Finset.card_le_card_of_injOn f hf_maps hf_inj
      _ = ∑ Λ' ∈ treeCompatibleTuples k n T',
            (Finset.univ.filter fun ei : Fin k ↪o Fin n ↦
              ¬ Disjoint (supportFinset ei) (supportFinset (Λ' p'))).card :=
          Finset.card_sigma _ _
      _ ≤ ∑ _Λ' ∈ treeCompatibleTuples k n T', (k * (n - 1).choose (k - 1)) :=
          Finset.sum_le_sum fun Λ' _ ↦ card_overlapping_orderEmbedding_le hk (Λ' p')
      _ = (treeCompatibleTuples k n T').card * (k * (n - 1).choose (k - 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (n.choose k * (k * (n - 1).choose (k - 1)) ^ m) * (k * (n - 1).choose (k - 1)) :=
          Nat.mul_le_mul_right _ (ih hcardV' hT')
      _ = n.choose k * (k * (n - 1).choose (k - 1)) ^ (m + 1) := by
          rw [pow_succ, mul_assoc]

/-- **Macro-view spanning-tree leaf-pruning bound** (Algorithm 1, Figure 2 Panel A, line 1582):
for any tree `T` on a
nonempty finite vertex set `V` and `1 ≤ k`, the number of `T`-compatible subset tuples is at most
`n.choose k * (k * (n - 1).choose (k - 1)) ^ (Fintype.card V - 1)`. -/
theorem card_treeCompatibleTuples_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {k n : ℕ} (hk : 1 ≤ k) {T : SimpleGraph V} (hT : T.IsTree) :
    (treeCompatibleTuples k n T).card ≤
      n.choose k * (k * (n - 1).choose (k - 1)) ^ (Fintype.card V - 1) := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  exact card_treeCompatibleTuples_le_aux (Fintype.card V - 1) hk (Nat.sub_add_cancel hpos).symm hT

/-- Every connected graph `G : SimpleGraph V` contains a spanning tree `T` with `T.IsTree` and
`T ≤ G` (line 1536). -/
theorem exists_isTree_le_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    ∃ T : SimpleGraph V, T.IsTree ∧ T ≤ G := by
  obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
  exact ⟨T, hT, hle⟩

/-- **Cayley spanning-tree bound on connected $r$-tuples** (Lemma 9, lines 1538–1584): for `1 ≤
k` and `2 ≤ r`, the
number of $r$-tuples `Λ : Fin r → (Fin k ↪o Fin n)` whose intersection graph is connected is at
most `r ^ (r - 2) * n.choose k * (k * (n - 1).choose (k - 1)) ^ (r - 1)`. -/
theorem card_connectedIntersectionGraph_le {k n r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) :
    (Finset.univ.filter fun Λ : Fin r → (Fin k ↪o Fin n) ↦
      (intersectionGraph Λ).Connected).card ≤
      r ^ (r - 2) * n.choose k * (k * (n - 1).choose (k - 1)) ^ (r - 1) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, (Nat.sub_add_cancel hr).symm⟩
  let trees : Finset (SimpleGraph (Fin (m + 2))) :=
    Finset.univ.filter fun T : SimpleGraph (Fin (m + 2)) ↦ T.IsTree
  have hsub :
      (Finset.univ.filter fun Λ : Fin (m + 2) → (Fin k ↪o Fin n) ↦
        (intersectionGraph Λ).Connected) ⊆
        trees.biUnion (fun T ↦ treeCompatibleTuples k n T) := by
    intro Λ hΛ
    rw [Finset.mem_filter] at hΛ
    obtain ⟨T, hT, hle⟩ := exists_isTree_le_of_connected hΛ.2
    refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩, ?_⟩
    rw [mem_treeCompatibleTuples]
    exact fun u v huv ↦ ((intersectionGraph_adj Λ u v).mp (hle huv)).2
  have htrees_card : trees.card = (m + 2) ^ m := by
    rw [← Fintype.card_subtype]
    exact SimpleGraph.card_isTree_fin_add_two m
  calc
    (Finset.univ.filter fun Λ : Fin (m + 2) → (Fin k ↪o Fin n) ↦
        (intersectionGraph Λ).Connected).card
      ≤ (trees.biUnion (fun T ↦ treeCompatibleTuples k n T)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ T ∈ trees, (treeCompatibleTuples k n T).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ trees, (n.choose k * (k * (n - 1).choose (k - 1)) ^ ((m + 2) - 1)) := by
        refine Finset.sum_le_sum fun T hT ↦ ?_
        have hT_tree : T.IsTree := (Finset.mem_filter.mp hT).2
        simpa [Fintype.card_fin] using card_treeCompatibleTuples_le hk hT_tree
    _ = (m + 2) ^ ((m + 2) - 2) * n.choose k *
          (k * (n - 1).choose (k - 1)) ^ ((m + 2) - 1) := by
        rw [Finset.sum_const, smul_eq_mul, htrees_card, Nat.add_sub_cancel, mul_assoc]

private lemma mul_choose_sub_one_eq {k n : ℕ} (hk : 1 ≤ k) :
    (k * (n - 1).choose (k - 1)) * n = k ^ 2 * n.choose k := by
  rcases n with _ | n
  · rw [mul_zero, Nat.choose_eq_zero_of_lt hk, mul_zero]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    have hchoose := Nat.add_one_mul_choose_eq n k'
    calc
      ((k' + 1) * n.choose k') * (n + 1)
        = (k' + 1) * ((n + 1) * n.choose k') := by ring
      _ = (k' + 1) * ((n + 1).choose (k' + 1) * (k' + 1)) := by rw [hchoose]
      _ = (k' + 1) ^ 2 * (n + 1).choose (k' + 1) := by ring

private lemma choose_mul_pow_mul_pow_eq {k n r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    n.choose k * (k * (n - 1).choose (k - 1)) ^ (r - 1) * n ^ (r - 1) =
      k ^ (2 * r - 2) * (n.choose k) ^ r := by
  calc
    n.choose k * (k * (n - 1).choose (k - 1)) ^ (r - 1) * n ^ (r - 1)
      = n.choose k * ((k * (n - 1).choose (k - 1)) * n) ^ (r - 1) := by
        rw [mul_assoc, ← mul_pow]
    _ = n.choose k * (k ^ 2 * n.choose k) ^ (r - 1) := by
        rw [mul_choose_sub_one_eq hk]
    _ = (k ^ 2) ^ (r - 1) * (n.choose k * (n.choose k) ^ (r - 1)) := by
        rw [mul_pow]
        ring
    _ = k ^ (2 * r - 2) * (n.choose k) ^ r := by
        rw [← pow_mul, Nat.mul_sub_left_distrib, ← pow_succ', Nat.sub_add_cancel hr]

/-- **Normalized spanning-tree bound for connected $r$-tuples** (Lemma 9, lines 1532, 1541,
1584): for `1 ≤ k ≤ n`, `2 ≤ r`,
and `0 ≤ M`, multiplying the connected-$r$-tuple count by `(2 * M / n.choose k) ^ r` yields at
most `(2 ^ r * r ^ (r - 2) * k ^ (2 * r - 2) * M ^ r) / n ^ (r - 1)`. -/
theorem connectedIntersectionGraph_normalized_bound {k n r : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hr : 2 ≤ r) {M : ℝ} (hM : 0 ≤ M) :
    ((2 * M / (n.choose k : ℝ)) ^ r) *
      ((Finset.univ.filter fun Λ : Fin r → (Fin k ↪o Fin n) ↦
        (intersectionGraph Λ).Connected).card : ℝ) ≤
      (2 ^ r * (r : ℝ) ^ (r - 2) * (k : ℝ) ^ (2 * r - 2) * M ^ r) / (n : ℝ) ^ (r - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkn)
  have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hcard :
      ((Finset.univ.filter fun Λ : Fin r → (Fin k ↪o Fin n) ↦
        (intersectionGraph Λ).Connected).card : ℝ) ≤
        (r : ℝ) ^ (r - 2) *
          ((n.choose k * (k * (n - 1).choose (k - 1)) ^ (r - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by
      simpa [mul_assoc] using card_connectedIntersectionGraph_le (n := n) hk hr)
  have hid :
      ((n.choose k * (k * (n - 1).choose (k - 1)) ^ (r - 1) : ℕ) : ℝ) * (n : ℝ) ^ (r - 1) =
        (k : ℝ) ^ (2 * r - 2) * (n.choose k : ℝ) ^ r := by
    exact_mod_cast choose_mul_pow_mul_pow_eq (n := n) hk (by omega : 1 ≤ r)
  have hfac_nonneg : 0 ≤ (2 * M / (n.choose k : ℝ)) ^ r := by positivity
  calc
    ((2 * M / (n.choose k : ℝ)) ^ r) *
        ((Finset.univ.filter fun Λ : Fin r → (Fin k ↪o Fin n) ↦
          (intersectionGraph Λ).Connected).card : ℝ)
      ≤ ((2 * M / (n.choose k : ℝ)) ^ r) *
          ((r : ℝ) ^ (r - 2) *
            ((n.choose k * (k * (n - 1).choose (k - 1)) ^ (r - 1) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard hfac_nonneg
    _ = (2 ^ r * (r : ℝ) ^ (r - 2) * (k : ℝ) ^ (2 * r - 2) * M ^ r) / (n : ℝ) ^ (r - 1) := by
        have hn_ne : (n : ℝ) ^ (r - 1) ≠ 0 := pow_ne_zero _ hn_pos.ne'
        have hch_ne : (n.choose k : ℝ) ^ r ≠ 0 := pow_ne_zero _ hchoose_pos.ne'
        rw [div_pow, mul_pow, eq_div_iff hn_ne]
        calc
          (2 ^ r * M ^ r / (n.choose k : ℝ) ^ r) *
              ((r : ℝ) ^ (r - 2) *
                ((n.choose k * (k * (n - 1).choose (k - 1)) ^ (r - 1) : ℕ) : ℝ)) *
              (n : ℝ) ^ (r - 1)
            = (2 ^ r * M ^ r / (n.choose k : ℝ) ^ r) * (r : ℝ) ^ (r - 2) *
                (((n.choose k * (k * (n - 1).choose (k - 1)) ^ (r - 1) : ℕ) : ℝ) *
                  (n : ℝ) ^ (r - 1)) := by ring
          _ = (2 ^ r * M ^ r / (n.choose k : ℝ) ^ r) * (r : ℝ) ^ (r - 2) *
                ((k : ℝ) ^ (2 * r - 2) * (n.choose k : ℝ) ^ r) := by rw [hid]
          _ = 2 ^ r * (r : ℝ) ^ (r - 2) * (k : ℝ) ^ (2 * r - 2) * M ^ r := by
                field_simp [hch_ne]

end TreePruning

section AuxPenaltyPsi

/-! ### Auxiliary Penalty Function $\Psi(s)$, Lemma 11, and Bernstein Test-Parameter Bound -/

/-- The $m$-th term (corresponding to moment order $r = m + 3 \ge 3$) of the auxiliary penalty
series $\Psi(s)$ (`\label{eq:Psi_definition}`, line 1778). -/
noncomputable def auxPenaltyTerm (k : ℕ) (normO s : ℝ) (m : ℕ) : ℝ :=
  (s ^ (m + 3) * 2 ^ (m + 3) * ((m + 3 : ℕ) : ℝ) ^ (m + 1) *
    (k : ℝ) ^ (2 * m + 4) * normO ^ (m + 3)) / ((m + 3).factorial : ℝ)

/-- Definitional expansion of `auxPenaltyTerm`. -/
theorem auxPenaltyTerm_def (k : ℕ) (normO s : ℝ) (m : ℕ) :
    auxPenaltyTerm k normO s m =
      (s ^ (m + 3) * 2 ^ (m + 3) * ((m + 3 : ℕ) : ℝ) ^ (m + 1) *
        (k : ℝ) ^ (2 * m + 4) * normO ^ (m + 3)) / ((m + 3).factorial : ℝ) := by
  rfl

/-- The $n$-independent auxiliary penalty function
$\Psi(s) = \sum_{r=3}^\infty \frac{s^r 2^r r^{r-2} k^{2r-2} \|O^{\mathrm{sym}}_k\|_\infty^r}{r!}$
(`\label{eq:Psi_definition}`, line 1778), indexed via $r = m + 3$. -/
noncomputable def auxPenaltyPsi (k : ℕ) (normO s : ℝ) : ℝ :=
  ∑' m : ℕ, auxPenaltyTerm k normO s m

/-- Definitional expansion of `auxPenaltyPsi`. -/
theorem auxPenaltyPsi_def (k : ℕ) (normO s : ℝ) :
    auxPenaltyPsi k normO s = ∑' m : ℕ, auxPenaltyTerm k normO s m := by
  rfl

@[simp, grind =]
theorem auxPenaltyTerm_zero (k : ℕ) (normO : ℝ) (m : ℕ) :
    auxPenaltyTerm k normO 0 m = 0 := by
  simp [auxPenaltyTerm]

/-- At $s = 0$, the auxiliary penalty function evaluates to $\Psi(0) = 0$. -/
@[simp, grind =]
theorem auxPenaltyPsi_zero (k : ℕ) (normO : ℝ) :
    auxPenaltyPsi k normO 0 = 0 := by
  simp [auxPenaltyPsi]

theorem auxPenaltyTerm_nonneg {k : ℕ} {normO s : ℝ} (hO : 0 ≤ normO) (hs : 0 ≤ s) (m : ℕ) :
    0 ≤ auxPenaltyTerm k normO s m := by
  unfold auxPenaltyTerm
  positivity

/-- For non-negative kernel norm `0 ≤ normO` and scaling parameter `0 ≤ s`, the auxiliary penalty
function satisfies `0 ≤ auxPenaltyPsi k normO s`. -/
theorem auxPenaltyPsi_nonneg {k : ℕ} {normO s : ℝ} (hO : 0 ≤ normO) (hs : 0 ≤ s) :
    0 ≤ auxPenaltyPsi k normO s :=
  tsum_nonneg (auxPenaltyTerm_nonneg hO hs)

/-- **Stirling-type factorial lower bound** (line 1853): for every integer $r \ge 1$,
$(r / e)^r < r!$. -/
theorem div_exp_pow_lt_factorial {r : ℕ} (hr : 1 ≤ r) :
    ((r : ℝ) / Real.exp 1) ^ r < (r.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hexp_pos : (0 : ℝ) < Real.exp 1 ^ r := by positivity
  have hsub : ({0, r} : Finset ℕ) ⊆ Finset.range (r + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]
    omega
  have h0r : (0 : ℕ) ∉ ({r} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have hsum_pair :
      1 + (r : ℝ) ^ r / (r.factorial : ℝ) =
        ∑ i ∈ ({0, r} : Finset ℕ), (r : ℝ) ^ i / (i.factorial : ℝ) := by
    rw [Finset.sum_insert h0r, Finset.sum_singleton]
    simp
  have hle_range :
      ∑ i ∈ ({0, r} : Finset ℕ), (r : ℝ) ^ i / (i.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (r + 1), (r : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ by positivity
  have hle_exp :
      ∑ i ∈ Finset.range (r + 1), (r : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp 1 ^ r := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.sum_le_exp_of_nonneg (Nat.cast_nonneg r) (r + 1)
  have hlt : (r : ℝ) ^ r / (r.factorial : ℝ) < Real.exp 1 ^ r := by
    linarith
  rw [div_pow, div_lt_iff₀ hexp_pos]
  exact ((div_lt_iff₀ hfac_pos).mp hlt).trans_eq (mul_comm _ _)

/-- For every integer $r \ge 2$, $\frac{r^{r-2}}{r!} < \frac{e^r}{r^2}$ (line 1854). -/
theorem pow_sub_two_div_factorial_lt {r : ℕ} (hr : 2 ≤ r) :
    ((r : ℝ) ^ (r - 2)) / (r.factorial : ℝ) < Real.exp 1 ^ r / (r : ℝ) ^ 2 := by
  have hr1 : 1 ≤ r := by omega
  have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hexp_pos : (0 : ℝ) < Real.exp 1 ^ r := by positivity
  have hpow : (r : ℝ) ^ (r - 2) * (r : ℝ) ^ 2 = (r : ℝ) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  have hstirling := div_exp_pow_lt_factorial hr1
  rw [div_pow, div_lt_iff₀ hexp_pos] at hstirling
  rw [div_lt_div_iff₀ hfac_pos hr2_pos, hpow]
  linarith

private lemma pow_add_one_div_factorial_add_three_lt (m : ℕ) :
    (((m + 3 : ℕ) : ℝ) ^ (m + 1)) / ((m + 3).factorial : ℝ) < Real.exp 1 ^ (m + 3) := by
  have hstep := pow_sub_two_div_factorial_lt (r := m + 3) (by omega)
  have hsub : (m + 3) - 2 = m + 1 := by omega
  rw [hsub] at hstep
  have hm3 : (1 : ℝ) < ((m + 3 : ℕ) : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + 3)
    nlinarith
  have hexp_pos : (0 : ℝ) < Real.exp 1 ^ (m + 3) := by positivity
  have hdiv : Real.exp 1 ^ (m + 3) / ((m + 3 : ℕ) : ℝ) ^ 2 < Real.exp 1 ^ (m + 3) :=
    div_lt_self hexp_pos hm3
  exact hstep.trans hdiv

private lemma geom_term_eq (k : ℕ) (normO s : ℝ) (m : ℕ) :
    Real.exp 1 ^ (m + 3) *
        (s ^ (m + 3) * 2 ^ (m + 3) * (k : ℝ) ^ (2 * m + 4) * normO ^ (m + 3)) =
      (8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3 * s ^ 3) *
        (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s) ^ m := by
  have hkpow : (k : ℝ) ^ (2 * m + 4) = ((k : ℝ) ^ 2) ^ m * (k : ℝ) ^ 4 := by
    rw [← pow_mul, ← pow_add]
  rw [hkpow]
  simp only [pow_add, mul_pow]
  ring

private lemma auxPenaltyTerm_le_geometric {k : ℕ} {normO s : ℝ}
    (hO : 0 ≤ normO) (hs : 0 ≤ s) (m : ℕ) :
    auxPenaltyTerm k normO s m ≤
      (8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3 * s ^ 3) *
        (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s) ^ m := by
  have hweight := (pow_add_one_div_factorial_add_three_lt m).le
  have hfac_nonneg :
      0 ≤ s ^ (m + 3) * 2 ^ (m + 3) * (k : ℝ) ^ (2 * m + 4) * normO ^ (m + 3) := by
    positivity
  have hrew :
      auxPenaltyTerm k normO s m =
        ((((m + 3 : ℕ) : ℝ) ^ (m + 1)) / ((m + 3).factorial : ℝ)) *
          (s ^ (m + 3) * 2 ^ (m + 3) * (k : ℝ) ^ (2 * m + 4) * normO ^ (m + 3)) := by
    unfold auxPenaltyTerm
    ring
  rw [hrew, ← geom_term_eq]
  exact mul_le_mul_of_nonneg_right hweight hfac_nonneg

private lemma auxPenaltyTerm_lt_geometric {k : ℕ} {normO s : ℝ}
    (hk : 1 ≤ k) (hO : 0 < normO) (hs : 0 < s) (m : ℕ) :
    auxPenaltyTerm k normO s m <
      (8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3 * s ^ 3) *
        (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s) ^ m := by
  have hweight := pow_add_one_div_factorial_add_three_lt m
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac_pos :
      0 < s ^ (m + 3) * 2 ^ (m + 3) * (k : ℝ) ^ (2 * m + 4) * normO ^ (m + 3) := by
    positivity
  have hrew :
      auxPenaltyTerm k normO s m =
        ((((m + 3 : ℕ) : ℝ) ^ (m + 1)) / ((m + 3).factorial : ℝ)) *
          (s ^ (m + 3) * 2 ^ (m + 3) * (k : ℝ) ^ (2 * m + 4) * normO ^ (m + 3)) := by
    unfold auxPenaltyTerm
    ring
  rw [hrew, ← geom_term_eq]
  exact mul_lt_mul_of_pos_right hweight hfac_pos

/-- Within the radius of convergence $|s| \cdot (2 e k^2 \|O^{\mathrm{sym}}_k\|_\infty) < 1$
(with `0 ≤ normO`), the auxiliary penalty series `auxPenaltyTerm k normO s` is summable. -/
theorem summable_auxPenaltyTerm {k : ℕ} {normO s : ℝ}
    (hO : 0 ≤ normO) (hrad : |s| * (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO) < 1) :
    Summable (auxPenaltyTerm k normO s) := by
  have hr_nonneg : 0 ≤ 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * |s| := by positivity
  have hr_lt : 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * |s| < 1 := by linarith
  have hgeom :
      Summable (fun m : ℕ ↦
        (8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3 * |s| ^ 3) *
          (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * |s|) ^ m) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left _
  refine Summable.of_norm_bounded hgeom fun m ↦ ?_
  have hnorm : ‖auxPenaltyTerm k normO s m‖ = auxPenaltyTerm k normO |s| m := by
    unfold auxPenaltyTerm
    have h1 : 0 ≤ (2 : ℝ) ^ (m + 3) := by positivity
    have h2 : 0 ≤ ((m + 3 : ℕ) : ℝ) ^ (m + 1) := by positivity
    have h3 : 0 ≤ (k : ℝ) ^ (2 * m + 4) := by positivity
    have h4 : 0 ≤ normO ^ (m + 3) := by positivity
    have h5 : 0 ≤ ((m + 3).factorial : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3, abs_of_nonneg h4, abs_of_nonneg h5]
  rw [hnorm]
  exact auxPenaltyTerm_le_geometric hO (abs_nonneg s) m

private lemma tsum_geometric_majorant {k : ℕ} {normO s : ℝ}
    (hO : 0 ≤ normO) (hs : 0 ≤ s) (hrad : 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s < 1) :
    (∑' m : ℕ,
      (8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3 * s ^ 3) *
        (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s) ^ m) =
      (8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3 * s ^ 3) /
        (1 - 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s) := by
  have hr_nonneg : 0 ≤ 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s := by positivity
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hrad, div_eq_mul_inv]

/-- **Lemma 11** (`\label{lem:comb_pen_bound}`, strict form for $s > 0$, lines 1839–1871): for
$1 \le k$, $0 < \mathrm{normO}$, $0 < s$, and $2 e k^2 \mathrm{normO} s < 1$,
$$\Psi(s) < \frac{8 e^3 k^4 \mathrm{normO}^3 s^3}{1 - 2 e k^2 \mathrm{normO} s}.$$ -/
theorem auxPenaltyPsi_lt_rational_bound {k : ℕ} {normO s : ℝ}
    (hk : 1 ≤ k) (hO : 0 < normO) (hs : 0 < s)
    (hrad : 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s < 1) :
    auxPenaltyPsi k normO s <
      (8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3 * s ^ 3) /
        (1 - 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s) := by
  have hr_nonneg : 0 ≤ 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s := by positivity
  have hsum_lhs : Summable (auxPenaltyTerm k normO s) := by
    refine summable_auxPenaltyTerm hO.le ?_
    rw [abs_of_pos hs]
    linarith
  have hsum_rhs :
      Summable (fun m : ℕ ↦
        (8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3 * s ^ 3) *
          (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s) ^ m) :=
    (summable_geometric_of_lt_one hr_nonneg hrad).mul_left _
  rw [auxPenaltyPsi, ← tsum_geometric_majorant hO.le hs.le hrad]
  exact hsum_lhs.tsum_lt_tsum (i := 0) (auxPenaltyTerm_le_geometric hO.le hs.le)
    (auxPenaltyTerm_lt_geometric hk hO hs 0) hsum_rhs

/-- **Lemma 11** (`\label{lem:comb_pen_bound}`, non-strict form on the full half-open domain
$0 \le s < \frac{1}{2 e k^2 \mathrm{normO}}$, lines 1839–1871): for $0 \le \mathrm{normO}$,
$0 \le s$, and $2 e k^2 \mathrm{normO} s < 1$,
$$\Psi(s) \le \frac{8 e^3 k^4 \mathrm{normO}^3 s^3}{1 - 2 e k^2 \mathrm{normO} s}.$$ -/
theorem auxPenaltyPsi_le_rational_bound {k : ℕ} {normO s : ℝ}
    (hO : 0 ≤ normO) (hs : 0 ≤ s)
    (hrad : 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s < 1) :
    auxPenaltyPsi k normO s ≤
      (8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3 * s ^ 3) /
        (1 - 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s) := by
  have hr_nonneg : 0 ≤ 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s := by positivity
  have hsum_lhs : Summable (auxPenaltyTerm k normO s) := by
    refine summable_auxPenaltyTerm hO ?_
    rw [abs_of_nonneg hs]
    linarith
  have hsum_rhs :
      Summable (fun m : ℕ ↦
        (8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3 * s ^ 3) *
          (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s) ^ m) :=
    (summable_geometric_of_lt_one hr_nonneg hrad).mul_left _
  rw [auxPenaltyPsi, ← tsum_geometric_majorant hO hs hrad]
  exact hsum_lhs.tsum_le_tsum (auxPenaltyTerm_le_geometric hO hs) hsum_rhs

/-- **Cubic upper bound on the restricted domain** $2 e k^2 \mathrm{normO} s \le 1 / 2$ (line 1884):
for $0 \le \mathrm{normO}$, $0 \le s$, and $2 e k^2 \mathrm{normO} s \le 1 / 2$,
$$\Psi(s) \le 16 e^3 k^4 \mathrm{normO}^3 s^3.$$ -/
theorem auxPenaltyPsi_le_cubic_of_le {k : ℕ} {normO s : ℝ}
    (hO : 0 ≤ normO) (hs : 0 ≤ s)
    (hrad : 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s ≤ 1 / 2) :
    auxPenaltyPsi k normO s ≤
      16 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3 * s ^ 3 := by
  have hlt1 : 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s < 1 := by linarith
  have hrat := auxPenaltyPsi_le_rational_bound hO hs hlt1
  have hdenom : 1 / 2 ≤ 1 - 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s := by linarith
  have hdenom_pos : 0 < 1 - 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s := by linarith
  have hnum_nonneg : 0 ≤ 8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3 * s ^ 3 := by positivity
  have hdiv :
      (8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3 * s ^ 3) /
          (1 - 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * s) ≤
        16 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3 * s ^ 3 := by
    rw [div_le_iff₀ hdenom_pos]
    nlinarith
  exact hrat.trans hdiv

/-- The closed-form Bernstein test parameter
$s^* = \frac{\varepsilon}{n V_n + 2 \sqrt{A \varepsilon} + 2 B \varepsilon}$
(`\label{cor:closed_form_conc}`, line 1906). -/
noncomputable def bernsteinTestParam (n : ℕ) (Vn A B ε : ℝ) : ℝ :=
  ε / ((n : ℝ) * Vn + 2 * Real.sqrt (A * ε) + 2 * B * ε)

/-- Definitional expansion of `bernsteinTestParam`. -/
theorem bernsteinTestParam_def (n : ℕ) (Vn A B ε : ℝ) :
    bernsteinTestParam n Vn A B ε =
      ε / ((n : ℝ) * Vn + 2 * Real.sqrt (A * ε) + 2 * B * ε) := by
  rfl

/-- For `0 ≤ Vn`, `0 < B`, and `0 < ε`, the test parameter `bernsteinTestParam n Vn A B ε`
is strictly positive. -/
theorem bernsteinTestParam_pos {n : ℕ} {Vn A B ε : ℝ}
    (hVn : 0 ≤ Vn) (hB : 0 < B) (hε : 0 < ε) :
    0 < bernsteinTestParam n Vn A B ε := by
  unfold bernsteinTestParam
  have h1 : 0 ≤ (n : ℝ) * Vn := by positivity
  have h2 : 0 ≤ 2 * Real.sqrt (A * ε) := by positivity
  have h3 : 0 < 2 * B * ε := by positivity
  exact div_pos hε (by linarith)

/-- For `0 ≤ Vn`, `0 < B`, and `0 < ε`, the test parameter satisfies the domain bound
$s^* \le \frac{1}{2 B}$ (line 1908). -/
theorem bernsteinTestParam_le_inv_two_mul {n : ℕ} {Vn A B ε : ℝ}
    (hVn : 0 ≤ Vn) (hB : 0 < B) (hε : 0 < ε) :
    bernsteinTestParam n Vn A B ε ≤ 1 / (2 * B) := by
  unfold bernsteinTestParam
  have h1 : 0 ≤ (n : ℝ) * Vn := by positivity
  have h2 : 0 ≤ 2 * Real.sqrt (A * ε) := by positivity
  have h3 : 0 < 2 * B * ε := by positivity
  have hdenom_pos : 0 < (n : ℝ) * Vn + 2 * Real.sqrt (A * ε) + 2 * B * ε := by linarith
  have h2B_pos : 0 < 2 * B := by positivity
  rw [div_le_div_iff₀ hdenom_pos h2B_pos]
  nlinarith

/-- **Closed-form Bernstein rate lower bound** (Corollary 9,
lines 1906–1925): for $1 \le k$, $0 < \mathrm{normO}$, $0 \le V_n$, and $0 < \varepsilon$, with
$A = 8 e^3 k^4 \mathrm{normO}^3$ and $B = 2 e k^2 \mathrm{normO}$, the test parameter
$s^* = \mathrm{bernsteinTestParam}\,n\,V_n\,A\,B\,\varepsilon$ satisfies
$$s^* \varepsilon - \frac{n V_n}{2} (s^*)^2 - \Psi(s^*) \ge
  \frac{\varepsilon^2}{2 n V_n + 4 \sqrt{A \varepsilon} + 4 B \varepsilon}.$$ -/
theorem bernsteinTestParam_rate_lower_bound {n k : ℕ} {Vn normO ε : ℝ}
    (hk : 1 ≤ k) (hO : 0 < normO) (hVn : 0 ≤ Vn) (hε : 0 < ε) :
    let A := 8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3
    let B := 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO
    let sStar := bernsteinTestParam n Vn A B ε
    ε ^ 2 / (2 * (n : ℝ) * Vn + 4 * Real.sqrt (A * ε) + 4 * B * ε) ≤
      sStar * ε - ((n : ℝ) * Vn / 2) * sStar ^ 2 - auxPenaltyPsi k normO sStar := by
  intro A B sStar
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hs_pos : 0 < sStar := bernsteinTestParam_pos hVn hB_pos hε
  have hs_le : sStar ≤ 1 / (2 * B) := bernsteinTestParam_le_inv_two_mul hVn hB_pos hε
  have hBs_le : B * sStar ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hs_le hB_pos.le
    have hB_ne : B ≠ 0 := hB_pos.ne'
    calc
      B * sStar ≤ B * (1 / (2 * B)) := this
      _ = 1 / 2 := by field_simp [hB_ne]
  have hpsi_le : auxPenaltyPsi k normO sStar ≤ 2 * A * sStar ^ 3 := by
    have hcub := auxPenaltyPsi_le_cubic_of_le (k := k) hO.le hs_pos.le (by
      change B * sStar ≤ 1 / 2 at hBs_le
      dsimp [B] at hBs_le
      linarith)
    dsimp [A]
    linarith
  let D := (n : ℝ) * Vn + 2 * Real.sqrt (A * ε) + 2 * B * ε
  have h1 : 0 ≤ (n : ℝ) * Vn := by positivity
  have hsqrt_pos : 0 < Real.sqrt (A * ε) := Real.sqrt_pos.mpr (by positivity)
  have h3 : 0 < 2 * B * ε := by positivity
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hsD : sStar * D = ε := by
    change (ε / D) * D = ε
    exact div_mul_cancel₀ ε hD_pos.ne'
  have h2As_le : 2 * A * sStar ≤ Real.sqrt (A * ε) := by
    have hsq : Real.sqrt (A * ε) * Real.sqrt (A * ε) = A * ε :=
      Real.mul_self_sqrt (by positivity)
    have hD_ge : 2 * Real.sqrt (A * ε) ≤ D := by dsimp [D]; linarith
    have hmul : 2 * A * sStar * D = 2 * A * ε := by
      calc
        2 * A * sStar * D = 2 * A * (sStar * D) := by ring
        _ = 2 * A * ε := by rw [hsD]
    have hle : 2 * A * sStar * (2 * Real.sqrt (A * ε)) ≤ 2 * A * ε := by
      calc
        2 * A * sStar * (2 * Real.sqrt (A * ε))
          ≤ 2 * A * sStar * D := mul_le_mul_of_nonneg_left hD_ge (by positivity)
        _ = 2 * A * ε := hmul
    nlinarith
  have h2D_eq : 2 * (n : ℝ) * Vn + 4 * Real.sqrt (A * ε) + 4 * B * ε = 2 * D := by
    dsimp [D]
    ring
  have hlhs_eq : ε ^ 2 / (2 * D) = sStar ^ 2 * (D / 2) := by
    rw [div_eq_iff (by positivity : (2 * D) ≠ 0)]
    calc
      ε ^ 2 = (sStar * D) ^ 2 := by rw [hsD]
      _ = sStar ^ 2 * (D / 2) * (2 * D) := by ring
  rw [h2D_eq, hlhs_eq]
  have hrhs_ge :
      sStar ^ 2 * (D / 2) ≤ sStar * ε - ((n : ℝ) * Vn / 2) * sStar ^ 2 - 2 * A * sStar ^ 3 := by
    have hs_eps : sStar * ε = sStar ^ 2 * D := by
      calc
        sStar * ε = sStar * (sStar * D) := by rw [hsD]
        _ = sStar ^ 2 * D := by ring
    rw [hs_eps]
    have hbracket : D / 2 ≤ D - (n : ℝ) * Vn / 2 - 2 * A * sStar := by
      dsimp [D]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbracket (sq_nonneg sStar)
    linarith
  linarith

end AuxPenaltyPsi

end arxiv_2609_08745

end Papers
