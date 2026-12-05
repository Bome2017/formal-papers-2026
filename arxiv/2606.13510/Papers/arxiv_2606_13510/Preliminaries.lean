module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Hong-Jun Ge, "Wang-Qiu-Hu
   switching and isomorphism", arXiv:2606.13510, https://arxiv.org/abs/2606.13510. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Defs
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral

/-!
# Preliminaries and Wang-Qiu-Hu Switching

Foundational definitions, matrix identities, cospectrality, and external common-neighbour
non-isomorphism criteria for Wang-Qiu-Hu (WQH) switching under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_13510.setDegree`, `Papers.arxiv_2606_13510.commonNeighborsCount`,
  `Papers.arxiv_2606_13510.commonNeighborMultiset`,
  `Papers.arxiv_2606_13510.degCommonNeighborMultiset`,
  `Papers.arxiv_2606_13510.extCommonNeighborMultiset`, `Papers.arxiv_2606_13510.cliqueExt`.
* `Papers.arxiv_2606_13510.isEmpty_iso_of_degCommonNeighborMultiset_ext_ne`,
  `Papers.arxiv_2606_13510.isEmpty_iso_of_degCommonNeighborMultiset_partition_ne`.
* `Papers.arxiv_2606_13510.WQHPartition`, `Papers.arxiv_2606_13510.IsWQHType`,
  `Papers.arxiv_2606_13510.wqhSwitch`, `Papers.arxiv_2606_13510.wqhMatrix`,
  `Papers.arxiv_2606_13510.IsWQHType.adjMatrix_wqhSwitch`,
  `Papers.arxiv_2606_13510.IsWQHType.areCospectral_wqhSwitch`.
* `Papers.arxiv_2606_13510.IsWQHType.degCommonNeighborMultiset_internal_eq`,
  `Papers.arxiv_2606_13510.IsWQHType.isEmpty_iso_wqhSwitch_of_degCommonNeighborMultiset_ne`,
  `Papers.arxiv_2606_13510.IsWQHType.isEmpty_iso_wqhSwitch_of_extCommonNeighborMultiset_ne`.

## Source correspondence

Section 2 of `arXiv:2606.13510`:
* Common-neighbour notation and $t$-clique extension (lines 179–211); Remark 2 (lines 370–394).
* `\label{def:wqh-type}`, and
  `\label{lem:external-test}`.

## Formalization Notes

None.
-/

public section
open scoped Matrix

namespace Papers.arxiv_2606_13510

/-! ### 1. Subset Degrees and Common-Neighbour Counts -/

section SubsetDegreesAndCommonNeighbors
variable {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

/-- The number of neighbours $d_U(x) = |N_X(x) \cap U|$ of vertex `x` inside subset `U`. -/
def setDegree (X : SimpleGraph V) [DecidableRel X.Adj] (U : Finset V) (x : V) : ℕ :=
  (X.neighborFinset x ∩ U).card
lemma setDegree_def (X : SimpleGraph V) [DecidableRel X.Adj] (U : Finset V) (x : V) :
    setDegree X U x = (X.neighborFinset x ∩ U).card := by rfl
@[simp, grind =] lemma setDegree_univ (X : SimpleGraph V) [DecidableRel X.Adj] (x : V) :
    setDegree X Finset.univ x = X.degree x := by
  simp [setDegree, SimpleGraph.card_neighborFinset_eq_degree]
@[simp, grind =] lemma setDegree_empty (X : SimpleGraph V) [DecidableRel X.Adj] (x : V) :
    setDegree X ∅ x = 0 := by simp [setDegree]

/-- `setDegree X U x` equals the number of vertices `u ∈ U` adjacent to `x`. -/
lemma setDegree_eq_card_filter (X : SimpleGraph V) [DecidableRel X.Adj] (U : Finset V) (x : V) :
    setDegree X U x = (U.filter (X.Adj x)).card := by
  rw [setDegree]; congr 1; ext u; simp [and_comm]

/-- Additivity of `setDegree` across disjoint vertex subsets. -/
lemma setDegree_union_of_disjoint {X : SimpleGraph V} [DecidableRel X.Adj] {U W : Finset V}
    (h : Disjoint U W) (x : V) :
    setDegree X (U ∪ W) x = setDegree X U x + setDegree X W x := by
  rw [setDegree, Finset.inter_union_distrib_left,
    Finset.card_union_of_disjoint (h.mono inf_le_right inf_le_right)]; rfl

/-- Monotonicity of `setDegree` in the target vertex subset. -/
lemma setDegree_mono {X : SimpleGraph V} [DecidableRel X.Adj] {U W : Finset V} (h : U ⊆ W)
    (x : V) : setDegree X U x ≤ setDegree X W x :=
  Finset.card_le_card (Finset.inter_subset_inter_left h)
/-- `setDegree X U x` is at most `U.card`. -/
lemma setDegree_le_card (X : SimpleGraph V) [DecidableRel X.Adj] (U : Finset V) (x : V) :
    setDegree X U x ≤ U.card := Finset.card_le_card Finset.inter_subset_right
/-- `setDegree X U x` is at most the full degree `X.degree x`. -/
lemma setDegree_le_degree (X : SimpleGraph V) [DecidableRel X.Adj] (U : Finset V) (x : V) :
    setDegree X U x ≤ X.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card Finset.inter_subset_left

/-- Congruence of `setDegree` when adjacencies from `x` into `U` agree. -/
lemma setDegree_congr {X Y : SimpleGraph V} [DecidableRel X.Adj] [DecidableRel Y.Adj]
    {U : Finset V} {x : V} (h : ∀ u ∈ U, X.Adj x u ↔ Y.Adj x u) :
    setDegree X U x = setDegree Y U x := by
  rw [setDegree_eq_card_filter, setDegree_eq_card_filter]
  exact congrArg Finset.card (Finset.filter_congr h)
@[simp] lemma setDegree_eq_zero_iff (X : SimpleGraph V) [DecidableRel X.Adj] (U : Finset V)
    (x : V) : setDegree X U x = 0 ↔ ∀ u ∈ U, ¬ X.Adj x u := by
  rw [setDegree_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
lemma setDegree_eq_card_iff (X : SimpleGraph V) [DecidableRel X.Adj] (U : Finset V) (x : V) :
    setDegree X U x = U.card ↔ ∀ u ∈ U, X.Adj x u := by
  rw [setDegree_eq_card_filter, Finset.card_filter_eq_iff]

/-- The common-neighbour count $\lambda_X(u, v) = |N_X(u) \cap N_X(v)|$ of vertices `u` and `v`. -/
def commonNeighborsCount (X : SimpleGraph V) [DecidableRel X.Adj] (u v : V) : ℕ :=
  (X.neighborFinset u ∩ X.neighborFinset v).card
lemma commonNeighborsCount_def (X : SimpleGraph V) [DecidableRel X.Adj] (u v : V) :
    commonNeighborsCount X u v = (X.neighborFinset u ∩ X.neighborFinset v).card := by rfl
@[simp, grind =] lemma commonNeighborsCount_self (X : SimpleGraph V) [DecidableRel X.Adj] (u : V) :
    commonNeighborsCount X u u = X.degree u := by
  simp [commonNeighborsCount, SimpleGraph.card_neighborFinset_eq_degree]
/-- Symmetry of `commonNeighborsCount`: $\lambda_X(u, v) = \lambda_X(v, u)$. -/
lemma commonNeighborsCount_comm (X : SimpleGraph V) [DecidableRel X.Adj] (u v : V) :
    commonNeighborsCount X u v = commonNeighborsCount X v u := by
  rw [commonNeighborsCount, commonNeighborsCount, Finset.inter_comm]
lemma commonNeighborsCount_eq_card_filter (X : SimpleGraph V) [DecidableRel X.Adj] (u v : V) :
    commonNeighborsCount X u v = (Finset.univ.filter fun w ↦ X.Adj u w ∧ X.Adj v w).card := by
  rw [commonNeighborsCount]; congr 1; ext w; simp
lemma commonNeighborsCount_le_degree_left (X : SimpleGraph V) [DecidableRel X.Adj] (u v : V) :
    commonNeighborsCount X u v ≤ X.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card Finset.inter_subset_left
lemma commonNeighborsCount_le_degree_right (X : SimpleGraph V) [DecidableRel X.Adj] (u v : V) :
    commonNeighborsCount X u v ≤ X.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card Finset.inter_subset_right

/-- The $(u, v)$-entry of the squared adjacency matrix over any semiring `R` equals the cast of
`commonNeighborsCount X u v`. -/
lemma commonNeighborsCount_eq_adjMatrix_sq_apply {R : Type*} [Semiring R] (X : SimpleGraph V)
    [DecidableRel X.Adj] (u v : V) :
    (X.adjMatrix R ^ 2) u v = (commonNeighborsCount X u v : R) := by
  rw [sq, Matrix.mul_apply, commonNeighborsCount_eq_card_filter]
  have hterm : ∀ w : V, X.adjMatrix R u w * X.adjMatrix R w v =
      if X.Adj u w ∧ X.Adj v w then 1 else 0 := fun w ↦ by
    simp only [SimpleGraph.adjMatrix_apply, X.adj_comm w v]
    by_cases hu : X.Adj u w <;> by_cases hv : X.Adj v w <;> simp [hu, hv]
  simp_rw [hterm]; simp

/-- Graph isomorphisms preserve `commonNeighborsCount`. -/
lemma commonNeighborsCount_of_iso {X : SimpleGraph V} {X' : SimpleGraph V'} [DecidableRel X.Adj]
    [DecidableRel X'.Adj] (e : X ≃g X') (u v : V) :
    commonNeighborsCount X' (e u) (e v) = commonNeighborsCount X u v := by
  rw [commonNeighborsCount_eq_card_filter, commonNeighborsCount_eq_card_filter]
  refine Finset.card_bij (fun w _ ↦ e.symm w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun w hw ↦ ⟨e w, ?_, e.symm_apply_apply w⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rwa [← e.map_rel_iff, ← e.map_rel_iff, e.apply_symm_apply]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rwa [e.map_rel_iff, e.map_rel_iff]

end SubsetDegreesAndCommonNeighbors

/-! ### 2. Ordered-Pair Common-Neighbour Multisets and External Obstruction -/

section CommonNeighborMultisets
variable {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

/-- The ordered-pair common-neighbour multiset
$\Lambda_X(U, W) = \{\lambda_X(u, v) : (u, v) \in U \times W\}$. -/
def commonNeighborMultiset (X : SimpleGraph V) [DecidableRel X.Adj]
    (U W : Finset V) : Multiset ℕ :=
  (U ×ˢ W).val.map (fun p ↦ commonNeighborsCount X p.1 p.2)
lemma commonNeighborMultiset_def (X : SimpleGraph V) [DecidableRel X.Adj] (U W : Finset V) :
    commonNeighborMultiset X U W =
      (U ×ˢ W).val.map (fun p ↦ commonNeighborsCount X p.1 p.2) := by rfl
@[simp, grind =] lemma card_commonNeighborMultiset (X : SimpleGraph V) [DecidableRel X.Adj]
    (U W : Finset V) : (commonNeighborMultiset X U W).card = U.card * W.card := by
  simp [commonNeighborMultiset]
@[simp] lemma commonNeighborMultiset_empty_left (X : SimpleGraph V) [DecidableRel X.Adj]
    (W : Finset V) : commonNeighborMultiset X ∅ W = 0 := by simp [commonNeighborMultiset]
@[simp] lemma commonNeighborMultiset_empty_right (X : SimpleGraph V) [DecidableRel X.Adj]
    (U : Finset V) : commonNeighborMultiset X U ∅ = 0 := by simp [commonNeighborMultiset]
lemma mem_commonNeighborMultiset {X : SimpleGraph V} [DecidableRel X.Adj] {U W : Finset V}
    {m : ℕ} :
    m ∈ commonNeighborMultiset X U W ↔ ∃ u ∈ U, ∃ v ∈ W, commonNeighborsCount X u v = m := by
  simp only [commonNeighborMultiset, Multiset.mem_map, Finset.mem_val, Finset.mem_product,
    Prod.exists]
  exact ⟨fun ⟨u, v, ⟨hu, hv⟩, hm⟩ ↦ ⟨u, hu, v, hv, hm⟩,
    fun ⟨u, hu, v, hv, hm⟩ ↦ ⟨u, v, ⟨hu, hv⟩, hm⟩⟩

/-- Multiplicity of `m` in `commonNeighborMultiset X U W`. -/
lemma count_commonNeighborMultiset (X : SimpleGraph V) [DecidableRel X.Adj]
    (U W : Finset V) (m : ℕ) :
    Multiset.count m (commonNeighborMultiset X U W) =
      ((U ×ˢ W).filter (fun p ↦ commonNeighborsCount X p.1 p.2 = m)).card := by
  rw [commonNeighborMultiset, Multiset.count_map, Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr (fun _ _ ↦ eq_comm))

/-- Swapping `U` and `W` preserves `commonNeighborMultiset`: $\Lambda_X(U, W) = \Lambda_X(W, U)$. -/
lemma commonNeighborMultiset_swap (X : SimpleGraph V) [DecidableRel X.Adj] (U W : Finset V) :
    commonNeighborMultiset X U W = commonNeighborMultiset X W U := by
  have hprod : W ×ˢ U = (U ×ˢ W).map ⟨Prod.swap, Prod.swap_injective⟩ := by
    ext ⟨w, u⟩; simp [and_comm]
  rw [commonNeighborMultiset, commonNeighborMultiset, hprod, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl (fun p _ ↦ commonNeighborsCount_comm X p.1 p.2)

/-- Additivity of `commonNeighborMultiset` over a disjoint union in the left argument. -/
lemma commonNeighborMultiset_disjUnion_left {X : SimpleGraph V} [DecidableRel X.Adj]
    {U₁ U₂ W : Finset V} (h : Disjoint U₁ U₂) :
    commonNeighborMultiset X (U₁ ∪ U₂) W =
      commonNeighborMultiset X U₁ W + commonNeighborMultiset X U₂ W := by
  have hdisj : Disjoint (U₁ ×ˢ W) (U₂ ×ˢ W) := by
    rw [Finset.disjoint_left] at h ⊢
    exact fun p hp₁ hp₂ ↦ h (Finset.mem_product.mp hp₁).1 (Finset.mem_product.mp hp₂).1
  rw [commonNeighborMultiset, Finset.union_product, ← Finset.disjUnion_eq_union _ _ hdisj,
    Finset.disjUnion_val, Multiset.map_add]; rfl
/-- Additivity of `commonNeighborMultiset` over a disjoint union in the right argument. -/
lemma commonNeighborMultiset_disjUnion_right {X : SimpleGraph V} [DecidableRel X.Adj]
    {U W₁ W₂ : Finset V} (h : Disjoint W₁ W₂) :
    commonNeighborMultiset X U (W₁ ∪ W₂) =
      commonNeighborMultiset X U W₁ + commonNeighborMultiset X U W₂ := by
  rw [commonNeighborMultiset_swap X U (W₁ ∪ W₂), commonNeighborMultiset_disjUnion_left h,
    commonNeighborMultiset_swap X W₁ U, commonNeighborMultiset_swap X W₂ U]

/-- Congruence of `commonNeighborMultiset` when common-neighbour counts agree on `U × W`. -/
lemma commonNeighborMultiset_congr {X Y : SimpleGraph V} [DecidableRel X.Adj] [DecidableRel Y.Adj]
    {U W : Finset V}
    (h : ∀ u ∈ U, ∀ w ∈ W, commonNeighborsCount X u w = commonNeighborsCount Y u w) :
    commonNeighborMultiset X U W = commonNeighborMultiset Y U W := by
  rw [commonNeighborMultiset, commonNeighborMultiset]
  refine Multiset.map_congr rfl (fun p hp ↦ ?_)
  rw [Finset.mem_val, Finset.mem_product] at hp; exact h p.1 hp.1 p.2 hp.2

private lemma commonNeighborMultiset_map_iso {X : SimpleGraph V} {X' : SimpleGraph V'}
    [DecidableRel X.Adj] [DecidableRel X'.Adj] (e : X ≃g X') (U W : Finset V) :
    commonNeighborMultiset X' (U.map e.toEquiv.toEmbedding) (W.map e.toEquiv.toEmbedding) =
      commonNeighborMultiset X U W := by
  have hprod : U.map e.toEquiv.toEmbedding ×ˢ W.map e.toEquiv.toEmbedding =
      (U ×ˢ W).map (Equiv.prodCongr e.toEquiv e.toEquiv).toEmbedding := by
    ext ⟨u', w'⟩
    simp only [Finset.mem_product, Finset.mem_map, Equiv.toEmbedding_apply, Prod.exists,
      Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, ⟨w, hw, rfl⟩⟩; exact ⟨u, w, ⟨hu, hw⟩, rfl, rfl⟩
    · rintro ⟨u, w, ⟨hu, hw⟩, rfl, rfl⟩; exact ⟨⟨u, hu, rfl⟩, ⟨w, hw, rfl⟩⟩
  rw [commonNeighborMultiset, commonNeighborMultiset, hprod, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl (fun p _ ↦ commonNeighborsCount_of_iso e p.1 p.2)

/-- Isomorphism invariance of the global ordered-pair common-neighbour multiset
$\Lambda_X(V(X), V(X))$. -/
lemma commonNeighborMultiset_univ_eq_of_iso {X : SimpleGraph V} {X' : SimpleGraph V'}
    [DecidableRel X.Adj] [DecidableRel X'.Adj] (e : X ≃g X') :
    commonNeighborMultiset X Finset.univ Finset.univ =
      commonNeighborMultiset X' Finset.univ Finset.univ := by
  rw [← commonNeighborMultiset_map_iso e Finset.univ Finset.univ]; simp

/-- The degree-refined ordered-pair common-neighbour multiset
$\Lambda_{r, X}(U, W) = \{\lambda_X(u, v) : u \in U,\ d_X(u) = r,\ v \in W\}$. -/
def degCommonNeighborMultiset (X : SimpleGraph V) [DecidableRel X.Adj]
    (r : ℤ) (U W : Finset V) : Multiset ℕ :=
  ((U.filter fun u ↦ (X.degree u : ℤ) = r) ×ˢ W).val.map
    (fun p ↦ commonNeighborsCount X p.1 p.2)

lemma degCommonNeighborMultiset_def (X : SimpleGraph V) [DecidableRel X.Adj]
    (r : ℤ) (U W : Finset V) :
    degCommonNeighborMultiset X r U W =
      ((U.filter fun u ↦ (X.degree u : ℤ) = r) ×ˢ W).val.map
        (fun p ↦ commonNeighborsCount X p.1 p.2) := by rfl

lemma degCommonNeighborMultiset_eq_commonNeighborMultiset_filter (X : SimpleGraph V)
    [DecidableRel X.Adj] (r : ℤ) (U W : Finset V) :
    degCommonNeighborMultiset X r U W =
      commonNeighborMultiset X (U.filter fun u ↦ (X.degree u : ℤ) = r) W := by rfl

/-- For negative integer `r < 0`, `degCommonNeighborMultiset X r U W` is empty. -/
lemma degCommonNeighborMultiset_of_neg (X : SimpleGraph V) [DecidableRel X.Adj]
    {r : ℤ} (hr : r < 0) (U W : Finset V) :
    degCommonNeighborMultiset X r U W = 0 := by
  rw [degCommonNeighborMultiset_eq_commonNeighborMultiset_filter,
    Finset.filter_eq_empty_iff.mpr (fun _ _ hdeg ↦ by omega), commonNeighborMultiset_empty_left]

@[simp] lemma degCommonNeighborMultiset_empty_left (X : SimpleGraph V) [DecidableRel X.Adj]
    (r : ℤ) (W : Finset V) : degCommonNeighborMultiset X r ∅ W = 0 := by
  simp [degCommonNeighborMultiset]

@[simp] lemma degCommonNeighborMultiset_empty_right (X : SimpleGraph V) [DecidableRel X.Adj]
    (r : ℤ) (U : Finset V) : degCommonNeighborMultiset X r U ∅ = 0 := by
  simp [degCommonNeighborMultiset]

/-- Additivity of `degCommonNeighborMultiset` over a disjoint union in the left argument. -/
lemma degCommonNeighborMultiset_disjUnion_left {X : SimpleGraph V} [DecidableRel X.Adj]
    {r : ℤ} {U₁ U₂ W : Finset V} (h : Disjoint U₁ U₂) :
    degCommonNeighborMultiset X r (U₁ ∪ U₂) W =
      degCommonNeighborMultiset X r U₁ W + degCommonNeighborMultiset X r U₂ W := by
  rw [degCommonNeighborMultiset_eq_commonNeighborMultiset_filter, Finset.filter_union,
    commonNeighborMultiset_disjUnion_left (h.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))]; rfl

/-- Additivity of `degCommonNeighborMultiset` over a disjoint union in the right argument. -/
lemma degCommonNeighborMultiset_disjUnion_right {X : SimpleGraph V} [DecidableRel X.Adj]
    {r : ℤ} {U W₁ W₂ : Finset V} (h : Disjoint W₁ W₂) :
    degCommonNeighborMultiset X r U (W₁ ∪ W₂) =
      degCommonNeighborMultiset X r U W₁ + degCommonNeighborMultiset X r U W₂ := by
  rw [degCommonNeighborMultiset_eq_commonNeighborMultiset_filter]
  exact commonNeighborMultiset_disjUnion_right h

/-- Isomorphism invariance of the global degree-refined common-neighbour multiset
$\Lambda_{r, X}(V(X), V(X))$. -/
lemma degCommonNeighborMultiset_univ_eq_of_iso {X : SimpleGraph V} {X' : SimpleGraph V'}
    [DecidableRel X.Adj] [DecidableRel X'.Adj] (e : X ≃g X') (r : ℤ) :
    degCommonNeighborMultiset X r Finset.univ Finset.univ =
      degCommonNeighborMultiset X' r Finset.univ Finset.univ := by
  rw [degCommonNeighborMultiset_eq_commonNeighborMultiset_filter,
    degCommonNeighborMultiset_eq_commonNeighborMultiset_filter,
    ← commonNeighborMultiset_map_iso e _ Finset.univ]
  congr 1
  · ext u'
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨u, hdeg, rfl⟩; simpa [e.degree_eq u] using hdeg
    · intro hdeg; exact ⟨e.symm u', by simpa [e.degree_eq (e.symm u')] using hdeg,
        e.apply_symm_apply u'⟩
  · simp

/-- Multiplicity of `m` in `degCommonNeighborMultiset X r U W`. -/
lemma count_degCommonNeighborMultiset (X : SimpleGraph V) [DecidableRel X.Adj]
    (r : ℤ) (U W : Finset V) (m : ℕ) :
    Multiset.count m (degCommonNeighborMultiset X r U W) =
      (((U.filter fun u ↦ (X.degree u : ℤ) = r) ×ˢ W).filter
        (fun p ↦ commonNeighborsCount X p.1 p.2 = m)).card := by
  rw [degCommonNeighborMultiset_eq_commonNeighborMultiset_filter]
  exact count_commonNeighborMultiset X (U.filter fun u ↦ (X.degree u : ℤ) = r) W m

/-- The external common-neighbour multiset
$\overline{\Lambda}_X(U) = \Lambda_X(U, V(X) \setminus U)$ across `(U, Finset.univ \ U)`. -/
def extCommonNeighborMultiset (X : SimpleGraph V) [DecidableRel X.Adj]
    (U : Finset V) : Multiset ℕ :=
  commonNeighborMultiset X U (Finset.univ \ U)

lemma extCommonNeighborMultiset_def (X : SimpleGraph V) [DecidableRel X.Adj] (U : Finset V) :
    extCommonNeighborMultiset X U = commonNeighborMultiset X U (Finset.univ \ U) := by rfl

private lemma degCommonNeighborMultiset_univ_decomp (X : SimpleGraph V) [DecidableRel X.Adj]
    (r : ℤ) (C : Finset V) :
    degCommonNeighborMultiset X r Finset.univ Finset.univ =
      (degCommonNeighborMultiset X r C C +
        degCommonNeighborMultiset X r (Finset.univ \ C) (Finset.univ \ C)) +
      (degCommonNeighborMultiset X r C (Finset.univ \ C) +
        degCommonNeighborMultiset X r (Finset.univ \ C) C) := by
  have huniv : (Finset.univ : Finset V) = C ∪ (Finset.univ \ C) :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ C)).symm
  have hdisj : Disjoint C (Finset.univ \ C) := disjoint_sdiff_self_right
  conv_lhs => rw [huniv]
  rw [degCommonNeighborMultiset_disjUnion_left hdisj,
    degCommonNeighborMultiset_disjUnion_right hdisj,
    degCommonNeighborMultiset_disjUnion_right hdisj]; abel

/-- General external common-neighbour non-isomorphism criterion: if two graphs `X` and `X'` have
equal internal degree-`r` common-neighbour multisets on `C` / `C'` and on their complements, while
the external ordered-pair multisets across the cuts differ, then `X` and `X'` are
non-isomorphic. -/
theorem isEmpty_iso_of_degCommonNeighborMultiset_ext_ne
    {X : SimpleGraph V} {X' : SimpleGraph V'} [DecidableRel X.Adj] [DecidableRel X'.Adj]
    {C : Finset V} {C' : Finset V'} {r : ℤ}
    (hCC : degCommonNeighborMultiset X r C C = degCommonNeighborMultiset X' r C' C')
    (hYY : degCommonNeighborMultiset X r (Finset.univ \ C) (Finset.univ \ C) =
      degCommonNeighborMultiset X' r (Finset.univ \ C') (Finset.univ \ C'))
    (hext : degCommonNeighborMultiset X r C (Finset.univ \ C) +
        degCommonNeighborMultiset X r (Finset.univ \ C) C ≠
      degCommonNeighborMultiset X' r C' (Finset.univ \ C') +
        degCommonNeighborMultiset X' r (Finset.univ \ C') C') :
    IsEmpty (X ≃g X') := by
  refine ⟨fun e ↦ hext ?_⟩
  have hiso := degCommonNeighborMultiset_univ_eq_of_iso e r
  rw [degCommonNeighborMultiset_univ_decomp X r C,
    degCommonNeighborMultiset_univ_decomp X' r C', hCC, hYY] at hiso
  exact add_left_cancel hiso

/-- Same-vertex-set specialization of the external degree-refined common-neighbour obstruction for
a bipartition $V = C \sqcup Y$. -/
theorem isEmpty_iso_of_degCommonNeighborMultiset_partition_ne
    {X X' : SimpleGraph V} [DecidableRel X.Adj] [DecidableRel X'.Adj]
    {C Y : Finset V} {r : ℤ} (hdisj : Disjoint C Y) (hunion : C ∪ Y = Finset.univ)
    (hCC : degCommonNeighborMultiset X r C C = degCommonNeighborMultiset X' r C C)
    (hYY : degCommonNeighborMultiset X r Y Y = degCommonNeighborMultiset X' r Y Y)
    (hext : degCommonNeighborMultiset X r C Y + degCommonNeighborMultiset X r Y C ≠
      degCommonNeighborMultiset X' r C Y + degCommonNeighborMultiset X' r Y C) :
    IsEmpty (X ≃g X') := by
  have hY : Finset.univ \ C = Y := by rw [← hunion, Finset.union_sdiff_cancel_left hdisj]
  rw [← hY] at hYY hext
  exact isEmpty_iso_of_degCommonNeighborMultiset_ext_ne hCC hYY hext

end CommonNeighborMultisets

/-! ### 3. The $t$-Clique Extension -/

section CliqueExtension
variable {V : Type*}

/-- The $t$-clique extension of a simple graph `G` on `V × Fin t`, where `(u, i)` and `(v, j)` are
adjacent if and only if `(u = v ∧ i ≠ j) ∨ G.Adj u v`. -/
def cliqueExt (G : SimpleGraph V) (t : ℕ) : SimpleGraph (V × Fin t) where
  Adj p q := (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ G.Adj p.1 q.1
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩) (fun ha ↦ Or.inr ha.symm)⟩
  loopless := ⟨fun p h ↦ h.elim (fun ⟨_, h2⟩ ↦ h2 rfl) (G.loopless.irrefl p.1)⟩

lemma cliqueExt_def (G : SimpleGraph V) (t : ℕ) (p q : V × Fin t) :
    (cliqueExt G t).Adj p q = ((p.1 = q.1 ∧ p.2 ≠ q.2) ∨ G.Adj p.1 q.1) := by rfl

@[simp, grind =] lemma cliqueExt_adj {G : SimpleGraph V} {t : ℕ} {p q : V × Fin t} :
    (cliqueExt G t).Adj p q ↔ (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ G.Adj p.1 q.1 := by rfl

/-- Decidable adjacency on `cliqueExt G t`. -/
instance instDecidableRelCliqueExtAdj [DecidableEq V] (G : SimpleGraph V) (t : ℕ)
    [DecidableRel G.Adj] : DecidableRel (cliqueExt G t).Adj := fun p q ↦
  inferInstanceAs <| Decidable ((p.1 = q.1 ∧ p.2 ≠ q.2) ∨ G.Adj p.1 q.1)

/-- Explicit decomposition of the neighbourhood of `p` in `cliqueExt G t` into its intra-fibre
clique part and lifted `G`-neighbourhood part. -/
lemma neighborFinset_cliqueExt [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (p : V × Fin t) :
    (cliqueExt G t).neighborFinset p =
      ({p.1} : Finset V) ×ˢ (Finset.univ.erase p.2) ∪ G.neighborFinset p.1 ×ˢ Finset.univ := by
  rcases p with ⟨x, a⟩; ext ⟨y, b⟩
  simp only [SimpleGraph.mem_neighborFinset, cliqueExt_adj, Finset.mem_union, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true]
  by_cases hxy : x = y <;> simp [hxy, eq_comm]

/-- Degree of a vertex `p = (x, a)` in the $t$-clique extension:
$d_{H}(x, a) = t\, d_G(x) + (t - 1)$. -/
@[simp, grind =] lemma degree_cliqueExt [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (p : V × Fin t) :
    (cliqueExt G t).degree p = t * G.degree p.1 + (t - 1) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_cliqueExt]
  have hdisj : Disjoint (({p.1} : Finset V) ×ˢ (Finset.univ.erase p.2))
      (G.neighborFinset p.1 ×ˢ (Finset.univ : Finset (Fin t))) := by
    rw [Finset.disjoint_left]; rintro ⟨y, _⟩ h₁ h₂
    rw [Finset.mem_product, Finset.mem_singleton] at h₁
    rw [Finset.mem_product, G.mem_neighborFinset] at h₂
    exact G.loopless.irrefl p.1 (h₁.1 ▸ h₂.1)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    Finset.card_singleton, one_mul, Finset.card_erase_of_mem (Finset.mem_univ p.2),
    Finset.card_univ, Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree,
    add_comm, mul_comm]

end CliqueExtension

/-! ### 4. WQH Partitions, WQH-Type Graphs, WQH Switching, and the WQH Matrix -/

section WQHSwitching

/-- A 5-part partition $V = C_1 \sqcup C_2 \sqcup D_1 \sqcup D_2 \sqcup D_3$ of a finite vertex
type `V` for Wang-Qiu-Hu switching. -/
@[ext]
structure WQHPartition (V : Type*) [Fintype V] [DecidableEq V] where
  /-- First switching part $C_1$. -/
  C₁ : Finset V
  /-- Second switching part $C_2$. -/
  C₂ : Finset V
  /-- First switched external part $D_1$. -/
  D₁ : Finset V
  /-- Second switched external part $D_2$. -/
  D₂ : Finset V
  /-- Unswitched external part $D_3$. -/
  D₃ : Finset V
  /-- Disjointness of $C_1$ and $C_2$. -/
  disj_C₁_C₂ : Disjoint C₁ C₂
  /-- Disjointness of $C_1$ and $D_1$. -/
  disj_C₁_D₁ : Disjoint C₁ D₁
  /-- Disjointness of $C_1$ and $D_2$. -/
  disj_C₁_D₂ : Disjoint C₁ D₂
  /-- Disjointness of $C_1$ and $D_3$. -/
  disj_C₁_D₃ : Disjoint C₁ D₃
  /-- Disjointness of $C_2$ and $D_1$. -/
  disj_C₂_D₁ : Disjoint C₂ D₁
  /-- Disjointness of $C_2$ and $D_2$. -/
  disj_C₂_D₂ : Disjoint C₂ D₂
  /-- Disjointness of $C_2$ and $D_3$. -/
  disj_C₂_D₃ : Disjoint C₂ D₃
  /-- Disjointness of $D_1$ and $D_2$. -/
  disj_D₁_D₂ : Disjoint D₁ D₂
  /-- Disjointness of $D_1$ and $D_3$. -/
  disj_D₁_D₃ : Disjoint D₁ D₃
  /-- Disjointness of $D_2$ and $D_3$. -/
  disj_D₂_D₃ : Disjoint D₂ D₃
  /-- Exhaustiveness $C_1 \cup C_2 \cup D_1 \cup D_2 \cup D_3 = V$. -/
  union_eq_univ : C₁ ∪ C₂ ∪ D₁ ∪ D₂ ∪ D₃ = Finset.univ

namespace WQHPartition
variable {V : Type*} [Fintype V] [DecidableEq V] (P : WQHPartition V)

/-- The switching set $S = C_1 \cup C_2$ of a `WQHPartition`. -/
def S : Finset V := P.C₁ ∪ P.C₂
lemma S_def : P.S = P.C₁ ∪ P.C₂ := by rfl

/-- The external complement $Y = D_1 \cup D_2 \cup D_3$ of a `WQHPartition`. -/
def Y : Finset V := P.D₁ ∪ P.D₂ ∪ P.D₃
lemma Y_def : P.Y = P.D₁ ∪ P.D₂ ∪ P.D₃ := by rfl

@[simp, grind =] lemma mem_S {x : V} : x ∈ P.S ↔ x ∈ P.C₁ ∨ x ∈ P.C₂ := by simp [S]
@[simp, grind =] lemma mem_Y {x : V} : x ∈ P.Y ↔ x ∈ P.D₁ ∨ x ∈ P.D₂ ∨ x ∈ P.D₃ := by
  rw [Y, Finset.mem_union, Finset.mem_union, or_assoc]

/-- Five-way membership classification of any vertex `x : V` in a `WQHPartition`. -/
lemma mem_parts (x : V) : x ∈ P.C₁ ∨ x ∈ P.C₂ ∨ x ∈ P.D₁ ∨ x ∈ P.D₂ ∨ x ∈ P.D₃ := by
  have hx : x ∈ P.C₁ ∪ P.C₂ ∪ P.D₁ ∪ P.D₂ ∪ P.D₃ := P.union_eq_univ.symm ▸ Finset.mem_univ x
  simpa [Finset.mem_union, or_assoc] using hx

@[simp] lemma disj_S_Y : Disjoint P.S P.Y := by
  rw [S, Y]
  simp [P.disj_C₁_D₁, P.disj_C₁_D₂, P.disj_C₁_D₃, P.disj_C₂_D₁, P.disj_C₂_D₂, P.disj_C₂_D₃]
@[simp] lemma disj_Y_S : Disjoint P.Y P.S := P.disj_S_Y.symm
lemma disj_S_D₁_union_D₂ : Disjoint P.S (P.D₁ ∪ P.D₂) := by
  rw [S]; simp [P.disj_C₁_D₁, P.disj_C₁_D₂, P.disj_C₂_D₁, P.disj_C₂_D₂]
@[simp] lemma S_union_Y : P.S ∪ P.Y = Finset.univ := by
  simpa [S, Y, Finset.union_assoc] using P.union_eq_univ
@[simp] lemma Y_union_S : P.Y ∪ P.S = Finset.univ := by rw [Finset.union_comm, P.S_union_Y]

lemma mem_S_or_mem_Y (x : V) : x ∈ P.S ∨ x ∈ P.Y :=
  Finset.mem_union.mp (P.S_union_Y.symm ▸ Finset.mem_univ x)
lemma notMem_Y_iff_mem_S {x : V} : x ∉ P.Y ↔ x ∈ P.S :=
  ⟨fun hx ↦ (P.mem_S_or_mem_Y x).resolve_right hx, fun hx ↦ Finset.disjoint_left.mp P.disj_S_Y hx⟩
lemma notMem_S_iff_mem_Y {x : V} : x ∉ P.S ↔ x ∈ P.Y :=
  ⟨fun hx ↦ (P.mem_S_or_mem_Y x).resolve_left hx, fun hx ↦ Finset.disjoint_right.mp P.disj_S_Y hx⟩

/-- `P.Y` equals the set complement `Finset.univ \ P.S`. -/
lemma Y_eq_sdiff_S : P.Y = Finset.univ \ P.S := by
  rw [← P.S_union_Y, Finset.union_sdiff_cancel_left P.disj_S_Y]
@[simp, grind =] lemma sdiff_S_eq_Y : Finset.univ \ P.S = P.Y := P.Y_eq_sdiff_S.symm
@[simp, grind =] lemma sdiff_Y_eq_S : Finset.univ \ P.Y = P.S := by
  rw [← P.Y_union_S, Finset.union_sdiff_cancel_left P.disj_Y_S]

/-- Indexed switching side `side P 0 = P.C₁`, `side P 1 = P.C₂`. -/
def side (i : Fin 2) : Finset V := if i = 0 then P.C₁ else P.C₂
lemma side_def (i : Fin 2) : P.side i = if i = 0 then P.C₁ else P.C₂ := by rfl
@[simp, grind =] lemma side_zero : P.side 0 = P.C₁ := by rfl
@[simp, grind =] lemma side_one : P.side 1 = P.C₂ := by rfl

/-- Indexed external switched part `extPart P 0 = P.D₁`, `extPart P 1 = P.D₂`. -/
def extPart (i : Fin 2) : Finset V := if i = 0 then P.D₁ else P.D₂
lemma extPart_def (i : Fin 2) : P.extPart i = if i = 0 then P.D₁ else P.D₂ := by rfl
@[simp, grind =] lemma extPart_zero : P.extPart 0 = P.D₁ := by rfl
@[simp, grind =] lemma extPart_one : P.extPart 1 = P.D₂ := by rfl

/-- The dual `WQHPartition` obtained by interchanging `D₁` and `D₂`. -/
def swapD₁D₂ : WQHPartition V where
  C₁ := P.C₁; C₂ := P.C₂; D₁ := P.D₂; D₂ := P.D₁; D₃ := P.D₃
  disj_C₁_C₂ := P.disj_C₁_C₂; disj_C₁_D₁ := P.disj_C₁_D₂; disj_C₁_D₂ := P.disj_C₁_D₁
  disj_C₁_D₃ := P.disj_C₁_D₃; disj_C₂_D₁ := P.disj_C₂_D₂; disj_C₂_D₂ := P.disj_C₂_D₁
  disj_C₂_D₃ := P.disj_C₂_D₃; disj_D₁_D₂ := P.disj_D₁_D₂.symm
  disj_D₁_D₃ := P.disj_D₂_D₃; disj_D₂_D₃ := P.disj_D₁_D₃
  union_eq_univ := by
    ext x; have hx := Finset.ext_iff.mp P.union_eq_univ x
    simp only [Finset.mem_union] at hx ⊢; tauto

@[simp] lemma swapD₁D₂_C₁ : P.swapD₁D₂.C₁ = P.C₁ := by rfl
@[simp] lemma swapD₁D₂_C₂ : P.swapD₁D₂.C₂ = P.C₂ := by rfl
@[simp] lemma swapD₁D₂_D₁ : P.swapD₁D₂.D₁ = P.D₂ := by rfl
@[simp] lemma swapD₁D₂_D₂ : P.swapD₁D₂.D₂ = P.D₁ := by rfl
@[simp] lemma swapD₁D₂_D₃ : P.swapD₁D₂.D₃ = P.D₃ := by rfl
@[simp] lemma swapD₁D₂_S : P.swapD₁D₂.S = P.S := by rfl
@[simp] lemma swapD₁D₂_Y : P.swapD₁D₂.Y = P.Y := by
  ext x; simp only [Y, swapD₁D₂_D₁, swapD₁D₂_D₂, swapD₁D₂_D₃, Finset.mem_union]; tauto
@[simp] lemma swapD₁D₂_swapD₁D₂ : P.swapD₁D₂.swapD₁D₂ = P := by ext <;> simp

end WQHPartition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `IsWQHType G P` states that `G` is of Wang-Qiu-Hu type with respect to `P`:
1. `|C₁| = |C₂|`;
2. `d_{C₁}(u) - d_{C₂}(u) = d_{C₂}(v) - d_{C₁}(v)` in `ℤ` for all `u ∈ C₁`, `v ∈ C₂`;
3. `N_G(x) ∩ (D₁ ∪ D₂) = D₁` for all `x ∈ C₁`;
4. `N_G(y) ∩ (D₁ ∪ D₂) = D₂` for all `y ∈ C₂`;
5. `d_{C₁}(w) = d_{C₂}(w)` for all `w ∈ D₃`. -/
def IsWQHType (G : SimpleGraph V) [DecidableRel G.Adj] (P : WQHPartition V) : Prop :=
  P.C₁.card = P.C₂.card ∧
  (∀ u ∈ P.C₁, ∀ v ∈ P.C₂,
    (setDegree G P.C₁ u : ℤ) - (setDegree G P.C₂ u : ℤ) =
      (setDegree G P.C₂ v : ℤ) - (setDegree G P.C₁ v : ℤ)) ∧
  (∀ x ∈ P.C₁, G.neighborFinset x ∩ (P.D₁ ∪ P.D₂) = P.D₁) ∧
  (∀ y ∈ P.C₂, G.neighborFinset y ∩ (P.D₁ ∪ P.D₂) = P.D₂) ∧
  (∀ w ∈ P.D₃, setDegree G P.C₁ w = setDegree G P.C₂ w)

lemma isWQHType_def (G : SimpleGraph V) [DecidableRel G.Adj] (P : WQHPartition V) :
    IsWQHType G P ↔
      P.C₁.card = P.C₂.card ∧
      (∀ u ∈ P.C₁, ∀ v ∈ P.C₂,
        (setDegree G P.C₁ u : ℤ) - (setDegree G P.C₂ u : ℤ) =
          (setDegree G P.C₂ v : ℤ) - (setDegree G P.C₁ v : ℤ)) ∧
      (∀ x ∈ P.C₁, G.neighborFinset x ∩ (P.D₁ ∪ P.D₂) = P.D₁) ∧
      (∀ y ∈ P.C₂, G.neighborFinset y ∩ (P.D₁ ∪ P.D₂) = P.D₂) ∧
      (∀ w ∈ P.D₃, setDegree G P.C₁ w = setDegree G P.C₂ w) := by rfl

namespace IsWQHType
variable {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}

lemma card_C₁_eq_card_C₂ (hG : IsWQHType G P) : P.C₁.card = P.C₂.card := hG.1
lemma deg_diff_eq (hG : IsWQHType G P) {u v : V} (hu : u ∈ P.C₁) (hv : v ∈ P.C₂) :
    (setDegree G P.C₁ u : ℤ) - (setDegree G P.C₂ u : ℤ) =
      (setDegree G P.C₂ v : ℤ) - (setDegree G P.C₁ v : ℤ) := hG.2.1 u hu v hv
lemma neighborFinset_inter_of_mem_C₁ (hG : IsWQHType G P) {x : V} (hx : x ∈ P.C₁) :
    G.neighborFinset x ∩ (P.D₁ ∪ P.D₂) = P.D₁ := hG.2.2.1 x hx
lemma neighborFinset_inter_of_mem_C₂ (hG : IsWQHType G P) {y : V} (hy : y ∈ P.C₂) :
    G.neighborFinset y ∩ (P.D₁ ∪ P.D₂) = P.D₂ := hG.2.2.2.1 y hy

lemma adj_of_mem_C₁_mem_D₁ (hG : IsWQHType G P) {x z : V} (hx : x ∈ P.C₁) (hz : z ∈ P.D₁) :
    G.Adj x z := by
  have hmem : z ∈ G.neighborFinset x ∩ (P.D₁ ∪ P.D₂) := by
    rwa [hG.neighborFinset_inter_of_mem_C₁ hx]
  exact (G.mem_neighborFinset x z).mp (Finset.mem_inter.mp hmem).1
lemma not_adj_of_mem_C₁_mem_D₂ (hG : IsWQHType G P) {x z : V} (hx : x ∈ P.C₁) (hz : z ∈ P.D₂) :
    ¬ G.Adj x z := fun hadj ↦ by
  have hmem : z ∈ G.neighborFinset x ∩ (P.D₁ ∪ P.D₂) :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr hadj, Finset.mem_union_right _ hz⟩
  rw [hG.neighborFinset_inter_of_mem_C₁ hx] at hmem
  exact Finset.disjoint_left.mp P.disj_D₁_D₂ hmem hz
lemma adj_of_mem_C₂_mem_D₂ (hG : IsWQHType G P) {y z : V} (hy : y ∈ P.C₂) (hz : z ∈ P.D₂) :
    G.Adj y z := by
  have hmem : z ∈ G.neighborFinset y ∩ (P.D₁ ∪ P.D₂) := by
    rwa [hG.neighborFinset_inter_of_mem_C₂ hy]
  exact (G.mem_neighborFinset y z).mp (Finset.mem_inter.mp hmem).1
lemma not_adj_of_mem_C₂_mem_D₁ (hG : IsWQHType G P) {y z : V} (hy : y ∈ P.C₂) (hz : z ∈ P.D₁) :
    ¬ G.Adj y z := fun hadj ↦ by
  have hmem : z ∈ G.neighborFinset y ∩ (P.D₁ ∪ P.D₂) :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr hadj, Finset.mem_union_left _ hz⟩
  rw [hG.neighborFinset_inter_of_mem_C₂ hy] at hmem
  exact Finset.disjoint_left.mp P.disj_D₁_D₂ hz hmem
lemma setDegree_D₃_eq (hG : IsWQHType G P) {w : V} (hw : w ∈ P.D₃) :
    setDegree G P.C₁ w = setDegree G P.C₂ w := hG.2.2.2.2 w hw

end IsWQHType

/-- The Wang-Qiu-Hu switched graph $G'$ of `G` with respect to `P`: adjacencies between `C₁` and
`D₁ ∪ D₂` become `C₁ × D₂`, adjacencies between `C₂` and `D₁ ∪ D₂` become `C₂ × D₁`, and all
remaining adjacencies coincide with `G`. -/
def wqhSwitch (G : SimpleGraph V) (P : WQHPartition V) : SimpleGraph V where
  Adj u v :=
    if (u ∈ P.S ∧ v ∈ P.D₁ ∪ P.D₂) ∨ (v ∈ P.S ∧ u ∈ P.D₁ ∪ P.D₂) then
      (u ∈ P.C₁ ∧ v ∈ P.D₂) ∨ (v ∈ P.C₁ ∧ u ∈ P.D₂) ∨
        (u ∈ P.C₂ ∧ v ∈ P.D₁) ∨ (v ∈ P.C₂ ∧ u ∈ P.D₁)
    else G.Adj u v
  symm := ⟨by
    intro u v h
    by_cases hcut : (u ∈ P.S ∧ v ∈ P.D₁ ∪ P.D₂) ∨ (v ∈ P.S ∧ u ∈ P.D₁ ∪ P.D₂)
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hcut).elim)] at h
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hcut.symm).elim)]; tauto
    · have hcut' : ¬ ((v ∈ P.S ∧ u ∈ P.D₁ ∪ P.D₂) ∨ (u ∈ P.S ∧ v ∈ P.D₁ ∪ P.D₂)) := by tauto
      rw [ite_eq_right_iff.mpr (fun hp ↦ (hcut hp).elim)] at h
      rw [ite_eq_right_iff.mpr (fun hp ↦ (hcut' hp).elim)]; exact h.symm⟩
  loopless := ⟨by
    intro u h
    have hncut : ¬ ((u ∈ P.S ∧ u ∈ P.D₁ ∪ P.D₂) ∨ (u ∈ P.S ∧ u ∈ P.D₁ ∪ P.D₂)) := by
      rintro (⟨hS, hD⟩ | ⟨hS, hD⟩) <;> exact Finset.disjoint_left.mp P.disj_S_D₁_union_D₂ hS hD
    rw [ite_eq_right_iff.mpr (fun hp ↦ (hncut hp).elim)] at h; exact G.loopless.irrefl u h⟩

lemma wqhSwitch_def (G : SimpleGraph V) (P : WQHPartition V) (u v : V) :
    (wqhSwitch G P).Adj u v =
      if (u ∈ P.S ∧ v ∈ P.D₁ ∪ P.D₂) ∨ (v ∈ P.S ∧ u ∈ P.D₁ ∪ P.D₂) then
        (u ∈ P.C₁ ∧ v ∈ P.D₂) ∨ (v ∈ P.C₁ ∧ u ∈ P.D₂) ∨
          (u ∈ P.C₂ ∧ v ∈ P.D₁) ∨ (v ∈ P.C₂ ∧ u ∈ P.D₁)
      else G.Adj u v := by rfl

/-- Decidable adjacency on `wqhSwitch G P`. -/
instance instDecidableRelWQHSwitchAdj (G : SimpleGraph V) (P : WQHPartition V)
    [DecidableRel G.Adj] : DecidableRel (wqhSwitch G P).Adj := fun u v ↦
  inferInstanceAs <| Decidable
    (if (u ∈ P.S ∧ v ∈ P.D₁ ∪ P.D₂) ∨ (v ∈ P.S ∧ u ∈ P.D₁ ∪ P.D₂) then
      (u ∈ P.C₁ ∧ v ∈ P.D₂) ∨ (v ∈ P.C₁ ∧ u ∈ P.D₂) ∨
        (u ∈ P.C₂ ∧ v ∈ P.D₁) ∨ (v ∈ P.C₂ ∧ u ∈ P.D₁)
    else G.Adj u v)

private lemma wqhSwitch_adj_of_not_cut {G : SimpleGraph V} {P : WQHPartition V} {u v : V}
    (hncut : ¬ ((u ∈ P.S ∧ v ∈ P.D₁ ∪ P.D₂) ∨ (v ∈ P.S ∧ u ∈ P.D₁ ∪ P.D₂))) :
    (wqhSwitch G P).Adj u v ↔ G.Adj u v := by
  rw [wqhSwitch_def, ite_eq_right_iff.mpr (fun hp ↦ (hncut hp).elim)]

@[simp] lemma wqhSwitch_adj_of_mem_C₁_mem_D₁ {G : SimpleGraph V} {P : WQHPartition V} {u v : V}
    (hu : u ∈ P.C₁) (hv : v ∈ P.D₁) : ¬ (wqhSwitch G P).Adj u v := by
  rw [wqhSwitch_def, ite_eq_left_iff.mpr (fun hn ↦
    (hn (Or.inl ⟨P.mem_S.mpr (Or.inl hu), Finset.mem_union_left _ hv⟩)).elim)]
  have := Finset.disjoint_left.mp P.disj_D₁_D₂ hv
  have := Finset.disjoint_right.mp P.disj_C₁_D₁ hv
  have := Finset.disjoint_left.mp P.disj_C₁_C₂ hu
  have := Finset.disjoint_right.mp P.disj_C₂_D₁ hv; tauto
@[simp] lemma wqhSwitch_adj_of_mem_D₁_mem_C₁ {G : SimpleGraph V} {P : WQHPartition V} {u v : V}
    (hu : u ∈ P.D₁) (hv : v ∈ P.C₁) : ¬ (wqhSwitch G P).Adj u v :=
  fun h ↦ wqhSwitch_adj_of_mem_C₁_mem_D₁ hv hu h.symm
@[simp] lemma wqhSwitch_adj_of_mem_C₁_mem_D₂ {G : SimpleGraph V} {P : WQHPartition V} {u v : V}
    (hu : u ∈ P.C₁) (hv : v ∈ P.D₂) : (wqhSwitch G P).Adj u v := by
  rw [wqhSwitch_def, ite_eq_left_iff.mpr (fun hn ↦
    (hn (Or.inl ⟨P.mem_S.mpr (Or.inl hu), Finset.mem_union_right _ hv⟩)).elim)]
  exact Or.inl ⟨hu, hv⟩
@[simp] lemma wqhSwitch_adj_of_mem_D₂_mem_C₁ {G : SimpleGraph V} {P : WQHPartition V} {u v : V}
    (hu : u ∈ P.D₂) (hv : v ∈ P.C₁) : (wqhSwitch G P).Adj u v :=
  (wqhSwitch_adj_of_mem_C₁_mem_D₂ hv hu).symm
@[simp] lemma wqhSwitch_adj_of_mem_C₂_mem_D₁ {G : SimpleGraph V} {P : WQHPartition V} {u v : V}
    (hu : u ∈ P.C₂) (hv : v ∈ P.D₁) : (wqhSwitch G P).Adj u v := by
  rw [wqhSwitch_def, ite_eq_left_iff.mpr (fun hn ↦
    (hn (Or.inl ⟨P.mem_S.mpr (Or.inr hu), Finset.mem_union_left _ hv⟩)).elim)]
  exact Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))
@[simp] lemma wqhSwitch_adj_of_mem_D₁_mem_C₂ {G : SimpleGraph V} {P : WQHPartition V} {u v : V}
    (hu : u ∈ P.D₁) (hv : v ∈ P.C₂) : (wqhSwitch G P).Adj u v :=
  (wqhSwitch_adj_of_mem_C₂_mem_D₁ hv hu).symm
@[simp] lemma wqhSwitch_adj_of_mem_C₂_mem_D₂ {G : SimpleGraph V} {P : WQHPartition V} {u v : V}
    (hu : u ∈ P.C₂) (hv : v ∈ P.D₂) : ¬ (wqhSwitch G P).Adj u v := by
  rw [wqhSwitch_def, ite_eq_left_iff.mpr (fun hn ↦
    (hn (Or.inl ⟨P.mem_S.mpr (Or.inr hu), Finset.mem_union_right _ hv⟩)).elim)]
  have := Finset.disjoint_right.mp P.disj_C₁_C₂ hu
  have := Finset.disjoint_right.mp P.disj_C₁_D₂ hv
  have := Finset.disjoint_right.mp P.disj_D₁_D₂ hv
  have := Finset.disjoint_left.mp P.disj_C₂_D₁ hu; tauto
@[simp] lemma wqhSwitch_adj_of_mem_D₂_mem_C₂ {G : SimpleGraph V} {P : WQHPartition V} {u v : V}
    (hu : u ∈ P.D₂) (hv : v ∈ P.C₂) : ¬ (wqhSwitch G P).Adj u v :=
  fun h ↦ wqhSwitch_adj_of_mem_C₂_mem_D₂ hv hu h.symm
@[simp] lemma wqhSwitch_adj_of_mem_S_mem_S {G : SimpleGraph V} {P : WQHPartition V} {u v : V}
    (hu : u ∈ P.S) (hv : v ∈ P.S) : (wqhSwitch G P).Adj u v ↔ G.Adj u v :=
  wqhSwitch_adj_of_not_cut fun h ↦ h.elim
    (fun ⟨_, hvD⟩ ↦ Finset.disjoint_left.mp P.disj_S_D₁_union_D₂ hv hvD)
    (fun ⟨_, huD⟩ ↦ Finset.disjoint_left.mp P.disj_S_D₁_union_D₂ hu huD)
@[simp] lemma wqhSwitch_adj_of_mem_Y_mem_Y {G : SimpleGraph V} {P : WQHPartition V} {u v : V}
    (hu : u ∈ P.Y) (hv : v ∈ P.Y) : (wqhSwitch G P).Adj u v ↔ G.Adj u v :=
  wqhSwitch_adj_of_not_cut fun h ↦ h.elim
    (fun ⟨huS, _⟩ ↦ Finset.disjoint_left.mp P.disj_S_Y huS hu)
    (fun ⟨hvS, _⟩ ↦ Finset.disjoint_left.mp P.disj_S_Y hvS hv)
@[simp] lemma wqhSwitch_adj_of_mem_D₃_right {G : SimpleGraph V} {P : WQHPartition V} {u v : V}
    (hv : v ∈ P.D₃) : (wqhSwitch G P).Adj u v ↔ G.Adj u v :=
  wqhSwitch_adj_of_not_cut <| by
    rintro (⟨_, hvD⟩ | ⟨hvS, _⟩)
    · exact (Finset.mem_union.mp hvD).elim
        (fun h₁ ↦ Finset.disjoint_left.mp P.disj_D₁_D₃ h₁ hv)
        (fun h₂ ↦ Finset.disjoint_left.mp P.disj_D₂_D₃ h₂ hv)
    · exact Finset.disjoint_left.mp P.disj_S_Y hvS (P.mem_Y.mpr (Or.inr (Or.inr hv)))
@[simp] lemma wqhSwitch_adj_of_mem_D₃_left {G : SimpleGraph V} {P : WQHPartition V} {u v : V}
    (hu : u ∈ P.D₃) : (wqhSwitch G P).Adj u v ↔ G.Adj u v := by
  rw [(wqhSwitch G P).adj_comm, G.adj_comm, wqhSwitch_adj_of_mem_D₃_right hu]

/-- If `G` is WQH-type with respect to `P`, then `wqhSwitch G P` is WQH-type with respect to
`P.swapD₁D₂`. -/
lemma IsWQHType.wqhSwitch {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) :
    IsWQHType (Papers.arxiv_2606_13510.wqhSwitch G P) P.swapD₁D₂ := by
  refine ⟨hG.card_C₁_eq_card_C₂, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    rw [WQHPartition.swapD₁D₂_C₁] at hu; rw [WQHPartition.swapD₁D₂_C₂] at hv
    simp only [WQHPartition.swapD₁D₂_C₁, WQHPartition.swapD₁D₂_C₂]
    have hS : ∀ w ∈ P.S, ∀ B : Finset V, B ⊆ P.S →
        setDegree (Papers.arxiv_2606_13510.wqhSwitch G P) B w = setDegree G B w :=
      fun w hw B hB ↦ setDegree_congr fun z hz ↦ wqhSwitch_adj_of_mem_S_mem_S hw (hB hz)
    have hC₁S : P.C₁ ⊆ P.S := fun _ h ↦ P.mem_S.mpr (Or.inl h)
    have hC₂S : P.C₂ ⊆ P.S := fun _ h ↦ P.mem_S.mpr (Or.inr h)
    rw [hS u (hC₁S hu) P.C₁ hC₁S, hS u (hC₁S hu) P.C₂ hC₂S,
      hS v (hC₂S hv) P.C₂ hC₂S, hS v (hC₂S hv) P.C₁ hC₁S]
    exact hG.deg_diff_eq hu hv
  · intro x hx; rw [WQHPartition.swapD₁D₂_C₁] at hx; ext z
    simp only [WQHPartition.swapD₁D₂_D₁, WQHPartition.swapD₁D₂_D₂, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, Finset.mem_union]
    exact ⟨fun ⟨hadj, h⟩ ↦ h.elim id fun hz₁ ↦ (wqhSwitch_adj_of_mem_C₁_mem_D₁ hx hz₁ hadj).elim,
      fun hz₂ ↦ ⟨wqhSwitch_adj_of_mem_C₁_mem_D₂ hx hz₂, Or.inl hz₂⟩⟩
  · intro y hy; rw [WQHPartition.swapD₁D₂_C₂] at hy; ext z
    simp only [WQHPartition.swapD₁D₂_D₁, WQHPartition.swapD₁D₂_D₂, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, Finset.mem_union]
    exact ⟨fun ⟨hadj, h⟩ ↦ h.elim (fun hz₂ ↦ (wqhSwitch_adj_of_mem_C₂_mem_D₂ hy hz₂ hadj).elim) id,
      fun hz₁ ↦ ⟨wqhSwitch_adj_of_mem_C₂_mem_D₁ hy hz₁, Or.inr hz₁⟩⟩
  · intro w hw; rw [WQHPartition.swapD₁D₂_D₃] at hw
    simp only [WQHPartition.swapD₁D₂_C₁, WQHPartition.swapD₁D₂_C₂]
    rw [setDegree_congr (fun _ _ ↦ wqhSwitch_adj_of_mem_D₃_left hw),
      setDegree_congr (fun _ _ ↦ wqhSwitch_adj_of_mem_D₃_left hw)]
    exact hG.setDegree_D₃_eq hw

/-- Switching a WQH-type graph twice via `P` and `P.swapD₁D₂` recovers `G`. -/
lemma IsWQHType.wqhSwitch_swapD₁D₂ {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) :
    Papers.arxiv_2606_13510.wqhSwitch
      (Papers.arxiv_2606_13510.wqhSwitch G P) P.swapD₁D₂ = G := by
  have hdir : ∀ u ∈ P.S, ∀ v ∈ P.D₁ ∪ P.D₂,
      (Papers.arxiv_2606_13510.wqhSwitch
        (Papers.arxiv_2606_13510.wqhSwitch G P) P.swapD₁D₂).Adj u v ↔ G.Adj u v := by
    intro u hu v hv
    rcases P.mem_S.mp hu with hu₁ | hu₂ <;> rcases Finset.mem_union.mp hv with hv₁ | hv₂
    · exact iff_of_true (wqhSwitch_adj_of_mem_C₁_mem_D₂ (P := P.swapD₁D₂) hu₁ hv₁)
        (hG.adj_of_mem_C₁_mem_D₁ hu₁ hv₁)
    · exact iff_of_false (wqhSwitch_adj_of_mem_C₁_mem_D₁ (P := P.swapD₁D₂) hu₁ hv₂)
        (hG.not_adj_of_mem_C₁_mem_D₂ hu₁ hv₂)
    · exact iff_of_false (wqhSwitch_adj_of_mem_C₂_mem_D₂ (P := P.swapD₁D₂) hu₂ hv₁)
        (hG.not_adj_of_mem_C₂_mem_D₁ hu₂ hv₁)
    · exact iff_of_true (wqhSwitch_adj_of_mem_C₂_mem_D₁ (P := P.swapD₁D₂) hu₂ hv₂)
        (hG.adj_of_mem_C₂_mem_D₂ hu₂ hv₂)
  ext u v
  by_cases hcut : (u ∈ P.S ∧ v ∈ P.D₁ ∪ P.D₂) ∨ (v ∈ P.S ∧ u ∈ P.D₁ ∪ P.D₂)
  · rcases hcut with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact hdir u hu v hv
    · rw [(Papers.arxiv_2606_13510.wqhSwitch _ _).adj_comm, G.adj_comm]; exact hdir v hv u hu
  · have hcut' : ¬ ((u ∈ P.swapD₁D₂.S ∧ v ∈ P.swapD₁D₂.D₁ ∪ P.swapD₁D₂.D₂) ∨
        (v ∈ P.swapD₁D₂.S ∧ u ∈ P.swapD₁D₂.D₁ ∪ P.swapD₁D₂.D₂)) := by
      simpa [Finset.union_comm P.D₂ P.D₁] using hcut
    exact (wqhSwitch_adj_of_not_cut hcut').trans (wqhSwitch_adj_of_not_cut hcut)

/-- The Wang-Qiu-Hu orthogonal switching matrix $Q$ associated with `P`. -/
noncomputable def wqhMatrix (P : WQHPartition V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    if u ∈ P.C₁ ∧ v ∈ P.C₁ then (if u = v then 1 else 0) - 1 / (P.C₁.card : ℝ)
    else if (u ∈ P.C₁ ∧ v ∈ P.C₂) ∨ (u ∈ P.C₂ ∧ v ∈ P.C₁) then 1 / (P.C₁.card : ℝ)
    else if u ∈ P.C₂ ∧ v ∈ P.C₂ then (if u = v then 1 else 0) - 1 / (P.C₁.card : ℝ)
    else if u = v then 1 else 0

lemma wqhMatrix_def (P : WQHPartition V) :
    wqhMatrix P = Matrix.of fun u v ↦
      if u ∈ P.C₁ ∧ v ∈ P.C₁ then (if u = v then 1 else 0) - 1 / (P.C₁.card : ℝ)
      else if (u ∈ P.C₁ ∧ v ∈ P.C₂) ∨ (u ∈ P.C₂ ∧ v ∈ P.C₁) then 1 / (P.C₁.card : ℝ)
      else if u ∈ P.C₂ ∧ v ∈ P.C₂ then (if u = v then 1 else 0) - 1 / (P.C₁.card : ℝ)
      else if u = v then 1 else 0 := by rfl

@[simp] lemma wqhMatrix_apply_of_mem_C₁_mem_C₁ (P : WQHPartition V) {u v : V}
    (hu : u ∈ P.C₁) (hv : v ∈ P.C₁) :
    wqhMatrix P u v = (if u = v then 1 else 0) - 1 / (P.C₁.card : ℝ) := by simp [wqhMatrix, hu, hv]

@[simp] lemma wqhMatrix_apply_of_mem_C₁_mem_C₂ (P : WQHPartition V) {u v : V}
    (hu : u ∈ P.C₁) (hv : v ∈ P.C₂) : wqhMatrix P u v = 1 / (P.C₁.card : ℝ) := by
  simp [wqhMatrix, hu, hv, Finset.disjoint_right.mp P.disj_C₁_C₂ hv]

@[simp] lemma wqhMatrix_apply_of_mem_C₂_mem_C₁ (P : WQHPartition V) {u v : V}
    (hu : u ∈ P.C₂) (hv : v ∈ P.C₁) : wqhMatrix P u v = 1 / (P.C₁.card : ℝ) := by
  simp [wqhMatrix, hu, hv, Finset.disjoint_right.mp P.disj_C₁_C₂ hu]

@[simp] lemma wqhMatrix_apply_of_mem_C₂_mem_C₂ (P : WQHPartition V) {u v : V}
    (hu : u ∈ P.C₂) (hv : v ∈ P.C₂) :
    wqhMatrix P u v = (if u = v then 1 else 0) - 1 / (P.C₁.card : ℝ) := by
  simp [wqhMatrix, hu, hv, Finset.disjoint_right.mp P.disj_C₁_C₂ hu,
    Finset.disjoint_right.mp P.disj_C₁_C₂ hv]

@[simp] lemma wqhMatrix_apply_of_mem_Y_left (P : WQHPartition V) {u : V} (hu : u ∈ P.Y) (v : V) :
    wqhMatrix P u v = if u = v then 1 else 0 := by
  have huS : u ∉ P.S := P.notMem_S_iff_mem_Y.mpr hu
  have h₁ : u ∉ P.C₁ := fun h ↦ huS (P.mem_S.mpr (Or.inl h))
  have h₂ : u ∉ P.C₂ := fun h ↦ huS (P.mem_S.mpr (Or.inr h))
  simp [wqhMatrix, h₁, h₂]

@[simp] lemma wqhMatrix_apply_of_mem_Y_right (P : WQHPartition V) (u : V) {v : V} (hv : v ∈ P.Y) :
    wqhMatrix P u v = if u = v then 1 else 0 := by
  have hvS : v ∉ P.S := P.notMem_S_iff_mem_Y.mpr hv
  have h₁ : v ∉ P.C₁ := fun h ↦ hvS (P.mem_S.mpr (Or.inl h))
  have h₂ : v ∉ P.C₂ := fun h ↦ hvS (P.mem_S.mpr (Or.inr h))
  simp [wqhMatrix, h₁, h₂]

private def wqhSign (P : WQHPartition V) (x : V) : ℝ :=
  if x ∈ P.C₁ then 1 else if x ∈ P.C₂ then -1 else 0
private def wqhExtSign (P : WQHPartition V) (x : V) : ℝ :=
  if x ∈ P.D₁ then 1 else if x ∈ P.D₂ then -1 else 0

private lemma wqhSign_eq_sub (P : WQHPartition V) (x : V) :
    wqhSign P x = (if x ∈ P.C₁ then 1 else 0) - (if x ∈ P.C₂ then 1 else 0) := by
  by_cases hx₁ : x ∈ P.C₁
  · have hx₂ : x ∉ P.C₂ := Finset.disjoint_left.mp P.disj_C₁_C₂ hx₁
    simp [wqhSign, hx₁, hx₂]
  · by_cases hx₂ : x ∈ P.C₂ <;> simp [wqhSign, hx₁, hx₂]
private lemma wqhSign_of_mem_C₁ (P : WQHPartition V) {x : V} (hx : x ∈ P.C₁) :
    wqhSign P x = 1 := by simp [wqhSign, hx]
private lemma wqhSign_of_mem_C₂ (P : WQHPartition V) {x : V} (hx : x ∈ P.C₂) :
    wqhSign P x = -1 := by
  have hx₁ : x ∉ P.C₁ := Finset.disjoint_right.mp P.disj_C₁_C₂ hx
  simp [wqhSign, hx, hx₁]
private lemma wqhSign_of_mem_Y (P : WQHPartition V) {x : V} (hx : x ∈ P.Y) :
    wqhSign P x = 0 := by
  have hxS : x ∉ P.S := P.notMem_S_iff_mem_Y.mpr hx
  have h₁ : x ∉ P.C₁ := fun h ↦ hxS (P.mem_S.mpr (Or.inl h))
  have h₂ : x ∉ P.C₂ := fun h ↦ hxS (P.mem_S.mpr (Or.inr h))
  simp [wqhSign, h₁, h₂]
private lemma wqhExtSign_of_notMem (P : WQHPartition V) {x : V} (hx : x ∉ P.D₁ ∪ P.D₂) :
    wqhExtSign P x = 0 := by
  have h₁ : x ∉ P.D₁ := fun h ↦ hx (Finset.mem_union_left _ h)
  have h₂ : x ∉ P.D₂ := fun h ↦ hx (Finset.mem_union_right _ h)
  simp [wqhExtSign, h₁, h₂]
private lemma wqhExtSign_of_mem_S (P : WQHPartition V) {x : V} (hx : x ∈ P.S) :
    wqhExtSign P x = 0 :=
  wqhExtSign_of_notMem P (Finset.disjoint_left.mp P.disj_S_D₁_union_D₂ hx)
private lemma wqhExtSign_of_mem_D₁ (P : WQHPartition V) {x : V} (hx : x ∈ P.D₁) :
    wqhExtSign P x = 1 := by simp [wqhExtSign, hx]
private lemma wqhExtSign_of_mem_D₂ (P : WQHPartition V) {x : V} (hx : x ∈ P.D₂) :
    wqhExtSign P x = -1 := by
  have hx₁ : x ∉ P.D₁ := Finset.disjoint_right.mp P.disj_D₁_D₂ hx
  simp [wqhExtSign, hx, hx₁]
private lemma wqhExtSign_of_mem_D₃ (P : WQHPartition V) {x : V} (hx : x ∈ P.D₃) :
    wqhExtSign P x = 0 :=
  wqhExtSign_of_notMem P fun h ↦ (Finset.mem_union.mp h).elim
    (fun h₁ ↦ Finset.disjoint_left.mp P.disj_D₁_D₃ h₁ hx)
    (fun h₂ ↦ Finset.disjoint_left.mp P.disj_D₂_D₃ h₂ hx)

private lemma wqhMatrix_apply_eq_sub_wqhSign (P : WQHPartition V) (u v : V) :
    wqhMatrix P u v =
      (if u = v then 1 else 0) - 1 / (P.C₁.card : ℝ) * wqhSign P u * wqhSign P v := by
  rcases P.mem_S_or_mem_Y u with huS | huY
  · rcases P.mem_S_or_mem_Y v with hvS | hvY
    · rcases P.mem_S.mp huS with hu₁ | hu₂ <;> rcases P.mem_S.mp hvS with hv₁ | hv₂
      · simp [wqhMatrix_apply_of_mem_C₁_mem_C₁ P hu₁ hv₁, wqhSign_of_mem_C₁ P hu₁,
          wqhSign_of_mem_C₁ P hv₁]
      · have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp P.disj_C₁_C₂ hu₁ (h ▸ hv₂)
        simp [wqhMatrix_apply_of_mem_C₁_mem_C₂ P hu₁ hv₂, wqhSign_of_mem_C₁ P hu₁,
          wqhSign_of_mem_C₂ P hv₂, huv]
      · have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp P.disj_C₁_C₂ hv₁ (h.symm ▸ hu₂)
        simp [wqhMatrix_apply_of_mem_C₂_mem_C₁ P hu₂ hv₁, wqhSign_of_mem_C₂ P hu₂,
          wqhSign_of_mem_C₁ P hv₁, huv]
      · simp [wqhMatrix_apply_of_mem_C₂_mem_C₂ P hu₂ hv₂, wqhSign_of_mem_C₂ P hu₂,
          wqhSign_of_mem_C₂ P hv₂]
    · simp [wqhMatrix_apply_of_mem_Y_right P u hvY, wqhSign_of_mem_Y P hvY]
  · simp [wqhMatrix_apply_of_mem_Y_left P huY v, wqhSign_of_mem_Y P huY]

private lemma sum_wqhSign (P : WQHPartition V) :
    ∑ x : V, wqhSign P x = (P.C₁.card : ℝ) - (P.C₂.card : ℝ) := by
  simp_rw [wqhSign_eq_sub, Finset.sum_sub_distrib]; simp

private lemma sum_wqhSign_sq (P : WQHPartition V) :
    ∑ x : V, wqhSign P x * wqhSign P x = (P.C₁.card : ℝ) + (P.C₂.card : ℝ) := by
  have hsq : ∀ x : V, wqhSign P x * wqhSign P x =
      (if x ∈ P.C₁ then 1 else 0) + (if x ∈ P.C₂ then 1 else 0) := fun x ↦ by
    rcases P.mem_S_or_mem_Y x with hxS | hxY
    · rcases P.mem_S.mp hxS with hx₁ | hx₂
      · have hx₂ : x ∉ P.C₂ := Finset.disjoint_left.mp P.disj_C₁_C₂ hx₁
        simp [wqhSign_of_mem_C₁ P hx₁, hx₁, hx₂]
      · have hx₁ : x ∉ P.C₁ := Finset.disjoint_right.mp P.disj_C₁_C₂ hx₂
        simp [wqhSign_of_mem_C₂ P hx₂, hx₁, hx₂]
    · have hxS : x ∉ P.S := P.notMem_S_iff_mem_Y.mpr hxY
      have h₁ : x ∉ P.C₁ := fun h ↦ hxS (P.mem_S.mpr (Or.inl h))
      have h₂ : x ∉ P.C₂ := fun h ↦ hxS (P.mem_S.mpr (Or.inr h))
      simp [wqhSign_of_mem_Y P hxY, h₁, h₂]
  simp_rw [hsq, Finset.sum_add_distrib]; simp

private lemma sum_wqhSign_mul_wqhExtSign (P : WQHPartition V) :
    ∑ x : V, wqhSign P x * wqhExtSign P x = 0 :=
  Finset.sum_eq_zero fun x _ ↦ (P.mem_S_or_mem_Y x).elim
    (fun hxS ↦ by simp [wqhExtSign_of_mem_S P hxS]) (fun hxY ↦ by simp [wqhSign_of_mem_Y P hxY])

@[simp] lemma transpose_wqhMatrix (P : WQHPartition V) : (wqhMatrix P)ᵀ = wqhMatrix P := by
  ext u v
  rw [Matrix.transpose_apply, wqhMatrix_apply_eq_sub_wqhSign, wqhMatrix_apply_eq_sub_wqhSign]
  by_cases huv : u = v
  · subst huv; ring
  · simp only [huv, Ne.symm huv, ↓reduceIte]; ring

/-- The WQH matrix `wqhMatrix P` is symmetric. -/
lemma isSymm_wqhMatrix (P : WQHPartition V) : (wqhMatrix P).IsSymm := transpose_wqhMatrix P

/-- When `|C₁| = |C₂|`, `wqhMatrix P` is an involution ($Q^2 = I$). -/
@[simp] lemma wqhMatrix_mul_self {P : WQHPartition V} (h : P.C₁.card = P.C₂.card) :
    wqhMatrix P * wqhMatrix P = 1 := by
  ext u v; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hq : P.C₁.card = 0
  · have hone : ∀ x y : V, wqhMatrix P x y = if x = y then 1 else 0 := fun x y ↦ by
      rw [wqhMatrix_apply_eq_sub_wqhSign, hq]; simp
    simp_rw [hone]; simp [eq_comm]
  · have hqR : (P.C₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have hterm : ∀ z : V, wqhMatrix P u z * wqhMatrix P z v =
        (if u = z then 1 else 0) * (if z = v then 1 else 0) -
        (if u = z then 1 / (P.C₁.card : ℝ) * wqhSign P z * wqhSign P v else 0) -
        (if z = v then 1 / (P.C₁.card : ℝ) * wqhSign P u * wqhSign P z else 0) +
        (1 / (P.C₁.card : ℝ)) ^ 2 * wqhSign P u * wqhSign P v *
          (wqhSign P z * wqhSign P z) := fun z ↦ by
      rw [wqhMatrix_apply_eq_sub_wqhSign P u z, wqhMatrix_apply_eq_sub_wqhSign P z v]
      by_cases huz : u = z
      · subst huz; by_cases hzv : u = v
        · subst hzv; simp only [↓reduceIte]; ring
        · simp only [hzv, ↓reduceIte]; ring
      · by_cases hzv : z = v
        · subst hzv; simp only [huz, ↓reduceIte]; ring
        · simp only [huz, hzv, ↓reduceIte]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_wqhSign_sq, ← h]
    have diag : ∑ x : V, (if u = x then (1 : ℝ) else 0) * (if x = v then 1 else 0) =
        if u = v then 1 else 0 := by
      by_cases huv : u = v
      · subst huv; simp
      · simp [huv]
    rw [diag]; simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp; ring

/-- Each row of `wqhMatrix P` sums to `1` when `|C₁| = |C₂|` ($Q \mathbf{1} = \mathbf{1}$). -/
lemma wqhMatrix_mulVec_ones {P : WQHPartition V} (h : P.C₁.card = P.C₂.card) :
    wqhMatrix P *ᵥ 1 = 1 := by
  ext u; rw [Matrix.mulVec, dotProduct]
  simp only [Pi.one_apply, mul_one, wqhMatrix_apply_eq_sub_wqhSign, Finset.sum_sub_distrib]
  have hpull : ∑ v : V, (P.C₁.card : ℝ)⁻¹ * wqhSign P u * wqhSign P v =
      (P.C₁.card : ℝ)⁻¹ * wqhSign P u * ∑ v : V, wqhSign P v := by rw [← Finset.mul_sum]
  simp only [one_div]; rw [hpull, sum_wqhSign, h, sub_self, mul_zero, sub_zero]; simp

/-- Conjugating the all-ones matrix $J$ by `wqhMatrix P` leaves $J$ invariant ($Q J Q = J$). -/
lemma wqhMatrix_conj_allOnes {P : WQHPartition V} (h : P.C₁.card = P.C₂.card) :
    wqhMatrix P * AssociationScheme.allOnes V ℝ * wqhMatrix P =
      AssociationScheme.allOnes V ℝ := by
  ext u v
  have hrow : ∀ x : V, ∑ y : V, wqhMatrix P x y = 1 := fun x ↦ by
    simpa [Matrix.mulVec, dotProduct] using congr_fun (wqhMatrix_mulVec_ones h) x
  rw [Matrix.mul_apply, AssociationScheme.allOnes_apply]
  have hinner : ∀ z : V, (wqhMatrix P * AssociationScheme.allOnes V ℝ) u z = 1 := fun _ ↦ by
    simpa [Matrix.mul_apply] using hrow u
  simp_rw [hinner, one_mul]
  have hcol : ∑ z : V, wqhMatrix P z v = ∑ z : V, wqhMatrix P v z :=
    Finset.sum_congr rfl fun z _ ↦ by
      simpa using congr_fun (congr_fun (transpose_wqhMatrix P) v) z
  rw [hcol, hrow v]

/-- Standard basis vectors indexed by external vertices `y ∈ P.Y` are fixed by `wqhMatrix P`
($Q e_y = e_y$). -/
lemma wqhMatrix_mulVec_single_of_mem_Y {P : WQHPartition V} {y : V} (hy : y ∈ P.Y) :
    wqhMatrix P *ᵥ Pi.single y 1 = Pi.single y 1 := by
  ext u; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single y]
  · rw [wqhMatrix_apply_of_mem_Y_right P u hy, Pi.single_eq_same, mul_one]
    by_cases huy : u = y
    · subst huy; simp
    · simp [huy]
  · exact fun _ _ hzy ↦ by simp [Pi.single_eq_of_ne hzy]
  · exact fun habs ↦ (habs (Finset.mem_univ y)).elim

private lemma sum_adjMatrix_mul_wqhSign (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : WQHPartition V) (x : V) :
    ∑ z : V, G.adjMatrix ℝ x z * wqhSign P z =
      (setDegree G P.C₁ x : ℝ) - (setDegree G P.C₂ x : ℝ) := by
  have hsum : ∀ U : Finset V,
      ∑ z : V, G.adjMatrix ℝ x z * (if z ∈ U then (1 : ℝ) else 0) = (setDegree G U x : ℝ) :=
    fun U ↦ by
      rw [setDegree_eq_card_filter]
      have hterm : ∀ z : V, G.adjMatrix ℝ x z * (if z ∈ U then (1 : ℝ) else 0) =
          if z ∈ U.filter (G.Adj x) then 1 else 0 := fun z ↦ by
        simp only [SimpleGraph.adjMatrix_apply, Finset.mem_filter]
        by_cases hz : z ∈ U <;> by_cases hadj : G.Adj x z <;> simp [hz, hadj]
      simp_rw [hterm]; simp only [Finset.mem_filter, Finset.sum_boole, Nat.cast_inj]
      congr 1; ext z; simp
  simp_rw [wqhSign_eq_sub, mul_sub, Finset.sum_sub_distrib]; rw [hsum P.C₁, hsum P.C₂]
private lemma setDegree_C₁_of_mem_D₁ {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) {z : V} (hz : z ∈ P.D₁) :
    setDegree G P.C₁ z = P.C₁.card :=
  (setDegree_eq_card_iff G P.C₁ z).mpr fun _ hx ↦ (hG.adj_of_mem_C₁_mem_D₁ hx hz).symm
private lemma setDegree_C₂_of_mem_D₁ {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) {z : V} (hz : z ∈ P.D₁) :
    setDegree G P.C₂ z = 0 :=
  (setDegree_eq_zero_iff G P.C₂ z).mpr fun _ hy h ↦ hG.not_adj_of_mem_C₂_mem_D₁ hy hz h.symm
private lemma setDegree_C₁_of_mem_D₂ {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) {z : V} (hz : z ∈ P.D₂) :
    setDegree G P.C₁ z = 0 :=
  (setDegree_eq_zero_iff G P.C₁ z).mpr fun _ hx h ↦ hG.not_adj_of_mem_C₁_mem_D₂ hx hz h.symm
private lemma setDegree_C₂_of_mem_D₂ {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) {z : V} (hz : z ∈ P.D₂) :
    setDegree G P.C₂ z = P.C₂.card :=
  (setDegree_eq_card_iff G P.C₂ z).mpr fun _ hy ↦ (hG.adj_of_mem_C₂_mem_D₂ hy hz).symm
private lemma adjMatrix_wqhSwitch_apply_eq_sub {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) (u v : V) :
    (wqhSwitch G P).adjMatrix ℝ u v =
      G.adjMatrix ℝ u v - wqhSign P u * wqhExtSign P v - wqhExtSign P u * wqhSign P v := by
  have hdir : ∀ x ∈ P.S, ∀ y ∈ P.D₁ ∪ P.D₂,
      (wqhSwitch G P).adjMatrix ℝ x y =
        G.adjMatrix ℝ x y - wqhSign P x * wqhExtSign P y - wqhExtSign P x * wqhSign P y := by
    intro x hx y hy
    rw [wqhExtSign_of_mem_S P hx,
      wqhSign_of_mem_Y P (P.mem_Y.mpr ((Finset.mem_union.mp hy).imp id Or.inl)),
      zero_mul, sub_zero]
    rcases P.mem_S.mp hx with hx₁ | hx₂ <;> rcases Finset.mem_union.mp hy with hy₁ | hy₂
    · simp [SimpleGraph.adjMatrix_apply, wqhSwitch_adj_of_mem_C₁_mem_D₁ hx₁ hy₁,
        hG.adj_of_mem_C₁_mem_D₁ hx₁ hy₁, wqhSign_of_mem_C₁ P hx₁, wqhExtSign_of_mem_D₁ P hy₁]
    · simp [SimpleGraph.adjMatrix_apply, wqhSwitch_adj_of_mem_C₁_mem_D₂ hx₁ hy₂,
        hG.not_adj_of_mem_C₁_mem_D₂ hx₁ hy₂, wqhSign_of_mem_C₁ P hx₁, wqhExtSign_of_mem_D₂ P hy₂]
    · simp [SimpleGraph.adjMatrix_apply, wqhSwitch_adj_of_mem_C₂_mem_D₁ hx₂ hy₁,
        hG.not_adj_of_mem_C₂_mem_D₁ hx₂ hy₁, wqhSign_of_mem_C₂ P hx₂, wqhExtSign_of_mem_D₁ P hy₁]
    · simp [SimpleGraph.adjMatrix_apply, wqhSwitch_adj_of_mem_C₂_mem_D₂ hx₂ hy₂,
        hG.adj_of_mem_C₂_mem_D₂ hx₂ hy₂, wqhSign_of_mem_C₂ P hx₂, wqhExtSign_of_mem_D₂ P hy₂]
  by_cases hcut : (u ∈ P.S ∧ v ∈ P.D₁ ∪ P.D₂) ∨ (v ∈ P.S ∧ u ∈ P.D₁ ∪ P.D₂)
  · rcases hcut with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact hdir u hu v hv
    · have hsym' : (wqhSwitch G P).adjMatrix ℝ u v = (wqhSwitch G P).adjMatrix ℝ v u := by
        simp [SimpleGraph.adjMatrix_apply, (wqhSwitch G P).adj_comm]
      have hsym : G.adjMatrix ℝ u v = G.adjMatrix ℝ v u := by
        simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
      rw [hsym', hdir v hv u hu, hsym]; ring
  · have hadj := wqhSwitch_adj_of_not_cut (G := G) hcut
    have h₁ : wqhSign P u * wqhExtSign P v = 0 := by
      by_cases hu : u ∈ P.S
      · rw [wqhExtSign_of_notMem P (fun hv ↦ hcut (Or.inl ⟨hu, hv⟩)), mul_zero]
      · rw [wqhSign_of_mem_Y P (P.notMem_S_iff_mem_Y.mp hu), zero_mul]
    have h₂ : wqhExtSign P u * wqhSign P v = 0 := by
      by_cases hv : v ∈ P.S
      · rw [wqhExtSign_of_notMem P (fun hu ↦ hcut (Or.inr ⟨hv, hu⟩)), zero_mul]
      · rw [wqhSign_of_mem_Y P (P.notMem_S_iff_mem_Y.mp hv), mul_zero]
    simp [SimpleGraph.adjMatrix_apply, hadj, h₁, h₂]

/-- Matrix form of WQH-switching: for a WQH-type graph `G`, the real adjacency matrix of
`wqhSwitch G P` equals $Q A_G Q$. -/
theorem IsWQHType.adjMatrix_wqhSwitch {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) :
    (Papers.arxiv_2606_13510.wqhSwitch G P).adjMatrix ℝ =
      wqhMatrix P * G.adjMatrix ℝ * wqhMatrix P := by
  by_cases hq : P.C₁.card = 0
  · have hC₁ : P.C₁ = ∅ := Finset.card_eq_zero.mp hq
    have hC₂ : P.C₂ = ∅ := Finset.card_eq_zero.mp (hG.card_C₁_eq_card_C₂.symm.trans hq)
    have hQ : wqhMatrix P = 1 := by
      ext u v; rw [wqhMatrix_apply_eq_sub_wqhSign, hq, Matrix.one_apply]; simp
    rw [hQ, one_mul, mul_one]; ext u v
    have huY : u ∈ P.Y := P.notMem_S_iff_mem_Y.mp (by simp [WQHPartition.S, hC₁, hC₂])
    have hvY : v ∈ P.Y := P.notMem_S_iff_mem_Y.mp (by simp [WQHPartition.S, hC₁, hC₂])
    simp [SimpleGraph.adjMatrix_apply, wqhSwitch_adj_of_mem_Y_mem_Y huY hvY]
  · obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hq)
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (hG.card_C₁_eq_card_C₂ ▸ Nat.pos_of_ne_zero hq)
    have hqR : (P.C₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    let c : ℝ := (setDegree G P.C₁ u₀ : ℝ) - (setDegree G P.C₂ u₀ : ℝ)
    have hAdelta : ∀ x : V, ∑ z : V, G.adjMatrix ℝ x z * wqhSign P z =
        c * wqhSign P x + (P.C₁.card : ℝ) * wqhExtSign P x := fun x ↦ by
      rw [sum_adjMatrix_mul_wqhSign]
      rcases P.mem_parts x with hx | hx | hx | hx | hx
      · have h₁ : (setDegree G P.C₁ x : ℝ) - (setDegree G P.C₂ x : ℝ) =
            (setDegree G P.C₂ v₀ : ℝ) - (setDegree G P.C₁ v₀ : ℝ) := by
          exact_mod_cast hG.deg_diff_eq hx hv₀
        have h₀ : (setDegree G P.C₁ u₀ : ℝ) - (setDegree G P.C₂ u₀ : ℝ) =
            (setDegree G P.C₂ v₀ : ℝ) - (setDegree G P.C₁ v₀ : ℝ) := by
          exact_mod_cast hG.deg_diff_eq hu₀ hv₀
        rw [wqhSign_of_mem_C₁ P hx, wqhExtSign_of_mem_S P (P.mem_S.mpr (Or.inl hx))]
        dsimp [c]; linarith
      · have h₁ : (setDegree G P.C₁ u₀ : ℝ) - (setDegree G P.C₂ u₀ : ℝ) =
            (setDegree G P.C₂ x : ℝ) - (setDegree G P.C₁ x : ℝ) := by
          exact_mod_cast hG.deg_diff_eq hu₀ hx
        rw [wqhSign_of_mem_C₂ P hx, wqhExtSign_of_mem_S P (P.mem_S.mpr (Or.inr hx))]
        dsimp [c]; linarith
      · rw [setDegree_C₁_of_mem_D₁ hG hx, setDegree_C₂_of_mem_D₁ hG hx,
          wqhSign_of_mem_Y P (P.mem_Y.mpr (Or.inl hx)), wqhExtSign_of_mem_D₁ P hx]; simp
      · rw [setDegree_C₁_of_mem_D₂ hG hx, setDegree_C₂_of_mem_D₂ hG hx, ← hG.card_C₁_eq_card_C₂,
          wqhSign_of_mem_Y P (P.mem_Y.mpr (Or.inr (Or.inl hx))), wqhExtSign_of_mem_D₂ P hx]; simp
      · rw [hG.setDegree_D₃_eq hx,
          wqhSign_of_mem_Y P (P.mem_Y.mpr (Or.inr (Or.inr hx))), wqhExtSign_of_mem_D₃ P hx]; simp
    have hQA : ∀ u z : V, (wqhMatrix P * G.adjMatrix ℝ) u z =
        G.adjMatrix ℝ u z - 1 / (P.C₁.card : ℝ) * wqhSign P u *
          (c * wqhSign P z + (P.C₁.card : ℝ) * wqhExtSign P z) := fun u z ↦ by
      rw [Matrix.mul_apply]
      have hterm : ∀ x : V, wqhMatrix P u x * G.adjMatrix ℝ x z =
          (if u = x then G.adjMatrix ℝ x z else 0) -
          (1 / (P.C₁.card : ℝ) * wqhSign P u) * (G.adjMatrix ℝ z x * wqhSign P x) := fun x ↦ by
        rw [wqhMatrix_apply_eq_sub_wqhSign P u x]
        by_cases hadj : G.Adj x z
        · have hsym : G.Adj z x := hadj.symm
          by_cases hux : u = x <;> simp [SimpleGraph.adjMatrix_apply, hadj, hsym, hux]
        · have hsym : ¬ G.Adj z x := fun h ↦ hadj h.symm
          by_cases hux : u = x <;> simp [SimpleGraph.adjMatrix_apply, hadj, hsym, hux]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hAdelta z]; simp [mul_assoc]
    ext u v; rw [adjMatrix_wqhSwitch_apply_eq_sub hG u v, Matrix.mul_apply]
    have hterm₂ : ∀ z : V, (wqhMatrix P * G.adjMatrix ℝ) u z * wqhMatrix P z v =
        (if z = v then (wqhMatrix P * G.adjMatrix ℝ) u z else 0) -
        (1 / (P.C₁.card : ℝ) * wqhSign P v) * (G.adjMatrix ℝ u z * wqhSign P z) +
        ((1 / (P.C₁.card : ℝ)) ^ 2 * c * wqhSign P u * wqhSign P v) *
          (wqhSign P z * wqhSign P z) +
        (1 / (P.C₁.card : ℝ) * wqhSign P u * wqhSign P v) *
          (wqhSign P z * wqhExtSign P z) := fun z ↦ by
      by_cases hzv : z = v
      · subst hzv; simp only [↓reduceIte]; rw [hQA u z, wqhMatrix_apply_eq_sub_wqhSign P z z]
        simp only [↓reduceIte]; field_simp; ring
      · simp only [hzv, ↓reduceIte]; rw [hQA u z, wqhMatrix_apply_eq_sub_wqhSign P z v]
        simp only [hzv, ↓reduceIte]; field_simp; ring
    simp_rw [hterm₂, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hAdelta u, sum_wqhSign_sq, sum_wqhSign_mul_wqhExtSign, ← hG.card_C₁_eq_card_C₂]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hQA u v]; field_simp; ring

/-! ### 5. Cospectrality of WQH-Switched Graphs -/

/-- WQH-switching preserves the real adjacency characteristic polynomial. -/
theorem IsWQHType.charpoly_adjMatrix_wqhSwitch {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) :
    ((Papers.arxiv_2606_13510.wqhSwitch G P).adjMatrix ℝ).charpoly =
      (G.adjMatrix ℝ).charpoly := by
  rw [hG.adjMatrix_wqhSwitch, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    wqhMatrix_mul_self hG.card_C₁_eq_card_C₂, one_mul]

/-- Every WQH-type graph `G` is cospectral with its WQH-switched graph `wqhSwitch G P`. -/
theorem IsWQHType.areCospectral_wqhSwitch {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) :
    G.AreCospectral (Papers.arxiv_2606_13510.wqhSwitch G P) := by
  rw [SimpleGraph.areCospectral_def, hG.charpoly_adjMatrix_wqhSwitch]

/-! ### 6. External Common-Neighbour Test under $|D_1| = |D_2|$ -/

private lemma degree_eq_sum_parts (X : SimpleGraph V) [DecidableRel X.Adj]
    (P : WQHPartition V) (v : V) :
    X.degree v = setDegree X P.C₁ v + setDegree X P.C₂ v + setDegree X P.D₁ v +
      setDegree X P.D₂ v + setDegree X P.D₃ v := by
  rw [← setDegree_univ, ← P.S_union_Y, setDegree_union_of_disjoint P.disj_S_Y,
    WQHPartition.S, setDegree_union_of_disjoint P.disj_C₁_C₂, WQHPartition.Y,
    setDegree_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨P.disj_D₁_D₃, P.disj_D₂_D₃⟩),
    setDegree_union_of_disjoint P.disj_D₁_D₂]; omega

/-- WQH-switching preserves the degree of every external vertex `v ∈ P.Y`. -/
lemma IsWQHType.degree_wqhSwitch_eq_of_mem_Y {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) {v : V} (hv : v ∈ P.Y) :
    (Papers.arxiv_2606_13510.wqhSwitch G P).degree v = G.degree v := by
  let G' := Papers.arxiv_2606_13510.wqhSwitch G P
  have hY : ∀ U : Finset V, U ⊆ P.Y → setDegree G' U v = setDegree G U v := fun U hU ↦
    setDegree_congr fun _ hz ↦ wqhSwitch_adj_of_mem_Y_mem_Y hv (hU hz)
  rw [degree_eq_sum_parts G' P v, degree_eq_sum_parts G P v,
    hY P.D₁ (fun _ h ↦ P.mem_Y.mpr (Or.inl h)),
    hY P.D₂ (fun _ h ↦ P.mem_Y.mpr (Or.inr (Or.inl h))),
    hY P.D₃ (fun _ h ↦ P.mem_Y.mpr (Or.inr (Or.inr h)))]
  rcases P.mem_Y.mp hv with hv₁ | hv₂ | hv₃
  · rw [(setDegree_eq_zero_iff G' P.C₁ v).mpr (fun _ hx ↦ wqhSwitch_adj_of_mem_D₁_mem_C₁ hv₁ hx),
      (setDegree_eq_card_iff G' P.C₂ v).mpr (fun _ hy ↦ wqhSwitch_adj_of_mem_D₁_mem_C₂ hv₁ hy),
      setDegree_C₁_of_mem_D₁ hG hv₁, setDegree_C₂_of_mem_D₁ hG hv₁, hG.card_C₁_eq_card_C₂]; omega
  · rw [(setDegree_eq_card_iff G' P.C₁ v).mpr (fun _ hx ↦ wqhSwitch_adj_of_mem_D₂_mem_C₁ hv₂ hx),
      (setDegree_eq_zero_iff G' P.C₂ v).mpr (fun _ hy ↦ wqhSwitch_adj_of_mem_D₂_mem_C₂ hv₂ hy),
      setDegree_C₁_of_mem_D₂ hG hv₂, setDegree_C₂_of_mem_D₂ hG hv₂, hG.card_C₁_eq_card_C₂]; omega
  · rw [setDegree_congr (fun _ _ ↦ wqhSwitch_adj_of_mem_D₃_left hv₃),
      setDegree_congr (fun _ _ ↦ wqhSwitch_adj_of_mem_D₃_left hv₃)]

/-- Under `|D₁| = |D₂|`, WQH-switching preserves the degree of every vertex `v : V`. -/
lemma IsWQHType.degree_wqhSwitch_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) (hD : P.D₁.card = P.D₂.card) (v : V) :
    (Papers.arxiv_2606_13510.wqhSwitch G P).degree v = G.degree v := by
  rcases P.mem_S_or_mem_Y v with hvS | hvY
  · let G' := Papers.arxiv_2606_13510.wqhSwitch G P
    rw [degree_eq_sum_parts G' P v, degree_eq_sum_parts G P v,
      setDegree_congr (fun _ hz ↦ wqhSwitch_adj_of_mem_S_mem_S hvS (P.mem_S.mpr (Or.inl hz))),
      setDegree_congr (fun _ hz ↦ wqhSwitch_adj_of_mem_S_mem_S hvS (P.mem_S.mpr (Or.inr hz))),
      setDegree_congr (fun _ hz ↦ wqhSwitch_adj_of_mem_D₃_right hz)]
    rcases P.mem_S.mp hvS with hv₁ | hv₂
    · rw [(setDegree_eq_card_iff G P.D₁ v).mpr (fun _ hz ↦ hG.adj_of_mem_C₁_mem_D₁ hv₁ hz),
        (setDegree_eq_zero_iff G P.D₂ v).mpr (fun _ hz ↦ hG.not_adj_of_mem_C₁_mem_D₂ hv₁ hz),
        (setDegree_eq_zero_iff G' P.D₁ v).mpr (fun _ hz ↦ wqhSwitch_adj_of_mem_C₁_mem_D₁ hv₁ hz),
        (setDegree_eq_card_iff G' P.D₂ v).mpr (fun _ hz ↦ wqhSwitch_adj_of_mem_C₁_mem_D₂ hv₁ hz),
        hD]; omega
    · rw [(setDegree_eq_zero_iff G P.D₁ v).mpr (fun _ hz ↦ hG.not_adj_of_mem_C₂_mem_D₁ hv₂ hz),
        (setDegree_eq_card_iff G P.D₂ v).mpr (fun _ hz ↦ hG.adj_of_mem_C₂_mem_D₂ hv₂ hz),
        (setDegree_eq_card_iff G' P.D₁ v).mpr (fun _ hz ↦ wqhSwitch_adj_of_mem_C₂_mem_D₁ hv₂ hz),
        (setDegree_eq_zero_iff G' P.D₂ v).mpr (fun _ hz ↦ wqhSwitch_adj_of_mem_C₂_mem_D₂ hv₂ hz),
        hD]; omega
  · exact hG.degree_wqhSwitch_eq_of_mem_Y hvY

omit [Fintype V] [DecidableEq V] in
private def commonNeighborsIn (X : SimpleGraph V) [DecidableRel X.Adj]
    (U : Finset V) (x y : V) : ℕ := (U.filter fun z ↦ X.Adj x z ∧ X.Adj y z).card

omit [Fintype V] [DecidableEq V] in
private lemma commonNeighborsIn_eq_zero {X : SimpleGraph V} [DecidableRel X.Adj] {U : Finset V}
    {x y : V} (h : ∀ z ∈ U, ¬ (X.Adj x z ∧ X.Adj y z)) : commonNeighborsIn X U x y = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr h)

omit [Fintype V] [DecidableEq V] in
private lemma commonNeighborsIn_eq_card {X : SimpleGraph V} [DecidableRel X.Adj] {U : Finset V}
    {x y : V} (h : ∀ z ∈ U, X.Adj x z ∧ X.Adj y z) : commonNeighborsIn X U x y = U.card :=
  Finset.card_filter_eq_iff.mpr h

omit [Fintype V] in
private lemma commonNeighborsIn_union {X : SimpleGraph V} [DecidableRel X.Adj] {U W : Finset V}
    (h : Disjoint U W) (x y : V) :
    commonNeighborsIn X (U ∪ W) x y = commonNeighborsIn X U x y + commonNeighborsIn X W x y := by
  rw [commonNeighborsIn, Finset.filter_union,
    Finset.card_union_of_disjoint (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rfl

private lemma commonNeighborsCount_eq_sum_parts (X : SimpleGraph V) [DecidableRel X.Adj]
    (P : WQHPartition V) (x y : V) :
    commonNeighborsCount X x y =
      commonNeighborsIn X P.S x y + commonNeighborsIn X P.D₁ x y +
      commonNeighborsIn X P.D₂ x y + commonNeighborsIn X P.D₃ x y := by
  rw [commonNeighborsCount_eq_card_filter, ← commonNeighborsIn, ← P.S_union_Y,
    commonNeighborsIn_union P.disj_S_Y, WQHPartition.Y,
    commonNeighborsIn_union (Finset.disjoint_union_left.mpr ⟨P.disj_D₁_D₃, P.disj_D₂_D₃⟩),
    commonNeighborsIn_union P.disj_D₁_D₂]; omega

/-- Under `|D₁| = |D₂|`, WQH-switching preserves `commonNeighborsCount` for all `x, y ∈ P.S`. -/
lemma IsWQHType.commonNeighborsCount_wqhSwitch_eq_of_mem_S {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : WQHPartition V} (hG : IsWQHType G P)
    (hD : P.D₁.card = P.D₂.card) {x y : V} (hx : x ∈ P.S) (hy : y ∈ P.S) :
    commonNeighborsCount (Papers.arxiv_2606_13510.wqhSwitch G P) x y =
      commonNeighborsCount G x y := by
  let G' := Papers.arxiv_2606_13510.wqhSwitch G P
  rw [commonNeighborsCount_eq_sum_parts G' P x y, commonNeighborsCount_eq_sum_parts G P x y,
    show commonNeighborsIn G' P.S x y = commonNeighborsIn G P.S x y from
      congrArg Finset.card (Finset.filter_congr fun z hz ↦ by
        rw [wqhSwitch_adj_of_mem_S_mem_S hx hz, wqhSwitch_adj_of_mem_S_mem_S hy hz]),
    show commonNeighborsIn G' P.D₃ x y = commonNeighborsIn G P.D₃ x y from
      congrArg Finset.card (Finset.filter_congr fun z hz ↦ by
        rw [wqhSwitch_adj_of_mem_D₃_right hz, wqhSwitch_adj_of_mem_D₃_right hz])]
  rcases P.mem_S.mp hx with hx₁ | hx₂ <;> rcases P.mem_S.mp hy with hy₁ | hy₂
  · rw [commonNeighborsIn_eq_card (fun _ hz ↦ ⟨hG.adj_of_mem_C₁_mem_D₁ hx₁ hz,
          hG.adj_of_mem_C₁_mem_D₁ hy₁ hz⟩),
      commonNeighborsIn_eq_zero (fun _ hz h ↦ hG.not_adj_of_mem_C₁_mem_D₂ hx₁ hz h.1),
      commonNeighborsIn_eq_zero (fun _ hz h ↦ wqhSwitch_adj_of_mem_C₁_mem_D₁ hx₁ hz h.1),
      commonNeighborsIn_eq_card (fun _ hz ↦ ⟨wqhSwitch_adj_of_mem_C₁_mem_D₂ hx₁ hz,
        wqhSwitch_adj_of_mem_C₁_mem_D₂ hy₁ hz⟩), hD]; omega
  · rw [commonNeighborsIn_eq_zero (fun _ hz h ↦ hG.not_adj_of_mem_C₂_mem_D₁ hy₂ hz h.2),
      commonNeighborsIn_eq_zero (fun _ hz h ↦ hG.not_adj_of_mem_C₁_mem_D₂ hx₁ hz h.1),
      commonNeighborsIn_eq_zero (fun _ hz h ↦ wqhSwitch_adj_of_mem_C₁_mem_D₁ hx₁ hz h.1),
      commonNeighborsIn_eq_zero (fun _ hz h ↦ wqhSwitch_adj_of_mem_C₂_mem_D₂ hy₂ hz h.2)]
  · rw [commonNeighborsIn_eq_zero (fun _ hz h ↦ hG.not_adj_of_mem_C₂_mem_D₁ hx₂ hz h.1),
      commonNeighborsIn_eq_zero (fun _ hz h ↦ hG.not_adj_of_mem_C₁_mem_D₂ hy₁ hz h.2),
      commonNeighborsIn_eq_zero (fun _ hz h ↦ wqhSwitch_adj_of_mem_C₁_mem_D₁ hy₁ hz h.2),
      commonNeighborsIn_eq_zero (fun _ hz h ↦ wqhSwitch_adj_of_mem_C₂_mem_D₂ hx₂ hz h.1)]
  · rw [commonNeighborsIn_eq_zero (fun _ hz h ↦ hG.not_adj_of_mem_C₂_mem_D₁ hx₂ hz h.1),
      commonNeighborsIn_eq_card (fun _ hz ↦ ⟨hG.adj_of_mem_C₂_mem_D₂ hx₂ hz,
        hG.adj_of_mem_C₂_mem_D₂ hy₂ hz⟩),
      commonNeighborsIn_eq_card (fun _ hz ↦ ⟨wqhSwitch_adj_of_mem_C₂_mem_D₁ hx₂ hz,
        wqhSwitch_adj_of_mem_C₂_mem_D₁ hy₂ hz⟩),
      commonNeighborsIn_eq_zero (fun _ hz h ↦ wqhSwitch_adj_of_mem_C₂_mem_D₂ hx₂ hz h.1), hD]
    omega

/-- WQH-switching preserves `commonNeighborsCount` for all external pairs `x, y ∈ P.Y`. -/
lemma IsWQHType.commonNeighborsCount_wqhSwitch_eq_of_mem_Y {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : WQHPartition V} (hG : IsWQHType G P)
    {x y : V} (hx : x ∈ P.Y) (hy : y ∈ P.Y) :
    commonNeighborsCount (Papers.arxiv_2606_13510.wqhSwitch G P) x y =
      commonNeighborsCount G x y := by
  apply Nat.cast_injective (R := ℝ)
  rw [← commonNeighborsCount_eq_adjMatrix_sq_apply, ← commonNeighborsCount_eq_adjMatrix_sq_apply,
    hG.adjMatrix_wqhSwitch]
  have hsq : (wqhMatrix P * G.adjMatrix ℝ * wqhMatrix P) ^ 2 =
      wqhMatrix P * (G.adjMatrix ℝ ^ 2) * wqhMatrix P := by
    calc (wqhMatrix P * G.adjMatrix ℝ * wqhMatrix P) ^ 2
        = (wqhMatrix P * G.adjMatrix ℝ * wqhMatrix P) *
            (wqhMatrix P * G.adjMatrix ℝ * wqhMatrix P) := sq _
      _ = wqhMatrix P * G.adjMatrix ℝ * (wqhMatrix P * wqhMatrix P) *
            G.adjMatrix ℝ * wqhMatrix P := by simp [Matrix.mul_assoc]
      _ = wqhMatrix P * (G.adjMatrix ℝ ^ 2) * wqhMatrix P := by
            rw [wqhMatrix_mul_self hG.card_C₁_eq_card_C₂, sq]; simp [Matrix.mul_assoc]
  rw [hsq, Matrix.mul_apply]; simp_rw [wqhMatrix_apply_of_mem_Y_right P _ hy]
  simp [Matrix.mul_apply, wqhMatrix_apply_of_mem_Y_left P hx]

/-- Under `|D₁| = |D₂|`, the internal degree-refined common-neighbour multiset on `P.S × P.S` is
invariant under WQH-switching. -/
lemma IsWQHType.degCommonNeighborMultiset_S_wqhSwitch {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) (hD : P.D₁.card = P.D₂.card) (r : ℤ) :
    degCommonNeighborMultiset G r P.S P.S =
      degCommonNeighborMultiset (Papers.arxiv_2606_13510.wqhSwitch G P) r P.S P.S := by
  rw [degCommonNeighborMultiset_eq_commonNeighborMultiset_filter,
    degCommonNeighborMultiset_eq_commonNeighborMultiset_filter]
  have hfilt : (P.S.filter fun u ↦ (G.degree u : ℤ) = r) =
      (P.S.filter fun u ↦ ((Papers.arxiv_2606_13510.wqhSwitch G P).degree u : ℤ) = r) :=
    Finset.filter_congr fun u _ ↦ by rw [hG.degree_wqhSwitch_eq hD u]
  rw [hfilt]
  exact commonNeighborMultiset_congr fun _ hu _ hv ↦
    (hG.commonNeighborsCount_wqhSwitch_eq_of_mem_S hD (Finset.mem_filter.mp hu).1 hv).symm

/-- The internal degree-refined common-neighbour multiset on `P.Y × P.Y` is invariant under
WQH-switching. -/
lemma IsWQHType.degCommonNeighborMultiset_Y_wqhSwitch {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) (r : ℤ) :
    degCommonNeighborMultiset G r P.Y P.Y =
      degCommonNeighborMultiset (Papers.arxiv_2606_13510.wqhSwitch G P) r P.Y P.Y := by
  rw [degCommonNeighborMultiset_eq_commonNeighborMultiset_filter,
    degCommonNeighborMultiset_eq_commonNeighborMultiset_filter]
  have hfilt : (P.Y.filter fun u ↦ (G.degree u : ℤ) = r) =
      (P.Y.filter fun u ↦ ((Papers.arxiv_2606_13510.wqhSwitch G P).degree u : ℤ) = r) :=
    Finset.filter_congr fun u hu ↦ by rw [hG.degree_wqhSwitch_eq_of_mem_Y hu]
  rw [hfilt]
  exact commonNeighborMultiset_congr fun _ hu _ hv ↦
    (hG.commonNeighborsCount_wqhSwitch_eq_of_mem_Y (Finset.mem_filter.mp hu).1 hv).symm

/-- Under `|D₁| = |D₂|`, both internal degree-refined common-neighbour multisets on `P.S × P.S` and
`P.Y × P.Y` are invariant under WQH-switching. -/
theorem IsWQHType.degCommonNeighborMultiset_internal_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) (hD : P.D₁.card = P.D₂.card) (r : ℤ) :
    degCommonNeighborMultiset G r P.S P.S =
      degCommonNeighborMultiset (Papers.arxiv_2606_13510.wqhSwitch G P) r P.S P.S ∧
    degCommonNeighborMultiset G r P.Y P.Y =
      degCommonNeighborMultiset (Papers.arxiv_2606_13510.wqhSwitch G P) r P.Y P.Y :=
  ⟨hG.degCommonNeighborMultiset_S_wqhSwitch hD r, hG.degCommonNeighborMultiset_Y_wqhSwitch r⟩

/-- Degree-refined external common-neighbour non-isomorphism test for WQH-switching: if
`|D₁| = |D₂|` and some integer `r` witnesses
$\Lambda_{r, G}(S, Y) \sqcup \Lambda_{r, G}(Y, S) \ne
\Lambda_{r, G'}(S, Y) \sqcup \Lambda_{r, G'}(Y, S)$, then `G` and `wqhSwitch G P` are
non-isomorphic. -/
theorem IsWQHType.isEmpty_iso_wqhSwitch_of_degCommonNeighborMultiset_ne {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : WQHPartition V} (hG : IsWQHType G P)
    (hD : P.D₁.card = P.D₂.card)
    (hext : ∃ r : ℤ,
      degCommonNeighborMultiset G r P.S P.Y + degCommonNeighborMultiset G r P.Y P.S ≠
        degCommonNeighborMultiset (Papers.arxiv_2606_13510.wqhSwitch G P) r P.S P.Y +
          degCommonNeighborMultiset (Papers.arxiv_2606_13510.wqhSwitch G P) r P.Y P.S) :
    IsEmpty (G ≃g Papers.arxiv_2606_13510.wqhSwitch G P) := by
  obtain ⟨r, hr⟩ := hext
  exact isEmpty_iso_of_degCommonNeighborMultiset_partition_ne P.disj_S_Y P.S_union_Y
    (hG.degCommonNeighborMultiset_S_wqhSwitch hD r)
    (hG.degCommonNeighborMultiset_Y_wqhSwitch r) hr

private lemma commonNeighborMultiset_univ_decomp (X : SimpleGraph V) [DecidableRel X.Adj]
    (P : WQHPartition V) :
    commonNeighborMultiset X Finset.univ Finset.univ =
      (commonNeighborMultiset X P.S P.S + commonNeighborMultiset X P.Y P.Y) +
      (extCommonNeighborMultiset X P.S + extCommonNeighborMultiset X P.S) := by
  conv_lhs => rw [← P.S_union_Y]
  rw [commonNeighborMultiset_disjUnion_left P.disj_S_Y,
    commonNeighborMultiset_disjUnion_right P.disj_S_Y,
    commonNeighborMultiset_disjUnion_right P.disj_S_Y,
    commonNeighborMultiset_swap X P.Y P.S, extCommonNeighborMultiset_def, P.sdiff_S_eq_Y]; abel

/-- Unrefined external common-neighbour non-isomorphism test for WQH-switching: if `|D₁| = |D₂|`
and $\overline{\Lambda}_G(S) \ne \overline{\Lambda}_{G'}(S)$, then `G` and `wqhSwitch G P` are
non-isomorphic. -/
theorem IsWQHType.isEmpty_iso_wqhSwitch_of_extCommonNeighborMultiset_ne {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : WQHPartition V} (hG : IsWQHType G P)
    (hD : P.D₁.card = P.D₂.card)
    (hext : extCommonNeighborMultiset G P.S ≠
      extCommonNeighborMultiset (Papers.arxiv_2606_13510.wqhSwitch G P) P.S) :
    IsEmpty (G ≃g Papers.arxiv_2606_13510.wqhSwitch G P) := by
  refine ⟨fun e ↦ hext ?_⟩
  have hSS : commonNeighborMultiset G P.S P.S =
      commonNeighborMultiset (Papers.arxiv_2606_13510.wqhSwitch G P) P.S P.S :=
    commonNeighborMultiset_congr fun _ hx _ hy ↦
      (hG.commonNeighborsCount_wqhSwitch_eq_of_mem_S hD hx hy).symm
  have hYY : commonNeighborMultiset G P.Y P.Y =
      commonNeighborMultiset (Papers.arxiv_2606_13510.wqhSwitch G P) P.Y P.Y :=
    commonNeighborMultiset_congr fun _ hx _ hy ↦
      (hG.commonNeighborsCount_wqhSwitch_eq_of_mem_Y hx hy).symm
  have hiso := commonNeighborMultiset_univ_eq_of_iso e
  rw [commonNeighborMultiset_univ_decomp G P,
    commonNeighborMultiset_univ_decomp (Papers.arxiv_2606_13510.wqhSwitch G P) P,
    hSS, hYY] at hiso
  have htwo := add_left_cancel hiso
  ext m
  have hm := congrArg (Multiset.count m) htwo
  rw [Multiset.count_add, Multiset.count_add] at hm; omega

end WQHSwitching

/-! ### 7. Concrete Non-Degenerate Witness -/

section ConcreteWitness

/-- Non-degenerate 9-vertex `WQHPartition` on `Fin 9` with `|C₁| = |C₂| = 3`, `|D₁| = |D₂| = 1`,
and `|D₃| = 1`. -/
def exampleWQHPartition : WQHPartition (Fin 9) where
  C₁ := {0, 1, 2}
  C₂ := {3, 4, 5}
  D₁ := {6}
  D₂ := {7}
  D₃ := {8}
  disj_C₁_C₂ := by decide
  disj_C₁_D₁ := by decide
  disj_C₁_D₂ := by decide
  disj_C₁_D₃ := by decide
  disj_C₂_D₁ := by decide
  disj_C₂_D₂ := by decide
  disj_C₂_D₃ := by decide
  disj_D₁_D₂ := by decide
  disj_D₁_D₃ := by decide
  disj_D₂_D₃ := by decide
  union_eq_univ := by decide

/-- Boolean adjacency test for `exampleWQHGraph` on `Fin 9`. -/
def exampleWQHAdjBool (u v : Fin 9) : Bool :=
  (u != v) &&
    ((decide (u.val < 6) && decide (v.val < 6)) ||
      ((u == 6) && decide (v.val < 3)) || ((v == 6) && decide (u.val < 3)) ||
      ((u == 7) && decide (3 ≤ v.val) && decide (v.val < 6)) ||
      ((v == 7) && decide (3 ≤ u.val) && decide (u.val < 6)) ||
      ((u == 8) && ((v == 0) || (v == 3))) || ((v == 8) && ((u == 0) || (u == 3))))

/-- Non-degenerate 9-vertex simple graph on `Fin 9` where `{0..5}` forms a 6-clique, `6` joins
`{0, 1, 2}`, `7` joins `{3, 4, 5}`, and `8` joins `{0, 3}`. -/
def exampleWQHGraph : SimpleGraph (Fin 9) where
  Adj u v := exampleWQHAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Computable `DecidableRel` instance on `exampleWQHGraph`. -/
instance instDecidableRelExampleWQHGraphAdj : DecidableRel exampleWQHGraph.Adj := fun u v ↦
  inferInstanceAs <| Decidable (exampleWQHAdjBool u v = true)

/-- `exampleWQHGraph` satisfies `IsWQHType` on `exampleWQHPartition`, witnessing `|C₁| = |C₂| = 3`,
`|D₁| = |D₂| = 1`, nonempty `D₃`, and negative signed degree difference `2 - 3 = -1` in `(P2)`. -/
lemma isWQHType_exampleWQHGraph : IsWQHType exampleWQHGraph exampleWQHPartition := by
  rw [isWQHType_def]; decide

end ConcreteWitness

end Papers.arxiv_2606_13510
