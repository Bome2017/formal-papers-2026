module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Guorui Ma, Yangrui Xiang, Zhifei
   Yan, "The sharp threshold for rainbow stackings of random edge‐colourings", arXiv:2606.31376,
   https://arxiv.org/abs/2606.31376v1, DOI: https://doi.org/10.1112/blms.70522. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial.Basic
public import Papers.arxiv_2606_31376.CollisionWeight

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Auxiliary Conflict Graph, Chromatic-Moment Identity, and Edge/Triangle Bounds

Formalization of the auxiliary conflict graph $G_\pi$, its chromatic-polynomial link to the joint
rainbow expectation $\mathbb{E}[Z_{\mathrm{id}} Z_\pi]$ and second moment $\mathbb{E}[Z^2]$, exact
edge enumeration and maximum degree bound, sharp triangle lower bound, and concrete `[Nontrivial]`
separation witnesses on $K_3$ for Sections 3–4 of *The sharp threshold for rainbow stackings of
random edge-colourings* by Hong Liu, Guorui Ma, Yangrui Xiang, and Zhifei Yan
(`rainbow_stacking.tex`, lines 280–303 and 371–431).

## Main declarations

- **Auxiliary conflict graph $G_\pi$**: `card_auxVertex`,
  `auxGraph`, `auxGraph_def`, `auxGraph_adj`,
  `instDecidableRelAuxGraphAdj`, `not_auxGraph_adj_of_fst_eq`,
  `auxGraph_adj_of_snd_eq`,
  `auxGraph_adj_of_permCompleteEdge_eq`.
- **Proper colourings & joint rainbow expectation**: `auxGraphColoringEquiv`,
  `auxGraphColoringEquiv_apply`,
  `auxGraphColoringEquiv_symm_apply`,
  `card_filter_isRainbowStacking_idStacking_and`,
  `card_filter_isRainbowStacking_idStacking_and_eq_eval`,
  `card_filter_isRainbowStacking_idStacking_and_eq_aeval`,
  `integral_rainbowStackingIndicator_idStacking_mul`,
  `second_moment_eq_sum_chromaticPolynomial`.
- **Exact edge count & maximum degree bound**: `auxGraph_adj_mk_iff`,
  `filter_auxGraph_adj_layer_eq`, `card_filter_auxGraph_adj_layer`,
  `degree_auxGraph_eq`, `degree_auxGraph_le`,
  `maxDegree_auxGraph_le`,
  `card_edgeFinset_auxGraph_add_totalWeight`,
  `card_edgeFinset_auxGraph`, `cast_card_edgeFinset_auxGraph`.
- **Triangle families & sharp lower bound**: `idLayerTriangle`,
  `permLayerTriangle`, `idTriangleFinset`,
  `card_idTriangleFinset`, `permTriangleFinset`,
  `card_permTriangleFinset`,
  `mem_idTriangleFinset_inter_permTriangleFinset_iff`,
  `three_mul_card_inter_triangleFinset_le`,
  `mul_edgeCount_le_three_mul_card_cliqueFinset_add`,
  `cast_card_cliqueFinset_three_auxGraph_ge`.
- **`[Nontrivial]` separation witnesses**: `nontrivial_auxVertex_of_two_le`,
  `card_auxVertex_three_three`,
  `totalWeight_idStacking_three_three`,
  `card_edgeFinset_auxGraph_idStacking_three_three`,
  `witnessCyclicStacking`,
  `totalWeight_witnessCyclicStacking`,
  `card_edgeFinset_auxGraph_witnessCyclicStacking`,
  `card_edgeFinset_auxGraph_idStacking_lt_witnessCyclicStacking`,
  `six_le_card_cliqueFinset_auxGraph_witnessCyclicStacking`,
  `exists_adj_and_not_adj_witnessCyclicStacking`.

## Source correspondence

- Section 3 (`\label{sec:second_moment}`, lines 283–302):
  - `\label{def:aux_graph}`: `card_auxVertex`, `auxGraph`, `auxGraph_def`, `auxGraph_adj`,
    `instDecidableRelAuxGraphAdj`, `not_auxGraph_adj_of_fst_eq`, `auxGraph_adj_of_snd_eq`,
    `auxGraph_adj_of_permCompleteEdge_eq`.
  - `\label{eq:chromatic_prob_link}`: `auxGraphColoringEquiv`,
    `card_filter_isRainbowStacking_idStacking_and`,
    `card_filter_isRainbowStacking_idStacking_and_eq_eval`,
    `card_filter_isRainbowStacking_idStacking_and_eq_aeval`,
    `integral_rainbowStackingIndicator_idStacking_mul`,
    `second_moment_eq_sum_chromaticPolynomial`.
- Section 4 (`\label{sec:bound_chromatic}`, lines 373–431):
  - `\label{lem:aux_basic}`: `filter_auxGraph_adj_layer_eq`, `card_filter_auxGraph_adj_layer`,
    `degree_auxGraph_eq`, `degree_auxGraph_le`, `maxDegree_auxGraph_le`,
    `card_edgeFinset_auxGraph_add_totalWeight`, `card_edgeFinset_auxGraph`,
    `cast_card_edgeFinset_auxGraph`.
  - `\label{lem:triangle_bound}` and `\label{eq:triangle_lower_bound}`: `idLayerTriangle`,
    `permLayerTriangle`, `idTriangleFinset`, `card_idTriangleFinset`, `permTriangleFinset`,
    `card_permTriangleFinset`, `mem_idTriangleFinset_inter_permTriangleFinset_iff`,
    `three_mul_card_inter_triangleFinset_le`,
    `mul_edgeCount_le_three_mul_card_cliqueFinset_add`,
    `cast_card_cliqueFinset_three_auxGraph_ge`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_31376

/-! ### 1. Auxiliary Conflict Graph $G_\pi$ -/

section AuxGraphDef

/-- The vertex type `Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet` of the auxiliary graph $G_\pi$ has
exact cardinality $m N = m \binom{n}{2}$. -/
theorem card_auxVertex (m n : ℕ) :
    Fintype.card (Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet) = m * edgeCount n := by
  rw [Fintype.card_prod, Fintype.card_fin, card_completeEdge_eq_edgeCount]

/-- Auxiliary conflict graph $G_\pi$ on vertex carrier
`Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet`: vertices $(k, e)$ and $(\ell, e')$ in distinct layers
$k \ne \ell$ are adjacent iff either $e = e'$ (conflict in the identity stacking) or
$\pi_k(e) = \pi_\ell(e')$ (conflict in the $\pi$-stacking). -/
def auxGraph {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    SimpleGraph (Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet) where
  Adj u v :=
    u.1 ≠ v.1 ∧ (u.2 = v.2 ∨ permCompleteEdge (π u.1) u.2 = permCompleteEdge (π v.1) v.2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem auxGraph_def {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    auxGraph π =
      { Adj := fun u v ↦
          u.1 ≠ v.1 ∧ (u.2 = v.2 ∨ permCompleteEdge (π u.1) u.2 = permCompleteEdge (π v.1) v.2)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

@[simp, grind =]
theorem auxGraph_adj {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n))
    (u v : Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet) :
    (auxGraph π).Adj u v ↔
      u.1 ≠ v.1 ∧ (u.2 = v.2 ∨ permCompleteEdge (π u.1) u.2 = permCompleteEdge (π v.1) v.2) := by
  rfl

/-- Constructive decidability of adjacency in `auxGraph π`. -/
instance instDecidableRelAuxGraphAdj {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    DecidableRel (auxGraph π).Adj :=
  fun u v ↦
    decidable_of_iff
      (u.1 ≠ v.1 ∧ (u.2 = v.2 ∨ permCompleteEdge (π u.1) u.2 = permCompleteEdge (π v.1) v.2))
      (auxGraph_adj π u v).symm

/-- Vertices in the same colouring layer are never adjacent in `auxGraph π`. -/
theorem not_auxGraph_adj_of_fst_eq {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n))
    {u v : Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet} (h : u.1 = v.1) :
    ¬ (auxGraph π).Adj u v :=
  fun hadj ↦ hadj.1 h

/-- Vertices in distinct layers sharing the same underlying edge are adjacent in `auxGraph π`. -/
theorem auxGraph_adj_of_snd_eq {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n))
    {u v : Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet} (hne : u.1 ≠ v.1) (he : u.2 = v.2) :
    (auxGraph π).Adj u v :=
  ⟨hne, Or.inl he⟩

/-- Vertices in distinct layers mapped to the same final edge by $\pi$ are adjacent in
`auxGraph π`. -/
theorem auxGraph_adj_of_permCompleteEdge_eq {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n))
    {u v : Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet} (hne : u.1 ≠ v.1)
    (hπ : permCompleteEdge (π u.1) u.2 = permCompleteEdge (π v.1) v.2) :
    (auxGraph π).Adj u v :=
  ⟨hne, Or.inr hπ⟩

end AuxGraphDef

/-! ### 2. Proper Colourings of $G_\pi$ and Joint Rainbow Expectation -/

section ChromaticLink

/-- Explicit equivalence between proper `(Fin r)`-vertex-colourings of `auxGraph π` and
$r$-edge-colouring tuples `χ` for which both `idStacking m n` and `π` are rainbow stackings. -/
def auxGraphColoringEquiv {m n r : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    (auxGraph π).Coloring (Fin r) ≃
      {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r //
        IsRainbowStacking χ (idStacking m n) ∧ IsRainbowStacking χ π} where
  toFun c :=
    ⟨fun k e ↦ c (k, e),
      isRainbowStacking_iff_forall_ne.mpr fun e i j hij ↦ by
        simpa [idStacking_apply, permCompleteEdge_one] using
          c.valid (auxGraph_adj_of_snd_eq π (u := (i, e)) (v := (j, e)) hij rfl),
      isRainbowStacking_iff_forall_ne.mpr fun f i j hij ↦
        c.valid (auxGraph_adj_of_permCompleteEdge_eq π
          (u := (i, permCompleteEdge (π i)⁻¹ f)) (v := (j, permCompleteEdge (π j)⁻¹ f)) hij
          (by simp [permCompleteEdge_apply_inv]))⟩
  invFun χ :=
    SimpleGraph.Coloring.mk (fun v ↦ χ.1 v.1 v.2) fun {u v} hadj ↦ by
      rcases u with ⟨ku, eu⟩
      rcases v with ⟨kv, ev⟩
      rcases (auxGraph_adj π (ku, eu) (kv, ev)).mp hadj with ⟨hne, rfl | hπ⟩
      · simpa [idStacking_apply, permCompleteEdge_one] using
          isRainbowStacking_iff_forall_ne.mp χ.2.1 eu ku kv hne
      · have hperm :=
          isRainbowStacking_iff_forall_ne.mp χ.2.2 (permCompleteEdge (π ku) eu) ku kv hne
        rwa [permCompleteEdge_inv_apply, hπ, permCompleteEdge_inv_apply] at hperm
  left_inv c := by ext ⟨k, e⟩; rfl
  right_inv χ := by ext k e; rfl

@[simp, grind =]
theorem auxGraphColoringEquiv_apply {m n r : ℕ} (π : Fin m → Equiv.Perm (Fin n))
    (c : (auxGraph π).Coloring (Fin r)) (k : Fin m)
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    (auxGraphColoringEquiv π c).1 k e = c (k, e) := by
  rfl

@[simp, grind =]
theorem auxGraphColoringEquiv_symm_apply {m n r : ℕ} (π : Fin m → Equiv.Perm (Fin n))
    (χ : {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r //
      IsRainbowStacking χ (idStacking m n) ∧ IsRainbowStacking χ π})
    (v : Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet) :
    (auxGraphColoringEquiv π).symm χ v = χ.1 v.1 v.2 := by
  rfl

/-- The number of $r$-edge-colouring tuples `χ` simultaneously making `idStacking m n` and `π`
rainbow equals the number of proper `(Fin r)`-colourings of `auxGraph π`. -/
theorem card_filter_isRainbowStacking_idStacking_and {m n r : ℕ}
    (π : Fin m → Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r ↦
      IsRainbowStacking χ (idStacking m n) ∧ IsRainbowStacking χ π).card =
      Fintype.card ((auxGraph π).Coloring (Fin r)) := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (auxGraphColoringEquiv π).symm

/-- Integer evaluation of `(auxGraph π).chromaticPolynomial` at `r` counts $r$-edge-colouring
tuples for which both `idStacking m n` and `π` are rainbow stackings. -/
theorem card_filter_isRainbowStacking_idStacking_and_eq_eval {m n r : ℕ}
    (π : Fin m → Equiv.Perm (Fin n)) :
    ((Finset.univ.filter fun χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r ↦
      IsRainbowStacking χ (idStacking m n) ∧ IsRainbowStacking χ π).card : ℤ) =
      Polynomial.eval (r : ℤ) (auxGraph π).chromaticPolynomial := by
  rw [card_filter_isRainbowStacking_idStacking_and,
    SimpleGraph.eval_chromaticPolynomial_natCast]

/-- Real evaluation of `(auxGraph π).chromaticPolynomial` at `(r : ℝ)` counts $r$-edge-colouring
tuples for which both `idStacking m n` and `π` are rainbow stackings. -/
theorem card_filter_isRainbowStacking_idStacking_and_eq_aeval {m n r : ℕ}
    (π : Fin m → Equiv.Perm (Fin n)) :
    ((Finset.univ.filter fun χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r ↦
      IsRainbowStacking χ (idStacking m n) ∧ IsRainbowStacking χ π).card : ℝ) =
      Polynomial.aeval (r : ℝ) (auxGraph π).chromaticPolynomial := by
  rw [card_filter_isRainbowStacking_idStacking_and,
    SimpleGraph.aeval_natCast_chromaticPolynomial]

/-- Chromatic-polynomial formula $\mathbb{E}[Z_{\mathrm{id}} Z_\pi] = r^{-m N} P_{G_\pi}(r)$ for
the joint rainbow indicator expectation under `uniformEdgeColoringMeasure m n r`. -/
theorem integral_rainbowStackingIndicator_idStacking_mul {m n r : ℕ} [NeZero r]
    (π : Fin m → Equiv.Perm (Fin n)) :
    ∫ χ, (rainbowStackingIndicator χ (idStacking m n) : ℝ) *
        (rainbowStackingIndicator χ π : ℝ) ∂uniformEdgeColoringMeasure m n r =
      ((r : ℝ) ^ (m * edgeCount n))⁻¹ *
        Polynomial.aeval (r : ℝ) (auxGraph π).chromaticPolynomial := by
  rw [integral_uniformEdgeColoringMeasure_eq_sum, ← edgeCount_def]
  have hsum :
      (∑ χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r,
        (rainbowStackingIndicator χ (idStacking m n) : ℝ) *
          (rainbowStackingIndicator χ π : ℝ)) =
        Polynomial.aeval (r : ℝ) (auxGraph π).chromaticPolynomial := by
    have hboole :
        ∀ χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r,
          (rainbowStackingIndicator χ (idStacking m n) : ℝ) *
              (rainbowStackingIndicator χ π : ℝ) =
            if IsRainbowStacking χ (idStacking m n) ∧ IsRainbowStacking χ π then 1 else 0 := by
      intro χ
      exact_mod_cast rainbowStackingIndicator_mul_eq_ite χ (idStacking m n) π
    simp_rw [hboole]
    rw [Finset.sum_boole, card_filter_isRainbowStacking_idStacking_and_eq_aeval]
  rw [hsum, div_eq_inv_mul]

/-- Second-moment chromatic expansion
$\mathbb{E}[Z^2] = (n!)^m \sum_{\pi \in \mathfrak{S}_n^m} r^{-m N} P_{G_\pi}(r)$ under
`uniformEdgeColoringMeasure m n r`. -/
theorem second_moment_eq_sum_chromaticPolynomial (m n r : ℕ) [NeZero r] :
    ∫ χ, ((rainbowStackingCount χ : ℝ) ^ 2) ∂uniformEdgeColoringMeasure m n r =
      (n.factorial : ℝ) ^ m *
        ∑ π : Fin m → Equiv.Perm (Fin n),
          ((r : ℝ) ^ (m * edgeCount n))⁻¹ *
            Polynomial.aeval (r : ℝ) (auxGraph π).chromaticPolynomial := by
  rw [integral_rainbowStackingCount_sq]
  congr 1
  exact Finset.sum_congr rfl fun π _ ↦ integral_rainbowStackingIndicator_idStacking_mul π

end ChromaticLink

/-! ### 3. Exact Edge Count and Maximum Degree Bound -/

section DegreeAndEdges

/-- Explicit coordinate criterion for adjacency between `(k, e)` and `(l, e')` in `auxGraph π`. -/
theorem auxGraph_adj_mk_iff {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n))
    (k l : Fin m) (e e' : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    (auxGraph π).Adj (k, e) (l, e') ↔
      k ≠ l ∧ (e' = e ∨ e' = permCompleteEdge ((π l)⁻¹ * π k) e) := by
  rw [auxGraph_adj]
  refine and_congr_right' (or_congr eq_comm ?_)
  rw [eq_comm, permCompleteEdge_eq_iff_eq_inv, ← permCompleteEdge_mul]

/-- For a vertex `(k, e)` and any distinct layer `l ≠ k`, the set of edges `e'` in layer `l`
adjacent to `(k, e)` in `auxGraph π` is `{e, permCompleteEdge ((π l)⁻¹ * π k) e}`. -/
theorem filter_auxGraph_adj_layer_eq {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n))
    {k l : Fin m} (hlk : l ≠ k) (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    (Finset.univ.filter fun e' : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
      (auxGraph π).Adj (k, e) (l, e')) =
      {e, permCompleteEdge ((π l)⁻¹ * π k) e} := by
  ext e'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, auxGraph_adj_mk_iff,
    Finset.mem_insert, Finset.mem_singleton]
  exact and_iff_right hlk.symm

/-- In each layer `l ≠ k`, vertex `(k, e)` has `1` neighbour in `auxGraph π` if
`permCompleteEdge (π k) e = permCompleteEdge (π l) e`, and `2` neighbours otherwise. -/
theorem card_filter_auxGraph_adj_layer {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n))
    {k l : Fin m} (hlk : l ≠ k) (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    (Finset.univ.filter fun e' : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
      (auxGraph π).Adj (k, e) (l, e')).card =
      if permCompleteEdge (π k) e = permCompleteEdge (π l) e then 1 else 2 := by
  rw [filter_auxGraph_adj_layer_eq π hlk e]
  have heq :
      e = permCompleteEdge ((π l)⁻¹ * π k) e ↔
        permCompleteEdge (π k) e = permCompleteEdge (π l) e := by
    rw [permCompleteEdge_mul, ← permCompleteEdge_eq_iff_eq_inv, eq_comm]
  split_ifs with h
  · rw [← heq.mpr h, Finset.insert_eq_of_mem (Finset.mem_singleton_self e), Finset.card_singleton]
  · exact Finset.card_pair (mt heq.mp h)

/-- Exact degree of any vertex `v` in `auxGraph π` obtained by summing its layerwise neighbour
counts `1` or `2` over all layers `l ≠ v.1`. -/
theorem degree_auxGraph_eq {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n))
    (v : Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet) :
    (auxGraph π).degree v =
      ∑ l ∈ Finset.univ.erase v.1,
        if permCompleteEdge (π v.1) v.2 = permCompleteEdge (π l) v.2 then 1 else 2 := by
  rcases v with ⟨k, e⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnbhd :
      (auxGraph π).neighborFinset (k, e) =
        Finset.univ.filter (fun u ↦ (auxGraph π).Adj (k, e) u) := by
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  rw [hnbhd, Finset.card_filter, Fintype.sum_prod_type]
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k)]
  rw [Finset.sum_insert (Finset.notMem_erase k Finset.univ)]
  have hsame :
      (∑ e' : (⊤ : SimpleGraph (Fin n)).edgeSet,
        if (auxGraph π).Adj (k, e) (k, e') then 1 else 0) = 0 := by
    simp
  rw [hsame, zero_add]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [← Finset.card_filter]
  exact card_filter_auxGraph_adj_layer π (Finset.ne_of_mem_erase hl) e

/-- Every vertex of `auxGraph π` has degree at most $2m - 2$. -/
theorem degree_auxGraph_le {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n))
    (v : Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet) :
    (auxGraph π).degree v ≤ 2 * m - 2 := by
  rw [degree_auxGraph_eq]
  have hle :
      (∑ l ∈ Finset.univ.erase v.1,
        if permCompleteEdge (π v.1) v.2 = permCompleteEdge (π l) v.2 then 1 else 2) ≤
        ∑ _l ∈ Finset.univ.erase v.1, 2 := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    split_ifs <;> omega
  have hcard : (Finset.univ.erase v.1).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v.1), Finset.card_fin]
  rw [Finset.sum_const, hcard, smul_eq_mul] at hle
  omega

/-- The maximum degree of `auxGraph π` is at most $2m - 2$. -/
theorem maxDegree_auxGraph_le {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    (auxGraph π).maxDegree ≤ 2 * m - 2 :=
  (auxGraph π).maxDegree_le_of_forall_degree_le (2 * m - 2) (degree_auxGraph_le π)

/-- Additive exact edge-count identity $e(G_\pi) + \mathrm{wt}(\pi) = m(m - 1)N$, valid
unconditionally for all `m n : ℕ`. -/
theorem card_edgeFinset_auxGraph_add_totalWeight {m n : ℕ}
    (π : Fin m → Equiv.Perm (Fin n)) :
    (auxGraph π).edgeFinset.card + totalWeight π = m * (m - 1) * edgeCount n := by
  have hdeg := (auxGraph π).sum_degrees_eq_twice_card_edges
  have hwt := two_mul_totalWeight π
  have hsum_deg :
      (∑ v : Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet, (auxGraph π).degree v) =
        ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k,
          ∑ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
            if permCompleteEdge (π k) e = permCompleteEdge (π l) e then 1 else 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [degree_auxGraph_eq]
    exact Finset.sum_comm
  have hsum_wt :
      (∑ k : Fin m, ∑ l ∈ Finset.univ.erase k, pairWeight π k l) =
        ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k,
          ∑ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
            if permCompleteEdge (π k) e = permCompleteEdge (π l) e then 1 else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [pairWeight_eq_card_filter_completeEdge, Finset.card_filter]
  have hcomb :
      2 * (auxGraph π).edgeFinset.card + 2 * totalWeight π =
        2 * (m * (m - 1) * edgeCount n) := by
    rw [← hdeg, hwt, hsum_deg, hsum_wt, ← Finset.sum_add_distrib]
    have hinner :
        ∀ k : Fin m,
          (∑ l ∈ Finset.univ.erase k,
              ∑ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
                if permCompleteEdge (π k) e = permCompleteEdge (π l) e then 1 else 2) +
            (∑ l ∈ Finset.univ.erase k,
              ∑ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
                if permCompleteEdge (π k) e = permCompleteEdge (π l) e then 1 else 0) =
            (m - 1) * (2 * edgeCount n) := by
      intro k
      rw [← Finset.sum_add_distrib]
      have hl :
          ∀ l ∈ Finset.univ.erase k,
            (∑ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
                if permCompleteEdge (π k) e = permCompleteEdge (π l) e then 1 else 2) +
              (∑ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
                if permCompleteEdge (π k) e = permCompleteEdge (π l) e then 1 else 0) =
              2 * edgeCount n := by
        intro l _
        rw [← Finset.sum_add_distrib]
        have he :
            ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
              (if permCompleteEdge (π k) e = permCompleteEdge (π l) e then 1 else 2) +
                (if permCompleteEdge (π k) e = permCompleteEdge (π l) e then 1 else 0) = 2 := by
          intro e
          split_ifs <;> rfl
        simp_rw [he]
        rw [Finset.sum_const, Finset.card_univ, card_completeEdge_eq_edgeCount, smul_eq_mul,
          mul_comm]
      rw [Finset.sum_congr rfl hl, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin, smul_eq_mul]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  omega

/-- Exact edge count $e(G_\pi) = m(m - 1)N - \mathrm{wt}(\pi)$ of `auxGraph π`. -/
theorem card_edgeFinset_auxGraph {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    (auxGraph π).edgeFinset.card = m * (m - 1) * edgeCount n - totalWeight π := by
  have h := card_edgeFinset_auxGraph_add_totalWeight π
  omega

/-- Real-cast exact edge count $e(G_\pi) = m(m - 1)N - \mathrm{wt}(\pi)$, valid unconditionally
for all `m n : ℕ`. -/
theorem cast_card_edgeFinset_auxGraph {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    ((auxGraph π).edgeFinset.card : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) * (edgeCount n : ℝ) - (totalWeight π : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have hEmpty : IsEmpty (Fin 0 × (⊤ : SimpleGraph (Fin n)).edgeSet) :=
      ⟨fun v ↦ Fin.elim0 v.1⟩
    have hedge : (auxGraph π).edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
    have htop : (⊤ : SimpleGraph (Fin 0)).edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
    rw [hedge, totalWeight_def, htop]
    simp
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have h := congrArg (Nat.cast (R := ℝ)) (card_edgeFinset_auxGraph_add_totalWeight π)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one] at h
    linarith

end DegreeAndEdges

/-! ### 4. Clique Families and Sharp Lower Bound on Triangles $T_\pi$ -/

section TriangleBound

private lemma six_mul_choose_three (m : ℕ) :
    6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose m 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
    Nat.factorial] at h
  change (m - 2) * ((m - 1) * m) = 6 * m.choose 3 at h
  rw [← h]
  ring

/-- Vertex subset $\{(k, e) : k \in S\}$ of `auxGraph π` spanning a clique across layers `S` above
a fixed edge `e` (identity-stacking conflict family). -/
def idLayerTriangle {m n : ℕ} (S : Finset (Fin m))
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    Finset (Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet) :=
  S.map ⟨fun k ↦ (k, e), fun _ _ h ↦ (Prod.mk.inj h).1⟩

theorem idLayerTriangle_def {m n : ℕ} (S : Finset (Fin m))
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    idLayerTriangle S e = S.map ⟨fun k ↦ (k, e), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
  rfl

@[simp, grind =]
theorem mem_idLayerTriangle {m n : ℕ} {S : Finset (Fin m)}
    {e : (⊤ : SimpleGraph (Fin n)).edgeSet}
    {v : Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet} :
    v ∈ idLayerTriangle S e ↔ v.1 ∈ S ∧ v.2 = e := by
  rw [idLayerTriangle_def, Finset.mem_map]
  refine ⟨fun ⟨k, hk, heq⟩ ↦ ?_, fun ⟨hv1, hv2⟩ ↦ ⟨v.1, hv1, Prod.ext rfl hv2.symm⟩⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  exact ⟨hk, rfl⟩

private lemma image_fst_idLayerTriangle {m n : ℕ} (S : Finset (Fin m))
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    (idLayerTriangle S e).image Prod.fst = S := by
  ext k
  simp

private lemma injOn_idLayerTriangle (m n : ℕ) :
    Set.InjOn (fun p : Finset (Fin m) × (⊤ : SimpleGraph (Fin n)).edgeSet ↦
        idLayerTriangle p.1 p.2)
      ((((Finset.univ : Finset (Fin m)).powersetCard 3) ×ˢ
        (Finset.univ : Finset (⊤ : SimpleGraph (Fin n)).edgeSet) :
          Finset _) : Set _) := by
  rintro ⟨S₁, e₁⟩ hp₁ ⟨S₂, e₂⟩ _ heq
  dsimp only at heq
  have hS : S₁ = S₂ := by
    rw [← image_fst_idLayerTriangle S₁ e₁, heq, image_fst_idLayerTriangle]
  subst hS
  have hc : S₁.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).1).2
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
  have hmem : (k, e₁) ∈ idLayerTriangle S₁ e₂ := by
    rw [← heq, mem_idLayerTriangle]
    exact ⟨hk, rfl⟩
  exact Prod.ext rfl (mem_idLayerTriangle.mp hmem).2

private lemma idLayerTriangle_mem_cliqueFinset {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n))
    {S : Finset (Fin m)} (hS : S.card = 3) (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    idLayerTriangle S e ∈ (auxGraph π).cliqueFinset 3 := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  refine ⟨fun u hu v hv huv ↦ ?_, by rw [idLayerTriangle_def, Finset.card_map, hS]⟩
  obtain ⟨_, hu2⟩ := mem_idLayerTriangle.mp hu
  obtain ⟨_, hv2⟩ := mem_idLayerTriangle.mp hv
  have h2 : u.2 = v.2 := hu2.trans hv2.symm
  exact auxGraph_adj_of_snd_eq π (fun h1 ↦ huv (Prod.ext h1 h2)) h2

/-- Vertex subset $\{(k, \pi_k^{-1}(f)) : k \in S\}$ of `auxGraph π` spanning a clique across
layers `S` above a final edge `f` ($\pi$-stacking conflict family). -/
def permLayerTriangle {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) (S : Finset (Fin m))
    (f : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    Finset (Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet) :=
  S.map ⟨fun k ↦ (k, permCompleteEdge (π k)⁻¹ f), fun _ _ h ↦ (Prod.mk.inj h).1⟩

theorem permLayerTriangle_def {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) (S : Finset (Fin m))
    (f : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    permLayerTriangle π S f =
      S.map ⟨fun k ↦ (k, permCompleteEdge (π k)⁻¹ f), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
  rfl

@[simp, grind =]
theorem mem_permLayerTriangle {m n : ℕ} {π : Fin m → Equiv.Perm (Fin n)} {S : Finset (Fin m)}
    {f : (⊤ : SimpleGraph (Fin n)).edgeSet}
    {v : Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet} :
    v ∈ permLayerTriangle π S f ↔ v.1 ∈ S ∧ permCompleteEdge (π v.1) v.2 = f := by
  rcases v with ⟨kv, ev⟩
  rw [permLayerTriangle_def, Finset.mem_map]
  refine ⟨fun ⟨k, hk, heq⟩ ↦ ?_, fun ⟨hv1, hv2⟩ ↦ ?_⟩
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨hk, permCompleteEdge_apply_inv (π k) f⟩
  · exact ⟨kv, hv1, Prod.ext rfl (permCompleteEdge_eq_iff_eq_inv.mp hv2).symm⟩

private lemma image_fst_permLayerTriangle {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n))
    (S : Finset (Fin m)) (f : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    (permLayerTriangle π S f).image Prod.fst = S := by
  ext k
  simp only [Finset.mem_image, mem_permLayerTriangle, Prod.exists]
  exact ⟨fun ⟨_, _, ⟨hk, _⟩, rfl⟩ ↦ hk,
    fun hk ↦ ⟨k, permCompleteEdge (π k)⁻¹ f, ⟨hk, permCompleteEdge_apply_inv (π k) f⟩, rfl⟩⟩

private lemma injOn_permLayerTriangle {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    Set.InjOn (fun p : Finset (Fin m) × (⊤ : SimpleGraph (Fin n)).edgeSet ↦
        permLayerTriangle π p.1 p.2)
      ((((Finset.univ : Finset (Fin m)).powersetCard 3) ×ˢ
        (Finset.univ : Finset (⊤ : SimpleGraph (Fin n)).edgeSet) :
          Finset _) : Set _) := by
  rintro ⟨S₁, f₁⟩ hp₁ ⟨S₂, f₂⟩ _ heq
  dsimp only at heq
  have hS : S₁ = S₂ := by
    rw [← image_fst_permLayerTriangle π S₁ f₁, heq, image_fst_permLayerTriangle]
  subst hS
  have hc : S₁.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).1).2
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
  have hmem : (k, permCompleteEdge (π k)⁻¹ f₁) ∈ permLayerTriangle π S₁ f₂ := by
    rw [← heq, mem_permLayerTriangle]
    exact ⟨hk, permCompleteEdge_apply_inv (π k) f₁⟩
  have hf := (mem_permLayerTriangle.mp hmem).2
  rw [permCompleteEdge_apply_inv] at hf
  exact Prod.ext rfl hf

private lemma permLayerTriangle_mem_cliqueFinset {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n))
    {S : Finset (Fin m)} (hS : S.card = 3) (f : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    permLayerTriangle π S f ∈ (auxGraph π).cliqueFinset 3 := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  refine ⟨fun u hu v hv huv ↦ ?_, by rw [permLayerTriangle_def, Finset.card_map, hS]⟩
  obtain ⟨_, hu2⟩ := mem_permLayerTriangle.mp hu
  obtain ⟨_, hv2⟩ := mem_permLayerTriangle.mp hv
  have hπ : permCompleteEdge (π u.1) u.2 = permCompleteEdge (π v.1) v.2 := hu2.trans hv2.symm
  refine auxGraph_adj_of_permCompleteEdge_eq π (fun h1 ↦ huv (Prod.ext h1 ?_)) hπ
  rw [h1] at hπ
  exact permCompleteEdge_inj.mp hπ

/-- Family of $\binom{m}{3} N$ triangles in `auxGraph π` coming from identity-stacking edge
conflicts across $3$-element layer subsets. -/
def idTriangleFinset (m n : ℕ) :
    Finset (Finset (Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet)) :=
  (((Finset.univ : Finset (Fin m)).powersetCard 3) ×ˢ
    (Finset.univ : Finset (⊤ : SimpleGraph (Fin n)).edgeSet)).image
    (fun p ↦ idLayerTriangle p.1 p.2)

theorem idTriangleFinset_def (m n : ℕ) :
    idTriangleFinset m n =
      (((Finset.univ : Finset (Fin m)).powersetCard 3) ×ˢ
        (Finset.univ : Finset (⊤ : SimpleGraph (Fin n)).edgeSet)).image
        (fun p ↦ idLayerTriangle p.1 p.2) := by
  rfl

/-- Every member of `idTriangleFinset m n` is a $3$-clique of `auxGraph π`. -/
theorem idTriangleFinset_subset_cliqueFinset {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    idTriangleFinset m n ⊆ (auxGraph π).cliqueFinset 3 := by
  intro K hK
  rcases Finset.mem_image.mp hK with ⟨⟨S, e⟩, hp, rfl⟩
  exact idLayerTriangle_mem_cliqueFinset π
    (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2 e

/-- `idTriangleFinset m n` has exact cardinality $\binom{m}{3} N$. -/
theorem card_idTriangleFinset (m n : ℕ) :
    (idTriangleFinset m n).card = m.choose 3 * edgeCount n := by
  rw [idTriangleFinset_def, Finset.card_image_of_injOn (injOn_idLayerTriangle m n),
    Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, card_completeEdge_eq_edgeCount]

/-- Family of $\binom{m}{3} N$ triangles in `auxGraph π` coming from $\pi$-stacking edge conflicts
across $3$-element layer subsets. -/
def permTriangleFinset {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    Finset (Finset (Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet)) :=
  (((Finset.univ : Finset (Fin m)).powersetCard 3) ×ˢ
    (Finset.univ : Finset (⊤ : SimpleGraph (Fin n)).edgeSet)).image
    (fun p ↦ permLayerTriangle π p.1 p.2)

theorem permTriangleFinset_def {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    permTriangleFinset π =
      (((Finset.univ : Finset (Fin m)).powersetCard 3) ×ˢ
        (Finset.univ : Finset (⊤ : SimpleGraph (Fin n)).edgeSet)).image
        (fun p ↦ permLayerTriangle π p.1 p.2) := by
  rfl

/-- Every member of `permTriangleFinset π` is a $3$-clique of `auxGraph π`. -/
theorem permTriangleFinset_subset_cliqueFinset {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    permTriangleFinset π ⊆ (auxGraph π).cliqueFinset 3 := by
  intro K hK
  rcases Finset.mem_image.mp hK with ⟨⟨S, f⟩, hp, rfl⟩
  exact permLayerTriangle_mem_cliqueFinset π
    (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2 f

/-- `permTriangleFinset π` has exact cardinality $\binom{m}{3} N$. -/
theorem card_permTriangleFinset {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    (permTriangleFinset π).card = m.choose 3 * edgeCount n := by
  rw [permTriangleFinset_def, Finset.card_image_of_injOn (injOn_permLayerTriangle π),
    Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, card_completeEdge_eq_edgeCount]

private def overlapTriples {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    Finset (Finset (Fin m) × (⊤ : SimpleGraph (Fin n)).edgeSet) :=
  (((Finset.univ : Finset (Fin m)).powersetCard 3) ×ˢ
    (Finset.univ : Finset (⊤ : SimpleGraph (Fin n)).edgeSet)).filter
    (fun p ↦ ∀ a ∈ p.1, ∀ b ∈ p.1, permCompleteEdge (π a) p.2 = permCompleteEdge (π b) p.2)

private lemma image_overlapTriples_eq_inter {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    (overlapTriples π).image (fun p ↦ idLayerTriangle p.1 p.2) =
      idTriangleFinset m n ∩ permTriangleFinset π := by
  ext K
  simp only [Finset.mem_image, overlapTriples, Finset.mem_filter, Finset.mem_product,
    Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_univ, and_true,
    Finset.mem_inter, idTriangleFinset_def, permTriangleFinset_def]
  constructor
  · rintro ⟨⟨S, e⟩, ⟨hS, hcol⟩, rfl⟩
    dsimp only at hS hcol ⊢
    refine ⟨⟨(S, e), hS, rfl⟩, ?_⟩
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    refine ⟨(S, permCompleteEdge (π a₀) e), hS, ?_⟩
    ext v
    rw [mem_permLayerTriangle, mem_idLayerTriangle]
    refine ⟨fun ⟨hv1, hv2⟩ ↦ ⟨hv1, ?_⟩, fun ⟨hv1, hv2⟩ ↦ ⟨hv1, ?_⟩⟩
    · exact permCompleteEdge_inj.mp (hv2.trans (hcol a₀ ha₀ v.1 hv1))
    · rw [hv2, hcol v.1 hv1 a₀ ha₀]
  · rintro ⟨⟨⟨S, e⟩, hS, rfl⟩, ⟨⟨S', f⟩, _, heq⟩⟩
    dsimp only at hS heq ⊢
    have hSS' : S = S' := by
      rw [← image_fst_idLayerTriangle S e, ← heq, image_fst_permLayerTriangle]
    subst hSS'
    refine ⟨(S, e), ⟨hS, fun a ha b hb ↦ ?_⟩, rfl⟩
    have ha' : (a, e) ∈ permLayerTriangle π S f := by
      rw [heq, mem_idLayerTriangle]
      exact ⟨ha, rfl⟩
    have hb' : (b, e) ∈ permLayerTriangle π S f := by
      rw [heq, mem_idLayerTriangle]
      exact ⟨hb, rfl⟩
    exact (mem_permLayerTriangle.mp ha').2.trans (mem_permLayerTriangle.mp hb').2.symm

/-- Structural characterization of double-counted triangles: `K` belongs to both
`idTriangleFinset m n` and `permTriangleFinset π` iff `K = idLayerTriangle S e` for a unique pair
`(S, e)` consisting of a $3$-element layer subset `S` and an edge `e` mapped to the same final edge
by `π a` for all `a ∈ S`. -/
theorem mem_idTriangleFinset_inter_permTriangleFinset_iff {m n : ℕ}
    (π : Fin m → Equiv.Perm (Fin n))
    {K : Finset (Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet)} :
    K ∈ idTriangleFinset m n ∩ permTriangleFinset π ↔
      ∃! p : Finset (Fin m) × (⊤ : SimpleGraph (Fin n)).edgeSet,
        p.1.card = 3 ∧ K = idLayerTriangle p.1 p.2 ∧
          ∀ a ∈ p.1, ∀ b ∈ p.1, permCompleteEdge (π a) p.2 = permCompleteEdge (π b) p.2 := by
  rw [← image_overlapTriples_eq_inter, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpD, hcol⟩
    have hcard : p.1.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hpD).1).2
    refine ⟨p, ⟨hcard, rfl, hcol⟩, fun q ⟨hqcard, hqeq, _⟩ ↦ ?_⟩
    have hqD :
        q ∈ ((Finset.univ : Finset (Fin m)).powersetCard 3) ×ˢ
          (Finset.univ : Finset (⊤ : SimpleGraph (Fin n)).edgeSet) :=
      Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hqcard⟩,
        Finset.mem_univ _⟩
    exact injOn_idLayerTriangle m n hqD hpD hqeq.symm
  · rintro ⟨p, ⟨hcard, rfl, hcol⟩, _⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨?_, hcol⟩, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
      Finset.mem_univ _⟩

private lemma card_inter_triangleFinset_eq_card_overlapTriples {m n : ℕ}
    (π : Fin m → Equiv.Perm (Fin n)) :
    (idTriangleFinset m n ∩ permTriangleFinset π).card = (overlapTriples π).card := by
  rw [← image_overlapTriples_eq_inter]
  exact Finset.card_image_of_injOn
    ((injOn_idLayerTriangle m n).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))

/-- Double-counting upper bound $3 |\mathcal{I}| \le (m - 2)\,\mathrm{wt}(\pi)$ on the intersection
of the identity and $\pi$-stacking triangle families. -/
theorem three_mul_card_inter_triangleFinset_le {m n : ℕ}
    (π : Fin m → Equiv.Perm (Fin n)) :
    3 * (idTriangleFinset m n ∩ permTriangleFinset π).card ≤ (m - 2) * totalWeight π := by
  rw [card_inter_triangleFinset_eq_card_overlapTriples]
  have hlhs :
      6 * (overlapTriples π).card =
        ∑ p ∈ overlapTriples π,
          ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k,
            if k ∈ p.1 ∧ l ∈ p.1 then 1 else 0 := by
    have hp_const :
        ∀ p ∈ overlapTriples π,
          (∑ k : Fin m, ∑ l ∈ Finset.univ.erase k,
            if k ∈ p.1 ∧ l ∈ p.1 then 1 else 0) = 6 := by
      intro p hp
      have hS3 : p.1.card = 3 :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
      have hk_split :
          ∀ k : Fin m,
            (∑ l ∈ Finset.univ.erase k, if k ∈ p.1 ∧ l ∈ p.1 then 1 else 0) =
              if k ∈ p.1 then 2 else 0 := by
        intro k
        by_cases hk : k ∈ p.1
        · simp only [hk, true_and, ite_true]
          rw [← Finset.card_filter]
          have hfeq : (Finset.univ.erase k).filter (· ∈ p.1) = p.1.erase k := by
            ext l
            simp [and_comm]
          rw [hfeq, Finset.card_erase_of_mem hk, hS3]
        · simp [hk]
      simp_rw [hk_split]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        hS3, smul_eq_mul]
    rw [Finset.sum_congr rfl hp_const, Finset.sum_const, smul_eq_mul, mul_comm]
  have hswap :
      (∑ p ∈ overlapTriples π,
          ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k,
            if k ∈ p.1 ∧ l ∈ p.1 then 1 else 0) =
        ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k,
          ((overlapTriples π).filter (fun p ↦ k ∈ p.1 ∧ l ∈ p.1)).card := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.card_filter]
  have hfiber_le :
      ∀ (k : Fin m), ∀ l ∈ Finset.univ.erase k,
        ((overlapTriples π).filter (fun p ↦ k ∈ p.1 ∧ l ∈ p.1)).card ≤
          pairWeight π k l * (m - 2) := by
    intro k l hl
    have hlk : l ≠ k := Finset.ne_of_mem_erase hl
    let target : Finset ((⊤ : SimpleGraph (Fin n)).edgeSet × Finset (Fin m)) :=
      (Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
          permCompleteEdge (π k) e = permCompleteEdge (π l) e) ×ˢ
        (((Finset.univ : Finset (Fin m)).erase k).erase l).powersetCard 1
    have hmaps :
        Set.MapsTo (fun p : Finset (Fin m) × (⊤ : SimpleGraph (Fin n)).edgeSet ↦
            (p.2, (p.1.erase k).erase l))
          (((overlapTriples π).filter (fun p ↦ k ∈ p.1 ∧ l ∈ p.1) : Finset _) : Set _)
          (target : Set _) := by
      rintro ⟨S, e⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hpO, hkS, hlS⟩
      rcases Finset.mem_filter.mp hpO with ⟨hpD, hcol⟩
      have hS3 : S.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hpD).1).2
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hcol k hkS l hlS⟩
      · exact Finset.erase_subset_erase l
          (Finset.erase_subset_erase k (Finset.subset_univ S))
      · have hl_er : l ∈ S.erase k := Finset.mem_erase.mpr ⟨hlk, hlS⟩
        rw [Finset.card_erase_of_mem hl_er, Finset.card_erase_of_mem hkS, hS3]
    have hinj :
        Set.InjOn (fun p : Finset (Fin m) × (⊤ : SimpleGraph (Fin n)).edgeSet ↦
            (p.2, (p.1.erase k).erase l))
          (((overlapTriples π).filter (fun p ↦ k ∈ p.1 ∧ l ∈ p.1) : Finset _) : Set _) := by
      rintro ⟨S₁, e₁⟩ hp₁ ⟨S₂, e₂⟩ hp₂ heq
      rcases Prod.mk.inj heq with ⟨rfl, hTer⟩
      rcases (Finset.mem_filter.mp hp₁).2 with ⟨hk₁, hl₁⟩
      rcases (Finset.mem_filter.mp hp₂).2 with ⟨hk₂, hl₂⟩
      have hrec₁ : insert k (insert l ((S₁.erase k).erase l)) = S₁ := by
        rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hlk, hl₁⟩), Finset.insert_erase hk₁]
      have hrec₂ : insert k (insert l ((S₂.erase k).erase l)) = S₂ := by
        rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hlk, hl₂⟩), Finset.insert_erase hk₂]
      refine Prod.ext ?_ rfl
      rw [← hrec₁, hTer, hrec₂]
    have hcard_le := Finset.card_le_card_of_injOn _ hmaps hinj
    have hcard_target : target.card = pairWeight π k l * (m - 2) := by
      rw [Finset.card_product, ← pairWeight_eq_card_filter_completeEdge,
        Finset.card_powersetCard, Nat.choose_one_right,
        Finset.card_erase_of_mem hl, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_fin]
      rfl
    exact hcard_le.trans_eq hcard_target
  have hsum_le :
      6 * (overlapTriples π).card ≤ 2 * ((m - 2) * totalWeight π) := by
    calc
      6 * (overlapTriples π).card
        ≤ (2 * totalWeight π) * (m - 2) := by
          rw [hlhs, hswap, two_mul_totalWeight, Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum (hfiber_le k)
      _ = 2 * ((m - 2) * totalWeight π) := by ring
  omega

/-- Natural-number form of the sharp triangle lower bound
$m(m - 1)(m - 2)N \le 3 T_\pi + (m - 2)\,\mathrm{wt}(\pi)$, valid unconditionally for all
`m n : ℕ`. -/
theorem mul_edgeCount_le_three_mul_card_cliqueFinset_add {m n : ℕ}
    (π : Fin m → Equiv.Perm (Fin n)) :
    m * (m - 1) * (m - 2) * edgeCount n ≤
      3 * ((auxGraph π).cliqueFinset 3).card + (m - 2) * totalWeight π := by
  have hunion_sub :
      idTriangleFinset m n ∪ permTriangleFinset π ⊆ (auxGraph π).cliqueFinset 3 :=
    Finset.union_subset (idTriangleFinset_subset_cliqueFinset π)
      (permTriangleFinset_subset_cliqueFinset π)
  have hunion_le :
      (idTriangleFinset m n ∪ permTriangleFinset π).card ≤
        ((auxGraph π).cliqueFinset 3).card :=
    Finset.card_le_card hunion_sub
  have hie := Finset.card_union_add_card_inter (idTriangleFinset m n) (permTriangleFinset π)
  rw [card_idTriangleFinset, card_permTriangleFinset] at hie
  have hchoose := six_mul_choose_three m
  have hinter := three_mul_card_inter_triangleFinset_le π
  calc
    m * (m - 1) * (m - 2) * edgeCount n
      = (6 * m.choose 3) * edgeCount n := by rw [hchoose]
    _ = 3 * (m.choose 3 * edgeCount n + m.choose 3 * edgeCount n) := by ring
    _ = 3 * ((idTriangleFinset m n ∪ permTriangleFinset π).card +
          (idTriangleFinset m n ∩ permTriangleFinset π).card) := by rw [hie]
    _ = 3 * (idTriangleFinset m n ∪ permTriangleFinset π).card +
          3 * (idTriangleFinset m n ∩ permTriangleFinset π).card := by ring
    _ ≤ 3 * ((auxGraph π).cliqueFinset 3).card + (m - 2) * totalWeight π :=
      Nat.add_le_add (Nat.mul_le_mul_left 3 hunion_le) hinter

/-- Real lower bound $T_\pi \ge \frac{m(m - 1)(m - 2)}{3} N - \frac{m - 2}{3}\,\mathrm{wt}(\pi)$
on the number of triangles in `auxGraph π`, valid unconditionally for all `m n : ℕ`. -/
theorem cast_card_cliqueFinset_three_auxGraph_ge {m n : ℕ}
    (π : Fin m → Equiv.Perm (Fin n)) :
    ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 3) * (edgeCount n : ℝ) -
        (((m : ℝ) - 2) / 3) * (totalWeight π : ℝ) ≤
      (((auxGraph π).cliqueFinset 3).card : ℝ) := by
  rcases lt_or_ge m 2 with hm2 | hm2
  · have htop : (⊤ : SimpleGraph (Fin m)).edgeFinset = ∅ := by
      ext e
      rcases e with ⟨k, l⟩
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.notMem_empty,
        iff_false]
      intro hadj
      exact hadj.ne (Fin.ext (by omega))
    have hwt : totalWeight π = 0 := by simp [totalWeight_def, htop]
    rw [hwt, Nat.cast_zero, mul_zero, sub_zero]
    interval_cases m <;> simp
  · have hm1 : 1 ≤ m := by omega
    have hR :
        ((m * (m - 1) * (m - 2) * edgeCount n : ℕ) : ℝ) ≤
          ((3 * ((auxGraph π).cliqueFinset 3).card + (m - 2) * totalWeight π : ℕ) : ℝ) := by
      exact_mod_cast mul_edgeCount_le_three_mul_card_cliqueFinset_add π
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_sub hm2,
      Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm2, Nat.cast_one,
      Nat.cast_ofNat, Nat.cast_ofNat] at hR
    linarith

end TriangleBound

/-! ### 5. `[Nontrivial]` Witnesses and Concrete $m = 3, n = 3$ Separation -/

section Witnesses

/-- Whenever $2 \le m$ and $2 \le n$, the auxiliary vertex carrier
`Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet` is `[Nontrivial]`. -/
theorem nontrivial_auxVertex_of_two_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Nontrivial (Fin m × (⊤ : SimpleGraph (Fin n)).edgeSet) := by
  obtain ⟨e⟩ := nonempty_completeEdge_of_two_le hn
  refine ⟨(⟨0, by omega⟩, e), (⟨1, by omega⟩, e), fun h ↦ ?_⟩
  have hfst := (Prod.mk.inj h).1
  simp at hfst

/-- Concrete $9$-vertex auxiliary carrier for $m = 3$ layers on $K_3$. -/
theorem card_auxVertex_three_three :
    Fintype.card (Fin 3 × (⊤ : SimpleGraph (Fin 3)).edgeSet) = 9 := by
  rw [card_auxVertex, edgeCount_def]
  norm_num

/-- For the identity stacking on $m = 3, n = 3$, every layer pair collides on all $3$ edges of
$K_3$, giving $\mathrm{wt}(\mathrm{id}) = 9$. -/
theorem totalWeight_idStacking_three_three :
    totalWeight (idStacking 3 3) = 9 := by
  rw [totalWeight_idStacking, edgeCount_def]
  norm_num

/-- For the identity stacking on $m = 3, n = 3$, `auxGraph (idStacking 3 3)` has $9$ edges. -/
theorem card_edgeFinset_auxGraph_idStacking_three_three :
    (auxGraph (idStacking 3 3)).edgeFinset.card = 9 := by
  rw [card_edgeFinset_auxGraph, totalWeight_idStacking_three_three, edgeCount_def]
  norm_num

/-- Concrete cyclic stacking $\pi = (1, \rho, \rho^2)$ on $m = 3, n = 3$, where
$\rho = (0\,1)(1\,2) = (0\,1\,2) \in \mathfrak{S}_3$ rotates the three vertices of $K_3$. -/
def witnessCyclicStacking : Fin 3 → Equiv.Perm (Fin 3) :=
  fun k ↦ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ^ (k : ℕ)

theorem witnessCyclicStacking_def :
    witnessCyclicStacking =
      fun k : Fin 3 ↦ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ^ (k : ℕ) := by
  rfl

@[simp, grind =]
theorem witnessCyclicStacking_apply (k : Fin 3) :
    witnessCyclicStacking k = (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ^ (k : ℕ) := by
  rfl

/-- Every relative permutation $\pi_k^{-1} \pi_\ell$ ($k \ne \ell$) of `witnessCyclicStacking` is
a $3$-cycle fixing zero edges of $K_3$, so $\mathrm{wt}(\pi) = 0$. -/
theorem totalWeight_witnessCyclicStacking :
    totalWeight witnessCyclicStacking = 0 := by
  rw [totalWeight_eq_sum_lt]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l hl ↦ ?_
  rw [pairWeight_eq_card_filter_completeEdge, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨s, hs⟩ _ hcol
  have hval :
      Sym2.map (witnessCyclicStacking k) s = Sym2.map (witnessCyclicStacking l) s := by
    simpa [val_permCompleteEdge] using congrArg Subtype.val hcol
  have hne : ¬ s.IsDiag := by simpa [SimpleGraph.edgeSet_top] using hs
  have hlt : k < l := (Finset.mem_filter.mp hl).2
  revert hlt hne hval
  rcases s with ⟨u, v⟩
  fin_cases k <;> fin_cases l <;> fin_cases u <;> fin_cases v <;> decide

/-- Eliminating pairwise edge collisions via `witnessCyclicStacking` doubles the auxiliary edge
count on $m = 3, n = 3$ from $9$ to $18$. -/
theorem card_edgeFinset_auxGraph_witnessCyclicStacking :
    (auxGraph witnessCyclicStacking).edgeFinset.card = 18 := by
  rw [card_edgeFinset_auxGraph, totalWeight_witnessCyclicStacking, edgeCount_def]
  norm_num

/-- Strict edge-count separation between `idStacking 3 3` ($9$ edges) and `witnessCyclicStacking`
($18$ edges) on the $9$-vertex auxiliary carrier. -/
theorem card_edgeFinset_auxGraph_idStacking_lt_witnessCyclicStacking :
    (auxGraph (idStacking 3 3)).edgeFinset.card <
      (auxGraph witnessCyclicStacking).edgeFinset.card := by
  rw [card_edgeFinset_auxGraph_idStacking_three_three,
    card_edgeFinset_auxGraph_witnessCyclicStacking]
  norm_num

/-- Active lower bound witness for the triangle inequality: `auxGraph witnessCyclicStacking`
contains at least $6$ triangles. -/
theorem six_le_card_cliqueFinset_auxGraph_witnessCyclicStacking :
    6 ≤ ((auxGraph witnessCyclicStacking).cliqueFinset 3).card := by
  have h := mul_edgeCount_le_three_mul_card_cliqueFinset_add witnessCyclicStacking
  rw [totalWeight_witnessCyclicStacking, edgeCount_def] at h
  have h18 : 3 * (3 - 1) * (3 - 2) * Nat.choose 3 2 = 18 := by norm_num
  rw [h18] at h
  omega

/-- Both adjacency and distinct-vertex non-adjacency occur in `auxGraph witnessCyclicStacking` on
the `[Nontrivial]` $9$-vertex carrier `Fin 3 × (⊤ : SimpleGraph (Fin 3)).edgeSet`. -/
theorem exists_adj_and_not_adj_witnessCyclicStacking :
    (∃ u v : Fin 3 × (⊤ : SimpleGraph (Fin 3)).edgeSet,
      (auxGraph witnessCyclicStacking).Adj u v) ∧
    (∃ u v : Fin 3 × (⊤ : SimpleGraph (Fin 3)).edgeSet,
      u ≠ v ∧ ¬ (auxGraph witnessCyclicStacking).Adj u v) := by
  let e₀₁ : (⊤ : SimpleGraph (Fin 3)).edgeSet := mkCompleteEdge 0 1 (by decide)
  let e₀₂ : (⊤ : SimpleGraph (Fin 3)).edgeSet := mkCompleteEdge 0 2 (by decide)
  refine ⟨⟨(0, e₀₁), (1, e₀₁), auxGraph_adj_of_snd_eq _ (by decide) rfl⟩,
    ⟨(0, e₀₁), (0, e₀₂), ?_, not_auxGraph_adj_of_fst_eq _ rfl⟩⟩
  intro h
  have heq := congrArg Subtype.val ((Prod.mk.inj h).2)
  dsimp only [e₀₁, e₀₂] at heq
  rw [val_mkCompleteEdge, val_mkCompleteEdge] at heq
  exact absurd heq (by decide)

end Witnesses

end Papers.arxiv_2606_31376
