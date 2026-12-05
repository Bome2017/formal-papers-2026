module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Feng, Lu Lu, Tingzeng Wu, "Spectral
   extremal hypergraphs without long Berge cycles", arXiv:2609.25030,
   https://arxiv.org/abs/2609.25030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_25030/README.md.
-/

public import Papers.arxiv_2609_25030.Defs

import PaperLib.Combinatorics.Hypergraph.BergeCycleExtremal
import Mathlib.Analysis.MeanInequalities

/-!
# Sparsity, Bounded-Load Orientations, Elementary Symmetric Bounds, and Cone Links

This module formalizes Section 2 of Lihua Feng, Lu Lu, and Tingzeng Wu, *Spectral extremal
hypergraphs without long Berge cycles* (`arXiv:2609.25030v1`), under standard Lean axioms. It
establishes the connected-component spectral decomposition and Perron eigenvector identities, the
Füredi–Kostochka–Luo hyperedge bound, the hereditary linear sparsity bound and Hall-type
bounded-load hyperedge orientation for Berge-$C_{\ge k}$-free uniform hypergraphs, the sharp
inequality and equality characterization for the `(r - 1)`-st elementary symmetric sum in terms
of `r`-power sums, the Berge `2t`-cycle clone construction in unions of vertex cones, and the
cardinality bound on vertices sharing a restricted link of support size at least `s + 1`.

## Main declarations

- `Papers.arxiv_2609_25030.adjSpectralRadius_eq_sup_components`,
  `Papers.arxiv_2609_25030.exists_connected_component_adjSpectralRadius_eq`,
  `Papers.arxiv_2609_25030.exists_perronVector_polyEval`: connected-component decomposition of
  $\rho(\mathcal{H})$ and Perron eigenvector equation.
- `Papers.arxiv_2609_25030.card_edges_le_furedi_kostochka_luo`,
  `Papers.arxiv_2609_25030.card_edges_induce_le_mul_card`,
  `Papers.arxiv_2609_25030.exists_bounded_assignment`,
  `Papers.arxiv_2609_25030.exists_bounded_orientation`: Füredi–Kostochka–Luo edge bound,
  hereditary edge sparsity $e(\mathcal{H}[U]) \le \binom{k-1}{r} |U|$, Hall bounded-load
  assignment, and bounded-load hyperedge orientation.
- `Papers.arxiv_2609_25030.elemSymm_le_choose_mul_rpow`,
  `Papers.arxiv_2609_25030.elemSymm_eq_choose_mul_rpow_iff`,
  `Papers.arxiv_2609_25030.elemSymmFin_le_choose_mul_rpow`,
  `Papers.arxiv_2609_25030.elemSymmFin_eq_choose_mul_rpow_iff`: sharp upper bound and equality
  criterion for $e_{r-1}(a_1, \dots, a_s)$ in terms of $\sum_{i=1}^s a_i^r$.
- `Papers.arxiv_2609_25030.biUnionVertexCone`,
  `Papers.arxiv_2609_25030.containsBerge_cycleGraph_biUnion_vertexCone`,
  `Papers.arxiv_2609_25030.card_filter_restrictedLink_eq_lt`: Berge `2t`-cycle construction in
  $\bigcup_{i=1}^t (y_i * \mathcal{L})$ and multiplicity bound on large-support restricted links.

## Source correspondence

- Section 2, Eq. (5) and Lemma 2.1 (`SpectraForbiddenLong0819.tex`, lines 344–362):
  `adjSpectralRadius_eq_sup_components`, `exists_connected_component_adjSpectralRadius_eq`,
  `exists_perronVector_polyEval`.
- Section 2, Theorem 2.2 (`SpectraForbiddenLong0819.tex`, lines 366–369):
  `card_edges_le_furedi_kostochka_luo`.
- Section 2, Lemma 2.3 and Eq. (6) (`SpectraForbiddenLong0819.tex`, lines 373–379):
  `card_edges_induce_le_mul_card`.
- Section 2, Lemma 2.4 (`SpectraForbiddenLong0819.tex`, lines 401–412):
  `exists_bounded_assignment`.
- Section 2, Lemma 2.5 (`SpectraForbiddenLong0819.tex`, lines 456–462):
  `exists_bounded_orientation`.
- Section 2, Lemma 2.6 and Eq. (7) (`SpectraForbiddenLong0819.tex`, lines 478–486):
  `elemSymm_le_choose_mul_rpow`, `elemSymm_eq_choose_mul_rpow_iff`,
  `elemSymmFin_le_choose_mul_rpow`, `elemSymmFin_eq_choose_mul_rpow_iff`.
- Section 2, Lemma 2.7 (`SpectraForbiddenLong0819.tex`, lines 519–523):
  `biUnionVertexCone`, `containsBerge_cycleGraph_biUnion_vertexCone`.
- Section 2, Corollary 2.8 (`SpectraForbiddenLong0819.tex`, lines 562–568):
  `card_filter_restrictedLink_eq_lt`.
-/

public section

namespace Papers.arxiv_2609_25030

open Finset SimpleGraph TauCeti

/-! ### Connected components and Perron eigenvectors -/

section ComponentsAndPerron

/-- For `2 ≤ r` on a finite nonempty vertex set `V`, the adjacency-tensor spectral radius
`adjSpectralRadius H` equals the maximum of the component spectral radii
`(H.toHypergraph.induce C).spectralRadius r` over all connected components `C` of
`H.toHypergraph`. -/
theorem adjSpectralRadius_eq_sup_components {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V]
    [Nonempty V] (H : UniformHypergraph r V) :
    let hfin := H.toHypergraph.finite_components (Set.toFinite H.toHypergraph.vertexSet)
    let hne : hfin.toFinset.Nonempty := by
      obtain ⟨v⟩ := ‹Nonempty V›
      exact (Set.Finite.toFinset_nonempty _).mpr
        ⟨H.toHypergraph.componentOf v,
          H.toHypergraph.componentOf_mem_components
            (H.toHypergraph_vertexSet.symm ▸ Set.mem_univ v)⟩
    adjSpectralRadius H =
      hfin.toFinset.sup' hne (fun C ↦ (H.toHypergraph.induce C).spectralRadius r) := by
  rw [adjSpectralRadius_apply]
  exact H.toHypergraph.spectralRadius_eq_sup_components hr H.toHypergraph_vertexSet
    H.isUniform_toHypergraph

private lemma adjSpectralRadius_restrictSubtype_eq_induce {r : ℕ} (hr : 2 ≤ r) {V : Type*}
    [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) (U : Finset V) :
    adjSpectralRadius (H.restrictSubtype U) =
      (H.toHypergraph.induce (U : Set V)).spectralRadius r := by
  rw [adjSpectralRadius_apply,
    ← UniformHypergraph.spectralRadius_mapEmb hr (H.restrictSubtype U)
      (Function.Embedding.subtype (· ∈ U)),
    UniformHypergraph.mapEmb_subtype_restrictSubtype]
  have hAdj : (H.induce U).toHypergraph.adjTensor r =
      (H.toHypergraph.induce (U : Set V)).adjTensor r := by
    ext m
    have hEdge : Set.range m ∈ (H.induce U).toHypergraph.edgeSet ↔
        Set.range m ∈ (H.toHypergraph.induce (U : Set V)).edgeSet := by
      simp only [UniformHypergraph.toHypergraph_edgeSet, Hypergraph.mem_induce_edgeSet_iff,
        Set.mem_ofPred_eq, UniformHypergraph.mem_induce_edges_iff]
      exact ⟨fun ⟨f, ⟨hfH, hfU⟩, hm⟩ ↦ ⟨⟨f, hfH, hm⟩, hm ▸ hfU⟩,
        fun ⟨⟨f, hfH, hm⟩, hmU⟩ ↦ ⟨f, ⟨hfH, Finset.coe_subset.mp (hm.symm ▸ hmU)⟩, hm⟩⟩
    rw [Hypergraph.adjTensor_apply, Hypergraph.adjTensor_apply]
    exact congrArg (fun p : Prop ↦ @ite ℝ p (Classical.propDecidable p) _ _) (propext hEdge)
  rw [Hypergraph.spectralRadius_def, Hypergraph.spectralRadius_def, hAdj]

private lemma isConnected_restrictSubtype_of_mem_components {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) {C : Set V} (hC : C ∈ H.toHypergraph.components) {U : Finset V}
    (hUC : (U : Set V) = C) (hclosed : ∀ e ∈ H.edges, (∃ v ∈ e, v ∈ U) → e ⊆ U) :
    (H.restrictSubtype U).toHypergraph.IsConnected := by
  have hCne : C.Nonempty := H.toHypergraph.nonempty_of_mem_components hC
  have hUne : U.Nonempty := by rw [← Finset.coe_nonempty, hUC]; exact hCne
  obtain ⟨u₀, hu₀⟩ := hUne
  refine ⟨⟨⟨u₀, hu₀⟩, by simp⟩, fun u _ v _ ↦ ?_⟩
  rcases Hypergraph.mem_components_iff.mp hC with ⟨w₀, _, rfl⟩
  have huC : u.1 ∈ H.toHypergraph.componentOf w₀ := hUC ▸ u.2
  have hvC : v.1 ∈ H.toHypergraph.componentOf w₀ := hUC ▸ v.2
  have huv : H.toHypergraph.VertReachable u.1 v.1 :=
    (Hypergraph.mem_componentOf_iff.mp huC).symm.trans (Hypergraph.mem_componentOf_iff.mp hvC)
  have hlift : ∀ {a b : V}, Relation.ReflTransGen H.toHypergraph.Adj a b → ∀ haU : a ∈ U,
      ∃ hbU : b ∈ U,
        Relation.ReflTransGen (H.restrictSubtype U).toHypergraph.Adj ⟨a, haU⟩ ⟨b, hbU⟩ := by
    intro a b hab
    induction hab with
    | refl => exact fun haU ↦ ⟨haU, .refl⟩
    | @tail c b _ hadj ih =>
      intro haU
      obtain ⟨hcU, hpath⟩ := ih haU
      rcases hadj with ⟨e, heE, hce, hbe⟩
      rw [UniformHypergraph.toHypergraph_edgeSet] at heE
      rcases heE with ⟨e₀, he₀H, rfl⟩
      have he₀U : e₀ ⊆ U := hclosed e₀ he₀H ⟨c, hce, hcU⟩
      have hbU : b ∈ U := he₀U hbe
      let eU : Finset U := U.attach.filter fun z ↦ z.1 ∈ e₀
      have heU_map : eU.map (Function.Embedding.subtype (· ∈ U)) = e₀ := by
        ext z
        simp only [eU, mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coe_subtype,
          Subtype.exists]
        exact ⟨fun ⟨_, _, hz, rfl⟩ ↦ hz, fun hz ↦ ⟨z, he₀U hz, hz, rfl⟩⟩
      have heU_mem : (eU : Set U) ∈ (H.restrictSubtype U).toHypergraph.edgeSet :=
        UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
          (UniformHypergraph.mem_restrictSubtype_edges_iff.mpr (heU_map.symm ▸ he₀H))
      have hadjU : (H.restrictSubtype U).toHypergraph.Adj ⟨c, hcU⟩ ⟨b, hbU⟩ :=
        ⟨(eU : Set U), heU_mem,
          mem_coe.mpr (mem_filter.mpr ⟨mem_attach _ _, hce⟩),
          mem_coe.mpr (mem_filter.mpr ⟨mem_attach _ _, hbe⟩)⟩
      exact ⟨hbU, hpath.tail hadjU⟩
  obtain ⟨hvU, hpath⟩ := hlift huv.2.2 u.2
  refine ⟨by simp, by simp, ?_⟩
  rwa [show (⟨v.1, hvU⟩ : U) = v from Subtype.ext rfl] at hpath

/-- Every finite nonempty `r`-uniform hypergraph `H` (`2 ≤ r`) contains a nonempty vertex subset
`U` closed under incident hyperedges of `H` such that `H.restrictSubtype U` is connected and has
the same `adjSpectralRadius` as `H`. -/
theorem exists_connected_component_adjSpectralRadius_eq {r : ℕ} (hr : 2 ≤ r) {V : Type*}
    [Fintype V] [Nonempty V] [DecidableEq V] (H : UniformHypergraph r V) :
    ∃ U : Finset V, U.Nonempty ∧
      (H.restrictSubtype U).toHypergraph.IsConnected ∧
      adjSpectralRadius (H.restrictSubtype U) = adjSpectralRadius H ∧
      ∀ e ∈ H.edges, (∃ v ∈ e, v ∈ U) → e ⊆ U := by
  have hsup := adjSpectralRadius_eq_sup_components hr H
  dsimp only at hsup
  set hfin := H.toHypergraph.finite_components (Set.toFinite H.toHypergraph.vertexSet)
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact (Set.Finite.toFinset_nonempty _).mpr
      ⟨H.toHypergraph.componentOf v,
        H.toHypergraph.componentOf_mem_components
          (H.toHypergraph_vertexSet.symm ▸ Set.mem_univ v)⟩
  obtain ⟨C, hCS, hCeq⟩ :=
    exists_mem_eq_sup' hne (fun C ↦ (H.toHypergraph.induce C).spectralRadius r)
  have hC : C ∈ H.toHypergraph.components := hfin.mem_toFinset.mp hCS
  let U : Finset V := (Set.toFinite C).toFinset
  have hUC : (U : Set V) = C := Set.Finite.coe_toFinset _
  have hUne : U.Nonempty := by
    rw [← Finset.coe_nonempty, hUC]
    exact H.toHypergraph.nonempty_of_mem_components hC
  have hclosed : ∀ e ∈ H.edges, (∃ v ∈ e, v ∈ U) → e ⊆ U := by
    rintro e he ⟨v, hve, hvU⟩ z hze
    have hvC : v ∈ C := hUC ▸ hvU
    have heSet : (e : Set V) ∈ H.toHypergraph.edgeSet :=
      UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr he
    have hcomp_eq : H.toHypergraph.componentOf v = C := by
      rcases Hypergraph.mem_components_iff.mp hC with ⟨w₀, _, rfl⟩
      exact H.toHypergraph.componentOf_eq_of_mem_components hC hvC
    have hzC : z ∈ C :=
      hcomp_eq ▸ H.toHypergraph.subset_componentOf_of_mem_edgeSet heSet hve hze
    rw [← mem_coe, hUC]
    exact hzC
  refine ⟨U, hUne, isConnected_restrictSubtype_of_mem_components H hC hUC hclosed, ?_, hclosed⟩
  rw [adjSpectralRadius_restrictSubtype_eq_induce hr H U, hUC, ← hCeq, hsup]

/-- **Perron eigenvector and eigen-equation**: for `2 ≤ r` on a finite nonempty vertex set `V`,
there exists `x ∈ Hypermatrix.unitSphereNonneg r V` attaining `polyEval H x =
adjSpectralRadius H`, satisfying `adjSpectralRadius H * x v ^ (r - 1) = ∑ e ∈ H.incEdges v,
vertProd x (e.erase v)` for every `v : V`, and strictly positive in every coordinate whenever
`H.toHypergraph` is connected. -/
theorem exists_perronVector_polyEval {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (H : UniformHypergraph r V) :
    ∃ x ∈ Hypermatrix.unitSphereNonneg r V,
      polyEval H x = adjSpectralRadius H ∧
      (∀ v : V, adjSpectralRadius H * x v ^ (r - 1) =
        ∑ e ∈ H.incEdges v, vertProd x (e.erase v)) ∧
      (H.toHypergraph.IsConnected → ∀ v : V, 0 < x v) := by
  obtain ⟨x, hx_sph, hx_eval, hx_eig, hx_pos⟩ := H.exists_perronVector hr
  refine ⟨x, hx_sph, ?_, fun v ↦ ?_, hx_pos⟩
  · rw [← eval_adjTensor_eq_polyEval (by omega) H x, adjSpectralRadius_apply]
    exact hx_eval
  · rw [adjSpectralRadius_apply, hx_eig v]
    exact sum_congr rfl fun e _ ↦ (vertProd_apply x (e.erase v)).symm

end ComponentsAndPerron

/-! ### Hereditary linear sparsity and bounded-load orientations -/

section SparsityAndOrientation

/-- **Füredi–Kostochka–Luo edge bound**: for `3 ≤ r`, `r + 3 ≤ k`, and `k ≤ Fintype.card V`,
every Berge-$C_{\ge k}$-free `r`-uniform hypergraph `H` on `V` satisfies
`(#H.edges : ℝ) ≤ ((Fintype.card V : ℝ) - 1) / ((k : ℝ) - 2) * ((k - 1).choose r : ℝ)`. -/
theorem card_edges_le_furedi_kostochka_luo {r k : ℕ} (hr : 3 ≤ r) (hrk : r + 3 ≤ k)
    {V : Type*} [Fintype V] (hn : k ≤ Fintype.card V) {H : UniformHypergraph r V}
    (hfree : IsBergeLongCycleFree k H) :
    (#H.edges : ℝ) ≤ ((Fintype.card V : ℝ) - 1) / ((k : ℝ) - 2) * ((k - 1).choose r : ℝ) :=
  UniformHypergraph.card_edges_le_div_mul_choose_of_isBergeFree_cycleGraph hr hrk
    (by omega : 1 ≤ Fintype.card V) ((isBergeLongCycleFree_iff_of_three_le (by omega)).mp hfree)

/-- **Hereditary linear sparsity**: for `3 ≤ r` and `r + 3 ≤ k`, every Berge-$C_{\ge k}$-free
`r`-uniform hypergraph `H` satisfies `#(H.induce U).edges ≤ (k - 1).choose r * #U` for every
finite vertex subset `U`. -/
theorem card_edges_induce_le_mul_card {r k : ℕ} (hr : 3 ≤ r) (hrk : r + 3 ≤ k)
    {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (hfree : IsBergeLongCycleFree k H) (U : Finset V) :
    #(H.induce U).edges ≤ (k - 1).choose r * #U :=
  UniformHypergraph.card_edges_induce_le_of_isBergeFree_cycleGraph hr hrk
    ((isBergeLongCycleFree_iff_of_three_le (by omega)).mp hfree) U

/-- **Hall bounded-load assignment**: if `K : ℕ` and every subfamily `F' ⊆ F` satisfies
`#F' ≤ K * #(B.filter fun b ↦ ∃ e ∈ F', b ∈ e)`, then there exists a map `ψ : F → B` assigning
each `e : F` an element `(ψ e : V) ∈ e.1` with fiber size at most `K` over every `b : B`. -/
theorem exists_bounded_assignment {V : Type*} [DecidableEq V] (F : Finset (Finset V))
    (B : Finset V) {K : ℕ}
    (h : ∀ F' ⊆ F, #F' ≤ K * #(B.filter fun b ↦ ∃ e ∈ F', b ∈ e)) :
    ∃ ψ : F → B, (∀ e : F, (ψ e : V) ∈ e.1) ∧
      ∀ b : B, #(univ.filter fun e : F ↦ ψ e = b) ≤ K :=
  Finset.exists_bounded_load_assignment F B h

/-- **Bounded-load hyperedge orientation**: for `3 ≤ r` and `r + 3 ≤ k`, every
Berge-$C_{\ge k}$-free `r`-uniform hypergraph `H` admits an assignment `φ : H.edges → V` with
`φ e ∈ e.1` for every `e : H.edges` and `#(univ.filter fun e : H.edges ↦ φ e = v) ≤
(k - 1).choose r` for every vertex `v : V`. -/
theorem exists_bounded_orientation {r k : ℕ} (hr : 3 ≤ r) (hrk : r + 3 ≤ k)
    {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (hfree : IsBergeLongCycleFree k H) :
    ∃ φ : H.edges → V, (∀ e : H.edges, φ e ∈ e.1) ∧
      ∀ v : V, #(univ.filter fun e : H.edges ↦ φ e = v) ≤ (k - 1).choose r :=
  UniformHypergraph.exists_bounded_load_orientation hr hrk
    ((isBergeLongCycleFree_iff_of_three_le (by omega)).mp hfree)

end SparsityAndOrientation

/-! ### Sharp inequality for the `(r - 1)`-st elementary symmetric polynomial -/

section ElementarySymmetric

private lemma prod_rpow_eq_rpow_prod {V : Type*} (F : Finset V) (f : V → ℝ)
    (hf : ∀ v ∈ F, 0 ≤ f v) (p : ℝ) :
    (∏ v ∈ F, f v) ^ p = ∏ v ∈ F, f v ^ p := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (mem_insert_self a s)
    have hs0 : ∀ v ∈ s, 0 ≤ f v := fun v hv ↦ hf v (mem_insert_of_mem hv)
    have hprod0 : 0 ≤ ∏ v ∈ s, f v := prod_nonneg hs0
    rw [prod_insert ha, prod_insert ha, Real.mul_rpow ha0 hprod0, ih hs0]

private lemma prod_rpow_div_le_and_eq_iff {r : ℕ} (hr : 2 ≤ r) {V : Type*} {F : Finset V}
    (hF : #F = r - 1) {x : V → ℝ} (hx : ∀ v ∈ F, 0 ≤ x v) :
    ((∏ v ∈ F, x v) ^ ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) ≤
      (1 / ((r - 1 : ℕ) : ℝ)) * ∑ v ∈ F, x v ^ r) ∧
      ((∏ v ∈ F, x v) ^ ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) =
        (1 / ((r - 1 : ℕ) : ℝ)) * ∑ v ∈ F, x v ^ r ↔
        ∀ u ∈ F, ∀ v ∈ F, x u = x v) := by
  set q : ℕ := r - 1
  have hq1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hw_pos : ∀ v ∈ F, (0 : ℝ) < 1 / (q : ℝ) := fun _ _ ↦ by positivity
  have hw_nn : ∀ v ∈ F, (0 : ℝ) ≤ 1 / (q : ℝ) := fun v hv ↦ (hw_pos v hv).le
  have hw_sum : ∑ _ ∈ F, (1 / (q : ℝ)) = 1 := by
    rw [sum_const, hF, nsmul_eq_mul, mul_one_div_cancel hq_pos.ne']
  have hz_nn : ∀ v ∈ F, 0 ≤ x v ^ r := fun v hv ↦ pow_nonneg (hx v hv) r
  have hprod_eq : ∏ v ∈ F, (x v ^ r) ^ (1 / (q : ℝ)) =
      (∏ v ∈ F, x v) ^ ((r : ℝ) / (q : ℝ)) := by
    rw [prod_rpow_eq_rpow_prod F x hx]
    refine prod_congr rfl fun v hv ↦ ?_
    rw [← Real.rpow_natCast (x v) r, ← Real.rpow_mul (hx v hv), mul_one_div]
  rw [← hprod_eq, mul_sum]
  refine ⟨Real.geom_mean_le_arith_mean_weighted F _ _ hw_nn hw_sum hz_nn, ?_⟩
  rw [Real.geom_mean_eq_arith_mean_weighted_iff_of_pos F _ _ hw_pos hw_sum hz_nn]
  refine ⟨fun h u hu v hv ↦ ?_, fun h u hu v hv ↦ congrArg (· ^ r) (h u hu v hv)⟩
  exact pow_left_inj₀ (hx u hu) (hx v hv) (by omega : r ≠ 0) |>.mp (h u hu v hv)

private lemma sum_powersetCard_sum_eq {q : ℕ} (hq : 1 ≤ q) {V : Type*} (S : Finset V)
    (f : V → ℝ) :
    (∑ F ∈ S.powersetCard q, ∑ v ∈ F, f v) =
      (((S.card - 1).choose (q - 1) : ℕ) : ℝ) * ∑ v ∈ S, f v := by
  classical
  have hswap : (∑ F ∈ S.powersetCard q, ∑ v ∈ F, f v) =
      ∑ v ∈ S, ∑ F ∈ (S.powersetCard q).filter (v ∈ ·), f v := by
    have hsub : ∀ F ∈ S.powersetCard q, ∑ v ∈ F, f v =
        ∑ v ∈ S, if v ∈ F then f v else 0 := fun F hF ↦ by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext v
      exact ⟨fun hv ↦ mem_filter.mpr ⟨(mem_powersetCard.mp hF).1 hv, hv⟩,
        fun hv ↦ (mem_filter.mp hv).2⟩
    rw [sum_congr rfl hsub, sum_comm]
    exact sum_congr rfl fun v _ ↦ (sum_filter _ _).symm
  rw [hswap, mul_sum]
  refine sum_congr rfl fun v hvS ↦ ?_
  have hcard_filt : #((S.powersetCard q).filter (v ∈ ·)) = (S.card - 1).choose (q - 1) := by
    have himg : (S.powersetCard q).filter (v ∈ ·) =
        ((S.erase v).powersetCard (q - 1)).image (insert v) := by
      ext F
      simp only [mem_filter, mem_powersetCard, mem_image]
      refine ⟨fun ⟨⟨hFS, hFq⟩, hvF⟩ ↦ ⟨F.erase v, ⟨erase_subset_erase v hFS,
          by rw [card_erase_of_mem hvF, hFq]⟩, insert_erase hvF⟩, ?_⟩
      rintro ⟨G, ⟨hGS, hGq⟩, rfl⟩
      have hvG : v ∉ G := fun h ↦ (mem_erase.mp (hGS h)).1 rfl
      exact ⟨⟨insert_subset hvS (hGS.trans (erase_subset v S)),
        by rw [card_insert_of_notMem hvG, hGq, Nat.sub_add_cancel hq]⟩, mem_insert_self v G⟩
    have hinj : Set.InjOn (insert v) (((S.erase v).powersetCard (q - 1)) : Set (Finset V)) := by
      intro G₁ hG₁ G₂ hG₂ hEq
      have hv₁ : v ∉ G₁ := fun h ↦ (mem_erase.mp ((mem_powersetCard.mp hG₁).1 h)).1 rfl
      have hv₂ : v ∉ G₂ := fun h ↦ (mem_erase.mp ((mem_powersetCard.mp hG₂).1 h)).1 rfl
      have her := congrArg (fun A : Finset V ↦ A.erase v) hEq
      rwa [erase_insert hv₁, erase_insert hv₂] at her
    rw [himg, card_image_of_injOn hinj, card_powersetCard, card_erase_of_mem hvS]
  rw [sum_const, hcard_filt, nsmul_eq_mul]

private lemma choose_div_mul_eq {q s : ℕ} (hq : 1 ≤ q) (hs : q ≤ s) :
    (1 / (q : ℝ)) * (((s - 1).choose (q - 1) : ℕ) : ℝ) = (s.choose q : ℝ) / (s : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (hq.trans hs)
  have hnat : s * (s - 1).choose (q - 1) = s.choose q * q := by
    have h1 := Nat.add_one_mul_choose_eq (s - 1) (q - 1)
    rwa [Nat.sub_add_cancel (hq.trans hs), Nat.sub_add_cancel hq] at h1
  have hreal : (s : ℝ) * (((s - 1).choose (q - 1) : ℕ) : ℝ) = (s.choose q : ℝ) * (q : ℝ) := by
    exact_mod_cast hnat
  rw [one_div_mul_eq_div, div_eq_div_iff hq_pos.ne' hs_pos.ne']
  linarith

private lemma young_div_le_and_eq_iff {r : ℕ} (hr : 2 ≤ r) {b A : ℝ} (hb : 0 ≤ b) (hA : 0 < A) :
    b / (A ^ ((((r - 1 : ℕ) : ℝ) / (r : ℝ)))) ≤
      (((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (b ^ ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) / A) + 1 / (r : ℝ) ∧
      (b / (A ^ ((((r - 1 : ℕ) : ℝ) / (r : ℝ)))) =
        (((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (b ^ ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) / A) + 1 / (r : ℝ) ↔
        b = A ^ ((((r - 1 : ℕ) : ℝ) / (r : ℝ)))) := by
  set q : ℕ := r - 1
  set c : ℝ := A ^ ((q : ℝ) / (r : ℝ))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hqr_pos : (0 : ℝ) < (q : ℝ) / (r : ℝ) := div_pos hq_pos hr_pos
  have hw_sum : (q : ℝ) / (r : ℝ) + 1 / (r : ℝ) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hr_pos.ne']
    exact_mod_cast (show q + 1 = r by omega)
  have hexp_inv : (r : ℝ) / (q : ℝ) * ((q : ℝ) / (r : ℝ)) = 1 := by
    have := hq_pos.ne'; have := hr_pos.ne'; field_simp
  have hexp_inv' : (q : ℝ) / (r : ℝ) * ((r : ℝ) / (q : ℝ)) = 1 := by
    have := hq_pos.ne'; have := hr_pos.ne'; field_simp
  set p₁ : ℝ := b ^ ((r : ℝ) / (q : ℝ)) / A
  have hp₁_nn : 0 ≤ p₁ := div_nonneg (Real.rpow_nonneg hb _) hA.le
  have hp₁_pow : p₁ ^ ((q : ℝ) / (r : ℝ)) * (1 : ℝ) ^ (1 / (r : ℝ)) = b / c := by
    rw [Real.one_rpow, mul_one, Real.div_rpow (Real.rpow_nonneg hb _) hA.le,
      ← Real.rpow_mul hb, hexp_inv, Real.rpow_one]
  have hle := Real.geom_mean_le_arith_mean2_weighted hqr_pos.le (by positivity)
    hp₁_nn zero_le_one hw_sum
  rw [hp₁_pow, mul_one] at hle
  refine ⟨hle, ?_⟩
  have heq_iff := Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hqr_pos (by positivity)
    hp₁_nn zero_le_one hw_sum
  rw [hp₁_pow, mul_one] at heq_iff
  rw [heq_iff, div_eq_one_iff_eq hA.ne']
  refine ⟨fun hp ↦ ?_, fun hbc ↦ ?_⟩
  · calc b = (b ^ ((r : ℝ) / (q : ℝ))) ^ ((q : ℝ) / (r : ℝ)) := by
          rw [← Real.rpow_mul hb, hexp_inv, Real.rpow_one]
      _ = c := by rw [hp]
  · rw [hbc, ← Real.rpow_mul hA.le, hexp_inv', Real.rpow_one]

private lemma elemSymm_le_and_eq_iff {r : ℕ} (hr : 2 ≤ r) {V : Type*} {S : Finset V}
    (hS : r - 1 ≤ #S) (x : V → ℝ) (hx : ∀ v ∈ S, 0 ≤ x v) :
    (elemSymm (r - 1) S x ≤
      ((#S).choose (r - 1) : ℝ) *
        ((∑ v ∈ S, x v ^ r) / (#S : ℝ)) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ))) ∧
      (elemSymm (r - 1) S x =
        ((#S).choose (r - 1) : ℝ) *
          ((∑ v ∈ S, x v ^ r) / (#S : ℝ)) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ↔
        ∀ u ∈ S, ∀ v ∈ S, x u = x v) := by
  classical
  set q : ℕ := r - 1
  set s : ℕ := #S
  set T : ℝ := ∑ v ∈ S, x v ^ r
  have hq1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (hq1.trans hS)
  have hqr_pos : (0 : ℝ) < (q : ℝ) / (r : ℝ) := div_pos hq_pos hr_pos
  have hconst_imp : (∀ u ∈ S, ∀ v ∈ S, x u = x v) →
      elemSymm q S x = (s.choose q : ℝ) * (T / (s : ℝ)) ^ ((q : ℝ) / (r : ℝ)) := by
    intro hconst
    obtain ⟨v₀, hv₀S⟩ := card_pos.mp (hq1.trans hS)
    have hv₀_nn : 0 ≤ x v₀ := hx v₀ hv₀S
    have hT_eq : T = (s : ℝ) * x v₀ ^ r := by
      rw [show T = ∑ _ ∈ S, x v₀ ^ r from
        sum_congr rfl fun v hv ↦ congrArg (· ^ r) (hconst v hv v₀ hv₀S), sum_const, nsmul_eq_mul]
    have hlhs : elemSymm q S x = (s.choose q : ℝ) * x v₀ ^ q := by
      rw [elemSymm_apply]
      have h1 : ∀ F ∈ S.powersetCard q, ∏ v ∈ F, x v = x v₀ ^ q := fun F hF ↦ by
        rcases mem_powersetCard.mp hF with ⟨hFS, hFq⟩
        rw [show ∏ v ∈ F, x v = ∏ _ ∈ F, x v₀ from
          prod_congr rfl fun v hv ↦ hconst v (hFS hv) v₀ hv₀S, prod_const, hFq]
      rw [sum_congr rfl h1, sum_const, card_powersetCard, nsmul_eq_mul]
    rw [hlhs, hT_eq, mul_div_cancel_left₀ _ hs_pos.ne',
      ← Real.rpow_natCast (x v₀) r, ← Real.rpow_mul hv₀_nn,
      mul_div_cancel₀ _ hr_pos.ne', Real.rpow_natCast]
  have hT_nn : 0 ≤ T := sum_nonneg fun v hv ↦ pow_nonneg (hx v hv) r
  rcases hT_nn.eq_or_lt with hT0 | hT_pos
  · have hsum0 : ∑ v ∈ S, x v ^ r = 0 := hT0.symm
    rw [sum_eq_zero_iff_of_nonneg (fun v hv ↦ pow_nonneg (hx v hv) r)] at hsum0
    have hconst0 : ∀ u ∈ S, ∀ v ∈ S, x u = x v := fun u hu v hv ↦ by
      rw [eq_zero_of_pow_eq_zero (hsum0 u hu), eq_zero_of_pow_eq_zero (hsum0 v hv)]
    exact ⟨(hconst_imp hconst0).le, ⟨fun _ ↦ hconst0, hconst_imp⟩⟩
  · set A : ℝ := T / (s : ℝ)
    have hA_pos : 0 < A := div_pos hT_pos hs_pos
    set c : ℝ := A ^ ((q : ℝ) / (r : ℝ))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hA_pos _
    set M : ℝ := (s.choose q : ℝ)
    have hw_sum : (q : ℝ) / (r : ℝ) + 1 / (r : ℝ) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hr_pos.ne']
      exact_mod_cast (show q + 1 = r by omega)
    have hyoung : ∀ F ∈ S.powersetCard q,
        (∏ v ∈ F, x v) / c ≤
          ((q : ℝ) / (r : ℝ)) * ((∏ v ∈ F, x v) ^ ((r : ℝ) / (q : ℝ)) / A) + 1 / (r : ℝ) :=
      fun F hF ↦ (young_div_le_and_eq_iff hr
        (prod_nonneg fun v hv ↦ hx v ((mem_powersetCard.mp hF).1 hv)) hA_pos).1
    have hamgm_each : ∀ F ∈ S.powersetCard q,
        (∏ v ∈ F, x v) ^ ((r : ℝ) / (q : ℝ)) ≤ (1 / (q : ℝ)) * ∑ v ∈ F, x v ^ r :=
      fun F hF ↦ (prod_rpow_div_le_and_eq_iff hr (mem_powersetCard.mp hF).2
        fun v hv ↦ hx v ((mem_powersetCard.mp hF).1 hv)).1
    have hsum_amgm_rhs :
        (∑ F ∈ S.powersetCard q, (1 / (q : ℝ)) * ∑ v ∈ F, x v ^ r) = M * A := by
      rw [← mul_sum, sum_powersetCard_sum_eq hq1 S, ← mul_assoc, choose_div_mul_eq hq1 hS]
      ring
    have hlin_split :
        (∑ F ∈ S.powersetCard q,
          (((q : ℝ) / (r : ℝ)) * ((∏ v ∈ F, x v) ^ ((r : ℝ) / (q : ℝ)) / A) + 1 / (r : ℝ))) =
          ((q : ℝ) / (r : ℝ)) / A *
            (∑ F ∈ S.powersetCard q, (∏ v ∈ F, x v) ^ ((r : ℝ) / (q : ℝ))) +
            M * (1 / (r : ℝ)) := by
      rw [sum_add_distrib, sum_const, card_powersetCard, nsmul_eq_mul, mul_sum]
      exact congrArg (· + _) (sum_congr rfl fun _ _ ↦ by ring)
    have hlin_top : ((q : ℝ) / (r : ℝ)) / A * (M * A) + M * (1 / (r : ℝ)) = M := by
      have hne : A ≠ 0 := hA_pos.ne'
      calc ((q : ℝ) / (r : ℝ)) / A * (M * A) + M * (1 / (r : ℝ))
          = M * ((q : ℝ) / (r : ℝ) + 1 / (r : ℝ)) := by field_simp
        _ = M := by rw [hw_sum, mul_one]
    have hsum_b_le : ∑ F ∈ S.powersetCard q, (∏ v ∈ F, x v) ^ ((r : ℝ) / (q : ℝ)) ≤ M * A :=
      (sum_le_sum hamgm_each).trans_eq hsum_amgm_rhs
    have hsum_young_le :
        (∑ F ∈ S.powersetCard q,
          (((q : ℝ) / (r : ℝ)) * ((∏ v ∈ F, x v) ^ ((r : ℝ) / (q : ℝ)) / A) + 1 / (r : ℝ))) ≤
          M := by
      linarith [mul_le_mul_of_nonneg_left hsum_b_le (div_nonneg hqr_pos.le hA_pos.le)]
    have hdiv_le : elemSymm q S x / c ≤ M := by
      rw [elemSymm_apply, sum_div]
      exact (sum_le_sum hyoung).trans hsum_young_le
    refine ⟨(div_le_iff₀ hc_pos).mp hdiv_le, ⟨fun hEq ↦ ?_, hconst_imp⟩⟩
    have hdiv_eq : (∑ F ∈ S.powersetCard q, (∏ v ∈ F, x v) / c) = M := by
      rw [← sum_div, ← elemSymm_apply, hEq, mul_div_cancel_right₀ M hc_pos.ne']
    have hyoung_sum_eq :=
      le_antisymm (sum_le_sum hyoung) (hsum_young_le.trans_eq hdiv_eq.symm)
    have hyoung_eq := (sum_eq_sum_iff_of_le hyoung).mp hyoung_sum_eq
    have hcoef_pos : 0 < ((q : ℝ) / (r : ℝ)) / A := div_pos hqr_pos hA_pos
    have hmul_eq :
        ((q : ℝ) / (r : ℝ)) / A *
          (∑ F ∈ S.powersetCard q, (∏ v ∈ F, x v) ^ ((r : ℝ) / (q : ℝ))) =
        ((q : ℝ) / (r : ℝ)) / A * (M * A) := by
      linarith [hyoung_sum_eq.symm.trans hdiv_eq]
    have hamgm_sum_eq := (mul_left_cancel₀ hcoef_pos.ne' hmul_eq).trans hsum_amgm_rhs.symm
    have hamgm_eq := (sum_eq_sum_iff_of_le hamgm_each).mp hamgm_sum_eq
    rcases eq_or_lt_of_le hq1 with hq_eq1 | hq_gt1
    · intro u hu v hv
      have hconst : ∀ F ∈ S.powersetCard q, ∏ w ∈ F, x w = c := fun F hF ↦
        (young_div_le_and_eq_iff hr
          (prod_nonneg fun w hw ↦ hx w ((mem_powersetCard.mp hF).1 hw)) hA_pos).2.mp
          (hyoung_eq F hF)
      have hcu := hconst {u} (mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hu,
        by simp [hq_eq1.symm]⟩)
      have hcv := hconst {v} (mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hv,
        by simp [hq_eq1.symm]⟩)
      rw [prod_singleton] at hcu hcv
      exact hcu.trans hcv.symm
    · intro u hu v hv
      by_cases huv : u = v
      · rw [huv]
      · have hrem_card : q - 2 ≤ #((S.erase u).erase v) := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm huv, hv⟩), card_erase_of_mem hu]; omega
        obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := exists_subset_card_eq hrem_card
        let F : Finset V := insert u (insert v T₀)
        have hvT₀ : v ∉ T₀ := fun h ↦ (mem_erase.mp (hT₀_sub h)).1 rfl
        have huT₀ : u ∉ insert v T₀ := by
          rw [mem_insert, not_or]
          exact ⟨huv, fun h ↦ (mem_erase.mp ((mem_erase.mp (hT₀_sub h)).2)).1 rfl⟩
        have hFS : F ⊆ S := insert_subset hu (insert_subset hv
          (hT₀_sub.trans ((erase_subset _ _).trans (erase_subset _ _))))
        have hFq : #F = q := by
          rw [card_insert_of_notMem huT₀, card_insert_of_notMem hvT₀, hT₀_card]; omega
        have hconstF := (prod_rpow_div_le_and_eq_iff hr hFq
          (fun w hw ↦ hx w (hFS hw))).2.mp (hamgm_eq F (mem_powersetCard.mpr ⟨hFS, hFq⟩))
        exact hconstF u (mem_insert_self u _) v (mem_insert_of_mem (mem_insert_self v _))

/-- **Sharp elementary symmetric sum inequality on finsets**: for `2 ≤ r` and `r - 1 ≤ #S`, every
nonnegative vector `x : V → ℝ` on `S` satisfies
`elemSymm (r - 1) S x ≤ ((#S).choose (r - 1)) * ((∑ v ∈ S, x v ^ r) / #S) ^ ((r - 1) / r)`. -/
theorem elemSymm_le_choose_mul_rpow {r : ℕ} (hr : 2 ≤ r) {V : Type*} {S : Finset V}
    (hS : r - 1 ≤ #S) (x : V → ℝ) (hx : ∀ v ∈ S, 0 ≤ x v) :
    elemSymm (r - 1) S x ≤
      ((#S).choose (r - 1) : ℝ) *
        ((∑ v ∈ S, x v ^ r) / (#S : ℝ)) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) :=
  (elemSymm_le_and_eq_iff hr hS x hx).1

/-- **Equality characterization for `elemSymm_le_choose_mul_rpow`**: for `2 ≤ r` and
`r - 1 ≤ #S`, a nonnegative vector `x : V → ℝ` on `S` attains equality in
`elemSymm_le_choose_mul_rpow` if and only if `x` is constant on `S`. -/
theorem elemSymm_eq_choose_mul_rpow_iff {r : ℕ} (hr : 2 ≤ r) {V : Type*} {S : Finset V}
    (hS : r - 1 ≤ #S) (x : V → ℝ) (hx : ∀ v ∈ S, 0 ≤ x v) :
    elemSymm (r - 1) S x =
      ((#S).choose (r - 1) : ℝ) *
        ((∑ v ∈ S, x v ^ r) / (#S : ℝ)) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ↔
      ∀ u ∈ S, ∀ v ∈ S, x u = x v :=
  (elemSymm_le_and_eq_iff hr hS x hx).2

/-- **Sharp elementary symmetric polynomial bound on `Fin s`**: for `2 ≤ r`, `r - 1 ≤ s`, and
`a : Fin s → ℝ` with `∀ i, 0 ≤ a i`,
`elemSymmFin (r - 1) a ≤ (s.choose (r - 1)) * ((∑ i, a i ^ r) / s) ^ ((r - 1) / r)`. -/
theorem elemSymmFin_le_choose_mul_rpow {r s : ℕ} (hr : 2 ≤ r) (hs : r - 1 ≤ s)
    (a : Fin s → ℝ) (ha : ∀ i, 0 ≤ a i) :
    elemSymmFin (r - 1) a ≤
      (s.choose (r - 1) : ℝ) *
        ((∑ i : Fin s, a i ^ r) / (s : ℝ)) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) := by
  have hS : r - 1 ≤ #(univ : Finset (Fin s)) := by simp [hs]
  simpa [elemSymmFin_def] using elemSymm_le_choose_mul_rpow hr hS a (fun i _ ↦ ha i)

/-- **Equality characterization for `elemSymmFin_le_choose_mul_rpow`**: under `2 ≤ r`,
`r - 1 ≤ s`, and `∀ i, 0 ≤ a i`, equality holds if and only if `a i = a j` for all
`i, j : Fin s`. -/
theorem elemSymmFin_eq_choose_mul_rpow_iff {r s : ℕ} (hr : 2 ≤ r) (hs : r - 1 ≤ s)
    (a : Fin s → ℝ) (ha : ∀ i, 0 ≤ a i) :
    elemSymmFin (r - 1) a =
      (s.choose (r - 1) : ℝ) *
        ((∑ i : Fin s, a i ^ r) / (s : ℝ)) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ↔
      ∀ i j : Fin s, a i = a j := by
  have hS : r - 1 ≤ #(univ : Finset (Fin s)) := by simp [hs]
  simpa [elemSymmFin_def] using elemSymm_eq_choose_mul_rpow_iff hr hS a (fun i _ ↦ ha i)

end ElementarySymmetric

/-! ### Berge cycles in unions of vertex cones and link multiplicity bound -/

section CloneAndLinks

/-- Union $\bigcup_{i} (y_i * \mathcal{L})$ of the vertex cones of `L` over an indexed family of
vertices `y : ι → V` outside `edgeSupport L`, packaged as a `(q' + 1)`-uniform hypergraph. -/
def biUnionVertexCone {q' : ℕ} {V ι : Type*} [Fintype ι] [DecidableEq V]
    (L : UniformHypergraph q' V) (y : ι → V) (hy : ∀ i, y i ∉ edgeSupport L) :
    UniformHypergraph (q' + 1) V where
  edges := univ.biUnion fun i ↦ (vertexCone L (y i) (hy i)).edges
  edge_card f hf := by
    rcases mem_biUnion.mp hf with ⟨i, _, hfi⟩
    exact (vertexCone L (y i) (hy i)).edge_card f hfi

lemma biUnionVertexCone_def {q' : ℕ} {V ι : Type*} [Fintype ι] [DecidableEq V]
    (L : UniformHypergraph q' V) (y : ι → V) (hy : ∀ i, y i ∉ edgeSupport L) :
    (biUnionVertexCone L y hy).edges =
      univ.biUnion fun i ↦ (vertexCone L (y i) (hy i)).edges := by rfl

@[simp, grind =]
lemma mem_biUnionVertexCone_edges_iff {q' : ℕ} {V ι : Type*} [Fintype ι] [DecidableEq V]
    {L : UniformHypergraph q' V} {y : ι → V} {hy : ∀ i, y i ∉ edgeSupport L} {f : Finset V} :
    f ∈ (biUnionVertexCone L y hy).edges ↔
      ∃ i : ι, ∃ e ∈ L.edges, insert (y i) e = f := by
  simp [biUnionVertexCone_def]

private lemma exists_fin_emb_of_dirac {W : Type*} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {t : ℕ} (ht : Fintype.card W = t) (ht3 : 3 ≤ t)
    (hdirac : ∀ u : W, t ≤ 2 * G.degree u) :
    ∃ x : Fin t ↪ W, ∀ i : Fin t,
      G.Adj (x i) (x ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩) := by
  classical
  let IsPath : ∀ m : ℕ, (Fin m ↪ W) → Prop := fun m p ↦
    ∀ (i : ℕ) (hi : i + 1 < m), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)
  obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
  let Lset : Finset ℕ := (range (t + 1)).filter fun m ↦ ∃ p : Fin m ↪ W, IsPath m p
  have h1_mem : 1 ∈ Lset := mem_filter.mpr ⟨mem_range.mpr (by omega),
    ⟨⟨fun _ ↦ w₀, fun a b _ ↦ Subsingleton.elim a b⟩, fun _ hi ↦ by omega⟩⟩
  have hLne : Lset.Nonempty := ⟨1, h1_mem⟩
  obtain ⟨m, hm_mem, hmax_le⟩ : ∃ m ∈ Lset, ∀ k ∈ Lset, k ≤ m :=
    ⟨Lset.max' hLne, max'_mem Lset hLne, fun k hk ↦ le_max' Lset k hk⟩
  have hm_le : m ≤ t := by have := mem_range.mp (mem_filter.mp hm_mem).1; omega
  have hm_ge1 : 1 ≤ m := hmax_le 1 h1_mem
  obtain ⟨p, hp⟩ := (mem_filter.mp hm_mem).2
  have hmax : ∀ M, m < M → ∀ q : Fin M ↪ W, ¬ IsPath M q := by
    intro M hM q hq
    have hMt : M ≤ t := by
      have := Fintype.card_le_of_injective q q.injective
      rw [Fintype.card_fin, ht] at this; exact this
    exact absurd (hmax_le M (mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨q, hq⟩⟩)) (by omega)
  have hleft_mem : ∀ z : W, G.Adj z (p ⟨0, by omega⟩) → z ∈ Set.range p := by
    intro z hzad; by_contra hznot
    let q : Fin (m + 1) ↪ W := ⟨Fin.cases z p,
      Fin.cases (Fin.cases (fun _ ↦ rfl) (fun j h ↦ absurd ⟨j, h.symm⟩ hznot))
        (fun i ↦ Fin.cases (fun h ↦ absurd ⟨i, h⟩ hznot)
          (fun j h ↦ congrArg Fin.succ (p.injective h)))⟩
    refine hmax (m + 1) (by omega) q fun i hi ↦ ?_
    rcases i with _ | i
    · change G.Adj (Fin.cases z p 0) (Fin.cases z p (Fin.succ ⟨0, by omega⟩))
      simpa using hzad
    · change G.Adj (Fin.cases z p (Fin.succ ⟨i, by omega⟩))
        (Fin.cases z p (Fin.succ ⟨i + 1, by omega⟩))
      simpa using hp i (by omega)
  have hright_mem : ∀ z : W, G.Adj (p ⟨m - 1, by omega⟩) z → z ∈ Set.range p := by
    intro z hzad; by_contra hznot
    let qFun : Fin (m + 1) → W := fun k ↦ if hk : k.val < m then p ⟨k.val, hk⟩ else z
    have hq_inj : Function.Injective qFun := by
      intro a b hab; have := a.isLt; have := b.isLt; dsimp only [qFun] at hab
      split_ifs at hab <;> [exact Fin.ext (Fin.mk.inj (p.injective hab));
        exact absurd ⟨_, hab⟩ hznot; exact absurd ⟨_, hab.symm⟩ hznot; exact Fin.ext (by omega)]
    refine hmax (m + 1) (by omega) ⟨qFun, hq_inj⟩ fun i hi ↦ ?_
    change G.Adj (qFun ⟨i, by omega⟩) (qFun ⟨i + 1, hi⟩)
    dsimp only [qFun]
    split_ifs with h1 h2 h2
    · exact hp i h2
    · exact (congrArg (G.Adj · z) (congrArg p (Fin.ext (by dsimp; omega)))).mpr hzad
    · omega
    · omega
  let A : Finset (Fin (m - 1)) := univ.filter fun i ↦
    G.Adj (p ⟨0, by omega⟩) (p ⟨i.val + 1, by omega⟩)
  let B : Finset (Fin (m - 1)) := univ.filter fun i ↦
    G.Adj (p ⟨i.val, by omega⟩) (p ⟨m - 1, by omega⟩)
  have hdeg0 : G.degree (p ⟨0, by omega⟩) ≤ #A := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card (t := A.image fun i : Fin (m - 1) ↦ p ⟨i.val + 1, by omega⟩) ?_).trans
      card_image_le
    intro z hz; rw [mem_neighborFinset] at hz; obtain ⟨k, rfl⟩ := hleft_mem z hz.symm
    have hk0 : k.val ≠ 0 := fun h0 ↦ G.irrefl <| by
      have hk : k = ⟨0, by omega⟩ := Fin.ext h0; rwa [hk] at hz
    exact mem_image.mpr ⟨⟨k.val - 1, by omega⟩,
      mem_filter.mpr ⟨mem_univ _,
        (congrArg (G.Adj (p ⟨0, by omega⟩)) (congrArg p (Fin.ext (by dsimp; omega)))).mpr hz⟩,
      congrArg p (Fin.ext (by dsimp; omega))⟩
  have hm3 : 3 ≤ m := by
    have := hdirac (p ⟨0, by omega⟩)
    have := (card_le_univ A).trans_eq (Fintype.card_fin (m - 1)); omega
  have hdegM : G.degree (p ⟨m - 1, by omega⟩) ≤ #B := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card (t := B.image fun i : Fin (m - 1) ↦ p ⟨i.val, by omega⟩) ?_).trans
      card_image_le
    intro z hz; rw [mem_neighborFinset] at hz; obtain ⟨k, rfl⟩ := hright_mem z hz
    have hkm : k.val ≠ m - 1 := fun hm1 ↦ G.irrefl <| by
      have hk : k = ⟨m - 1, by omega⟩ := Fin.ext hm1; rwa [hk] at hz
    exact mem_image.mpr ⟨⟨k.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, hz.symm⟩, rfl⟩
  have hinter : (A ∩ B).Nonempty := card_pos.mp <| by
    have := hdirac (p ⟨0, by omega⟩); have := hdirac (p ⟨m - 1, by omega⟩)
    have hun := (card_le_univ (A ∪ B)).trans_eq (Fintype.card_fin (m - 1))
    have hsum := card_union_add_card_inter A B; omega
  obtain ⟨i₀, hi₀⟩ := hinter
  have hi₀A := (mem_filter.mp (mem_inter.mp hi₀).1).2
  have hi₀B := (mem_filter.mp (mem_inter.mp hi₀).2).2
  let σFun : Fin m → Fin m := fun k ↦
    ⟨if k.val ≤ i₀.val then i₀.val - k.val else k.val, by have := i₀.isLt; split_ifs <;> omega⟩
  have hσ_inv : ∀ k : Fin m, σFun (σFun k) = k := fun k ↦ by
    ext; have := i₀.isLt; dsimp only [σFun]; split_ifs <;> omega
  let q : Fin m ↪ W := ⟨fun k ↦ p (σFun k),
    fun a b h ↦ by rw [← hσ_inv a, ← hσ_inv b, p.injective h]⟩
  have hq_cyc : ∀ j : Fin m, G.Adj (q j) (q ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro j; have hj := j.isLt; have hi₀_lt := i₀.isLt
    let j' : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    change G.Adj (p (σFun j)) (p (σFun j'))
    by_cases hlast : j.val + 1 = m
    · have hj' : j'.val = 0 := by dsimp [j']; rw [hlast, Nat.mod_self]
      convert hi₀B.symm using 2 <;> (ext; dsimp only [σFun]; split_ifs <;> omega)
    · have hj' : j'.val = j.val + 1 := by dsimp [j']; exact Nat.mod_eq_of_lt (by omega)
      by_cases hlt : j.val < i₀.val
      · convert (hp (i₀.val - 1 - j.val) (by omega)).symm using 2 <;>
          (ext; dsimp only [σFun]; split_ifs <;> omega)
      · by_cases heq : j.val = i₀.val
        · convert hi₀A using 2 <;> (ext; dsimp only [σFun]; split_ifs <;> omega)
        · convert hp j.val (by omega) using 2 <;> (ext; dsimp only [σFun]; split_ifs <;> omega)
  suffices hmt : m = t by subst hmt; exact ⟨q, hq_cyc⟩
  by_contra hne_mt
  have hlt_mt : m < t := by omega
  have hnot_full : (univ \ univ.image q).Nonempty := card_pos.mp <| by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ht,
      card_image_of_injective _ q.injective, card_fin]; omega
  obtain ⟨z, hz_sdiff⟩ := hnot_full
  have hz_out : z ∉ Set.range q := fun ⟨k, hk⟩ ↦
    (mem_sdiff.mp hz_sdiff).2 (mem_image.mpr ⟨k, mem_univ k, hk⟩)
  have hex_cut : ∃ (u : W) (j₀ : Fin m), u ∉ Set.range q ∧ G.Adj u (q j₀) := by
    by_cases hzq : G.Adj z (q ⟨0, by omega⟩)
    · exact ⟨z, ⟨0, by omega⟩, hz_out, hzq⟩
    · have hzq_ne : z ≠ q ⟨0, by omega⟩ := fun h ↦ hz_out ⟨⟨0, by omega⟩, h.symm⟩
      have hsub_u : G.neighborFinset z ∪ G.neighborFinset (q ⟨0, by omega⟩) ⊆
          (univ.erase z).erase (q ⟨0, by omega⟩) := fun w hw ↦ by
        rcases mem_union.mp hw with hwz | hwq <;> rw [mem_neighborFinset] at *
        · exact mem_erase.mpr ⟨fun hEq ↦ hzq (hEq ▸ hwz),
            mem_erase.mpr ⟨(G.ne_of_adj hwz).symm, mem_univ w⟩⟩
        · exact mem_erase.mpr ⟨(G.ne_of_adj hwq).symm,
            mem_erase.mpr ⟨fun hEq ↦ hzq (hEq ▸ hwq.symm), mem_univ w⟩⟩
      have hu_card : #(G.neighborFinset z ∪ G.neighborFinset (q ⟨0, by omega⟩)) ≤ t - 2 := by
        have hc := card_le_card hsub_u
        rw [card_erase_of_mem (mem_erase.mpr ⟨hzq_ne.symm, mem_univ _⟩),
          card_erase_of_mem (mem_univ z), card_univ, ht] at hc; omega
      have hint_ne : (G.neighborFinset z ∩ G.neighborFinset (q ⟨0, by omega⟩)).Nonempty :=
        card_pos.mp <| by
          have h1 := hdirac z; have h2 := hdirac (q ⟨0, by omega⟩)
          rw [← card_neighborFinset_eq_degree] at h1 h2
          have hsum := card_union_add_card_inter (G.neighborFinset z)
            (G.neighborFinset (q ⟨0, by omega⟩)); omega
      obtain ⟨w, hw⟩ := hint_ne
      have hwz : G.Adj z w := (G.mem_neighborFinset z w).mp (mem_inter.mp hw).1
      have hwq : G.Adj (q ⟨0, by omega⟩) w := (G.mem_neighborFinset _ w).mp (mem_inter.mp hw).2
      exact if hw_in : w ∈ Set.range q then
          ⟨z, hw_in.choose, hz_out, hw_in.choose_spec.symm ▸ hwz⟩
        else ⟨w, ⟨0, by omega⟩, hw_in, hwq.symm⟩
  obtain ⟨u, j₀, hu_out, hu_adj⟩ := hex_cut
  let rFun : Fin (m + 1) → W := fun k ↦
    if k.val = 0 then u else q ⟨(j₀.val + (k.val - 1)) % m, Nat.mod_lt _ (by omega)⟩
  have hr_inj : Function.Injective rFun := by
    intro a b hab; have := a.isLt; have := b.isLt; have := j₀.isLt; dsimp only [rFun] at hab
    split_ifs at hab with ha0 hb0 hb0
    · exact Fin.ext (by omega)
    · exact absurd ⟨_, hab.symm⟩ hu_out
    · exact absurd ⟨_, hab⟩ hu_out
    · have hmod : (j₀.val + (a.val - 1)) % m = (j₀.val + (b.val - 1)) % m :=
        Fin.mk.inj (q.injective hab)
      have hval : ∀ x : ℕ, j₀.val ≤ x → x < j₀.val + m →
          x % m = if x < m then x else x - m := fun x _ _ ↦ by
        split_ifs with hx
        · exact Nat.mod_eq_of_lt hx
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hval _ (by omega) (by omega), hval _ (by omega) (by omega)] at hmod
      split_ifs at hmod <;> exact Fin.ext (by omega)
  refine hmax (m + 1) (by omega) ⟨rFun, hr_inj⟩ fun i hi ↦ ?_
  change G.Adj (rFun ⟨i, by omega⟩) (rFun ⟨i + 1, hi⟩)
  dsimp only [rFun]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.sub_self, add_zero]
    exact (congrArg (G.Adj u) (congrArg q (Fin.ext (Nat.mod_eq_of_lt j₀.isLt)))).mpr hu_adj
  · simp only [hi0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    convert hq_cyc ⟨(j₀.val + (i - 1)) % m, Nat.mod_lt _ (by omega)⟩ using 2
    ext; dsimp only; rw [Nat.mod_add_mod]; congr 1; omega

/-- **Cone-clone Berge cycle construction**: let `L` be a `q'`-uniform hypergraph (`2 ≤ q'`) with
at least two hyperedges (`2 ≤ #L.edges`), let `t := #(edgeSupport L)`, and let `y : Fin t ↪ V` be
`t` distinct vertices outside `edgeSupport L`. Then `biUnionVertexCone L y hy` contains a Berge
cycle of length `2 * t`. -/
theorem containsBerge_cycleGraph_biUnion_vertexCone {q' : ℕ} (hq' : 2 ≤ q') {V : Type*}
    [DecidableEq V] (L : UniformHypergraph q' V) (hL : 2 ≤ #L.edges)
    (y : Fin #(edgeSupport L) ↪ V) (hy : ∀ i, y i ∉ edgeSupport L) :
    (biUnionVertexCone L y hy).ContainsBerge (cycleGraph (2 * #(edgeSupport L))) := by
  classical
  let X : Finset V := edgeSupport L
  let t : ℕ := #(edgeSupport L)
  have ht_ge : q' + 1 ≤ t := by
    obtain ⟨e₁, e₂, he₁, he₂, hne⟩ := one_lt_card_iff.mp (by omega : 1 < #L.edges)
    have hc₁ : #e₁ = q' := L.edge_card e₁ he₁
    have hc₂ : #e₂ = q' := L.edge_card e₂ he₂
    have hnot_sub : ¬ e₂ ⊆ e₁ := fun hsub ↦
      hne (eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨z, hze₂, hze₁⟩ := not_subset.mp hnot_sub
    have hins_sub : insert z e₁ ⊆ X := insert_subset (mem_edgeSupport_iff.mpr ⟨e₂, he₂, hze₂⟩)
      (fun w hw ↦ mem_edgeSupport_iff.mpr ⟨e₁, he₁, hw⟩)
    have hins_card : #(insert z e₁) = q' + 1 := by rw [card_insert_of_notMem hze₁, hc₁]
    exact hins_card ▸ card_le_card hins_sub
  have ht3 : 3 ≤ t := by omega
  let Γ : SimpleGraph X :=
    { Adj := fun u v ↦
        u ≠ v ∧ ∃ f₁ ∈ L.edges, ∃ f₂ ∈ L.edges, f₁ ≠ f₂ ∧ u.1 ∈ f₁ ∧ v.1 ∈ f₂
      symm := ⟨fun _ _ ⟨huv, f₁, hf₁, f₂, hf₂, hne, hu₁, hv₂⟩ ↦
        ⟨huv.symm, f₂, hf₂, f₁, hf₁, hne.symm, hv₂, hu₁⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hcardX : Fintype.card X = t := Fintype.card_coe X
  have hdirac : ∀ u : X, t ≤ 2 * Γ.degree u := by
    intro u
    obtain ⟨e, heL, hue⟩ := mem_edgeSupport_iff.mp u.2
    by_cases hmult : ∃ e' ∈ L.edges, e' ≠ e ∧ u.1 ∈ e'
    · rcases hmult with ⟨e', he'L, hne', hue'⟩
      have hfull : Γ.neighborFinset u = univ.erase u := by
        ext v; simp only [mem_neighborFinset, mem_erase, mem_univ, and_true, Γ]
        refine ⟨fun h ↦ h.1.symm, fun hvu ↦ ⟨hvu.symm, ?_⟩⟩
        obtain ⟨f, hfL, hvf⟩ := mem_edgeSupport_iff.mp v.2
        exact if hfe : f = e then ⟨e', he'L, f, hfL, hfe ▸ hne', hue', hvf⟩
          else ⟨e, heL, f, hfL, Ne.symm hfe, hue, hvf⟩
      rw [← card_neighborFinset_eq_degree, hfull, card_erase_of_mem (mem_univ u),
        card_univ, hcardX]
      omega
    · push Not at hmult
      have hex_other : ∃ e' ∈ L.edges, e' ≠ e := by
        obtain ⟨e', he'⟩ := card_pos.mp (by rw [card_erase_of_mem heL]; omega : 0 < _)
        exact ⟨e', mem_of_mem_erase he', (mem_erase.mp he').1⟩
      obtain ⟨e', he'L, hne'⟩ := hex_other
      let Ncomp : Finset X := univ \ Γ.neighborFinset u
      let P : Finset V := Ncomp.map (Function.Embedding.subtype (· ∈ X))
      have hP_card : #P = #Ncomp := card_map _
      have hP_sub_e : P ⊆ e := by
        intro w hw; rcases mem_map.mp hw with ⟨v, hvN, rfl⟩
        by_cases hvu : v = u
        · subst hvu; exact hue
        · have hnot_adj : ¬ Γ.Adj u v := by
            simpa [Ncomp, mem_sdiff, mem_neighborFinset] using hvN
          obtain ⟨f, hfL, hvf⟩ := mem_edgeSupport_iff.mp v.2
          exact if hfe : f = e then hfe ▸ hvf
            else absurd ⟨Ne.symm hvu, e, heL, f, hfL, Ne.symm hfe, hue, hvf⟩ hnot_adj
      have hP_sub_sdiff : P ⊆ X \ e' := by
        intro w hw; rcases mem_map.mp hw with ⟨v, hvN, rfl⟩
        refine mem_sdiff.mpr ⟨v.2, fun hve' ↦ ?_⟩
        by_cases hvu : v = u
        · subst hvu; exact hmult e' he'L hne' hve'
        · have hnot_adj : ¬ Γ.Adj u v := by
            simpa [Ncomp, mem_sdiff, mem_neighborFinset] using hvN
          exact hnot_adj ⟨Ne.symm hvu, e, heL, e', he'L, hne'.symm, hue, hve'⟩
      have he'_sub : e' ⊆ X := fun w hw ↦ mem_edgeSupport_iff.mpr ⟨e', he'L, hw⟩
      have hle1 : #Ncomp ≤ q' := by
        rw [← hP_card, ← L.edge_card e heL]; exact card_le_card hP_sub_e
      have hle2 : #Ncomp ≤ t - q' := by
        rw [← hP_card]
        exact (card_le_card hP_sub_sdiff).trans_eq
          (by rw [card_sdiff_of_subset he'_sub, L.edge_card e' he'L])
      have hpart : #Ncomp + Γ.degree u = t := by
        rw [← card_neighborFinset_eq_degree,
          card_sdiff_of_subset (subset_univ (Γ.neighborFinset u)), card_univ, hcardX]
        have := (card_le_univ (Γ.neighborFinset u)).trans_eq hcardX; omega
      omega
  obtain ⟨x, hx_adj⟩ := exists_fin_emb_of_dirac Γ hcardX ht3 hdirac
  let nextIdx : Fin t → Fin t := fun i ↦ ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩
  have hex_edges : ∀ i : Fin t,
      ∃ f₁ ∈ L.edges, ∃ f₂ ∈ L.edges, f₁ ≠ f₂ ∧ (x i).1 ∈ f₁ ∧ (x (nextIdx i)).1 ∈ f₂ :=
    fun i ↦ (hx_adj i).2
  choose f₁ hf₁L f₂ hf₂L hne_f hmem₁ hmem₂ using hex_edges
  rw [UniformHypergraph.containsBerge_cycleGraph_iff_finRotate (by omega : 3 ≤ 2 * t)]
  let idx : Fin (2 * t) → Fin t := fun m ↦ ⟨m.val / 2, by omega⟩
  let vFun : Fin (2 * t) → V := fun m ↦
    if m.val % 2 = 0 then (x (idx m)).1 else y (idx m)
  have hv_inj : Function.Injective vFun := by
    intro m₁ m₂ hEq; dsimp only [vFun] at hEq
    split_ifs at hEq with hp₁ hp₂ hp₂
    · have hdiv : m₁.val / 2 = m₂.val / 2 := Fin.mk.inj (x.injective (Subtype.ext hEq))
      exact Fin.ext (by omega)
    · have hmem : (x (idx m₁)).1 ∈ edgeSupport L := (x (idx m₁)).2
      rw [hEq] at hmem; exact absurd hmem (hy (idx m₂))
    · have hmem : (x (idx m₂)).1 ∈ edgeSupport L := (x (idx m₂)).2
      rw [← hEq] at hmem; exact absurd hmem (hy (idx m₁))
    · have hdiv : m₁.val / 2 = m₂.val / 2 := Fin.mk.inj (y.injective hEq)
      exact Fin.ext (by omega)
  let baseEdge : Fin (2 * t) → Finset V := fun m ↦
    if m.val % 2 = 0 then f₁ (idx m) else f₂ (idx m)
  let eSet : Fin (2 * t) → Finset V := fun m ↦ insert (y (idx m)) (baseEdge m)
  have hbase_mem : ∀ m : Fin (2 * t), baseEdge m ∈ L.edges := fun m ↦ by
    dsimp only [baseEdge]; split_ifs; exacts [hf₁L _, hf₂L _]
  have he_mem : ∀ m : Fin (2 * t), eSet m ∈ (biUnionVertexCone L y hy).edges := fun m ↦
    mem_biUnionVertexCone_edges_iff.mpr ⟨idx m, baseEdge m, hbase_mem m, rfl⟩
  have hsdiff_cone : ∀ (i : Fin t) {g : Finset V}, g ∈ L.edges →
      insert (y i) g \ X = {y i} ∧ (insert (y i) g).erase (y i) = g := by
    intro i g hgL
    have hgX : g ⊆ X := fun w hw ↦ mem_edgeSupport_iff.mpr ⟨g, hgL, hw⟩
    refine ⟨?_, erase_insert fun h ↦ hy i (hgX h)⟩
    ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨hw, hwX⟩ ↦ hw.resolve_right fun hwg ↦ hwX (hgX hwg),
      fun hwy ↦ ⟨Or.inl hwy, hwy ▸ hy i⟩⟩
  have he_inj : Function.Injective (fun m : Fin (2 * t) ↦ (⟨eSet m, he_mem m⟩ :
      (biUnionVertexCone L y hy).edges)) := by
    intro m₁ m₂ hEq
    have hset : eSet m₁ = eSet m₂ := Subtype.mk.inj hEq
    have hsing : ({y (idx m₁)} : Finset V) = {y (idx m₂)} := by
      rw [← (hsdiff_cone (idx m₁) (hbase_mem m₁)).1, ← (hsdiff_cone (idx m₂) (hbase_mem m₂)).1]
      exact congrArg (· \ X) hset
    have hy_eq : y (idx m₁) = y (idx m₂) := mem_singleton.mp (hsing ▸ mem_singleton_self _)
    have hidx : idx m₁ = idx m₂ := y.injective hy_eq
    have hbase : baseEdge m₁ = baseEdge m₂ := by
      rw [← (hsdiff_cone (idx m₁) (hbase_mem m₁)).2, ← (hsdiff_cone (idx m₂) (hbase_mem m₂)).2]
      change (eSet m₁).erase (y (idx m₁)) = (eSet m₂).erase (y (idx m₂))
      rw [hset, hy_eq]
    dsimp only [baseEdge] at hbase; rw [hidx] at hbase
    have hdiv : m₁.val / 2 = m₂.val / 2 := Fin.mk.inj hidx
    split_ifs at hbase <;> [exact Fin.ext (by omega); exact absurd hbase (hne_f _);
      exact absurd hbase.symm (hne_f _); exact Fin.ext (by omega)]
  refine ⟨⟨vFun, hv_inj⟩, ⟨fun m ↦ ⟨eSet m, he_mem m⟩, he_inj⟩, fun m ↦ ?_⟩
  have hrot_val : (finRotate (2 * t) m).val = (m.val + 1) % (2 * t) := by
    obtain ⟨n, hn⟩ : ∃ n, 2 * t = n + 1 := ⟨2 * t - 1, by omega⟩
    have hone : (1 : Fin (n + 1)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n + 1)
    revert m; rw [hn]; intro m; rw [finRotate_apply, Fin.val_add, hone]
  have hm_lt := m.isLt
  change vFun m ∈ eSet m ∧ vFun (finRotate (2 * t) m) ∈ eSet m
  by_cases hp : m.val % 2 = 0
  · have hrot_eq : (finRotate (2 * t) m).val = m.val + 1 := by
      rw [hrot_val, Nat.mod_eq_of_lt (by omega)]
    have hrot_odd : (finRotate (2 * t) m).val % 2 ≠ 0 := by omega
    have hrot_idx : idx (finRotate (2 * t) m) = idx m := Fin.ext (by dsimp [idx]; omega)
    simp only [vFun, eSet, baseEdge, hp, ↓reduceIte, hrot_odd, hrot_idx]
    exact ⟨mem_insert_of_mem (hmem₁ (idx m)), mem_insert_self _ _⟩
  · simp only [vFun, eSet, baseEdge, hp, ↓reduceIte]
    refine ⟨mem_insert_self _ _, ?_⟩
    by_cases hlast : m.val + 1 = 2 * t
    · have hrot0 : (finRotate (2 * t) m).val = 0 := by rw [hrot_val, hlast, Nat.mod_self]
      have hrot_even : (finRotate (2 * t) m).val % 2 = 0 := by omega
      have hrot_idx : idx (finRotate (2 * t) m) = nextIdx (idx m) := by
        ext; dsimp only [idx, nextIdx]
        rw [hrot0, show m.val / 2 + 1 = t by omega, Nat.mod_self]
      simp only [hrot_even, ↓reduceIte, hrot_idx]
      exact mem_insert_of_mem (hmem₂ (idx m))
    · have hrot_eq : (finRotate (2 * t) m).val = m.val + 1 := by
        rw [hrot_val, Nat.mod_eq_of_lt (by omega)]
      have hrot_even : (finRotate (2 * t) m).val % 2 = 0 := by omega
      have hrot_idx : idx (finRotate (2 * t) m) = nextIdx (idx m) := by
        ext; dsimp only [idx, nextIdx]
        rw [hrot_eq, Nat.mod_eq_of_lt (by omega : m.val / 2 + 1 < t)]; omega
      simp only [hrot_even, ↓reduceIte, hrot_idx]
      exact mem_insert_of_mem (hmem₂ (idx m))

/-- **Multiplicity bound for large-support restricted links**: let `3 ≤ r`, `r - 1 ≤ s`, and
`k = 2 * s + 1` or `k = 2 * s + 2`. If `H` is Berge-$C_{\ge k}$-free, `X : Finset V`, and
`L : UniformHypergraph (r - 1) V` has all hyperedges contained in `X` and support of size
`s + 1 ≤ #(edgeSupport L)`, then strictly fewer than `#(edgeSupport L)` vertices `y ∈ univ \ X`
satisfy `(restrictedLink H X y).edges = L.edges`. -/
theorem card_filter_restrictedLink_eq_lt {r s k : ℕ} (hr : 3 ≤ r) (hs : r - 1 ≤ s)
    (hk : k = 2 * s + 1 ∨ k = 2 * s + 2) {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (hfree : IsBergeLongCycleFree k H)
    (X : Finset V) (L : UniformHypergraph (r - 1) V)
    (hLX : ∀ e ∈ L.edges, e ⊆ X) (hsupp : s + 1 ≤ #(edgeSupport L)) :
    #((univ \ X).filter fun y ↦ (restrictedLink H X y).edges = L.edges) < #(edgeSupport L) := by
  let t : ℕ := #(edgeSupport L)
  let YL : Finset V := (univ \ X).filter fun y ↦ (restrictedLink H X y).edges = L.edges
  by_contra hge
  have ht_le : t ≤ #YL := Nat.le_of_not_lt hge
  have hsupp_sub : edgeSupport L ⊆ X := fun v hv ↦ by
    rcases mem_edgeSupport_iff.mp hv with ⟨e, heL, hve⟩; exact hLX e heL hve
  have hL2 : 2 ≤ #L.edges := by
    by_contra hlt2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : #L.edges ≤ 1) with h0 | h1
    · rw [card_eq_zero] at h0
      have hemp : edgeSupport L = ∅ := by simp [edgeSupport_def, h0]
      have ht0 : t = 0 := by simp [t, hemp]
      omega
    · obtain ⟨e, he_eq⟩ := card_eq_one.mp h1
      have heL : e ∈ L.edges := he_eq ▸ mem_singleton_self e
      have hsup_eq : edgeSupport L = e := by simp [edgeSupport_def, he_eq]
      have ht_eq : t = r - 1 := by simp [t, hsup_eq, L.edge_card e heL]
      omega
  obtain ⟨Y', hY'sub, hY'card⟩ := exists_subset_card_eq ht_le
  let eFin : Fin t ≃ Y' :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe Y').trans hY'card)).symm
  let y : Fin t ↪ V := eFin.toEmbedding.trans (Function.Embedding.subtype (· ∈ Y'))
  have hy_mem : ∀ i : Fin t, y i ∈ YL := fun i ↦ hY'sub (eFin i).2
  have hy_notX : ∀ i : Fin t, y i ∉ X := fun i ↦ (mem_sdiff.mp (mem_filter.mp (hy_mem i)).1).2
  have hy_link : ∀ i : Fin t, (restrictedLink H X (y i)).edges = L.edges :=
    fun i ↦ (mem_filter.mp (hy_mem i)).2
  have hy_notSupp : ∀ i : Fin t, y i ∉ edgeSupport L := fun i h ↦ hy_notX i (hsupp_sub h)
  have hberge := containsBerge_cycleGraph_biUnion_vertexCone (by omega : 2 ≤ r - 1) L hL2 y
    hy_notSupp
  have hsub_H : (biUnionVertexCone L y hy_notSupp).edges ⊆ H.edges := by
    intro f hf
    rcases mem_biUnionVertexCone_edges_iff.mp hf with ⟨i, e, heL, rfl⟩
    rw [← hy_link i] at heL
    exact ((mem_restrictedLink_edges_iff_of_notMem (hy_notX i)).mp heL).2
  have h2t_ge_3 : 3 ≤ 2 * t := by omega
  obtain ⟨vEmb, eEmb, hinc⟩ :=
    (UniformHypergraph.containsBerge_cycleGraph_iff_finRotate h2t_ge_3).mp hberge
  have hbergeH : H.ContainsBerge (cycleGraph (2 * t)) :=
    (UniformHypergraph.containsBerge_cycleGraph_iff_finRotate h2t_ge_3).mpr
      ⟨vEmb, ⟨fun m ↦ ⟨(eEmb m).1, hsub_H (eEmb m).2⟩,
        fun m₁ m₂ h ↦ eEmb.injective (Subtype.ext (Subtype.mk.inj h))⟩, hinc⟩
  exact UniformHypergraph.isBergeFree_iff.mp
    (isBergeLongCycleFree_iff.mp hfree (2 * t) h2t_ge_3 (by omega)) hbergeH

end CloneAndLinks

end Papers.arxiv_2609_25030
