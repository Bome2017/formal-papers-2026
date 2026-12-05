module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.TwoDimAdmissibility
public import PaperLib.Combinatorics.SimplePolytope.Basic
public import PaperLib.Combinatorics.SimplePolytope.Homeomorph
public import PaperLib.Combinatorics.SimplePolytope.NormalFan

/-!
# Polytope Face Lattices, 1-Skeletons, and Pivot Connectedness

This module formalizes the geometric-combinatorial polytope skeleton infrastructure of Sections 1
and 3 of Sandro M. Roch, *Signotopes Induce Unique Sink Orientations on Grids*
(`arXiv:2604.04097v1`):

1. **Product-of-simplices face lattice and subgrid correspondence** (Section 1, lines 68–79,
   Figure 1 `\label{fig:simplex_products}`): `combPolytopeOfGeom`, `prodSimplexCombPolytope`,
   simplicity (`isSimpleCombPolytope_prodSimplexCombPolytope`), Figure 1 (`fig1Delta1xDelta2`,
   `fig1Delta1xDelta2_dim_and_facets`), and the order-reversing bijection `faceSubgridEquiv`
   between faces of `prodSimplex n` and subgrids of `simplexGrid n`.
2. **Skeleton graph, simplex pivots, and face orientations** (Sections 1 & 3): `polytopeSkeleton`,
   `vertexActiveEquiv`, `existsUnique_edge_neighbor`, `exists_adj_dotProduct_lt`,
   `faceSet_skeleton_connected`, `PolytopeOrientation`, `IsAcyclicPolytopeOrientation`,
   `IsSinkOnFace`, and `IsSourceOnFace`.

## Source correspondence

* Section 1, lines 64–79 & Figure 1: `prodSimplexCombPolytope`,
  `fig1Delta1xDelta2`, `fig1Delta1xDelta2_dim_and_facets`, `simplexGrid`, `faceSubgridEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset
open scoped Matrix
/-! ### 1. Product-of-simplices face lattice, Figure 1, and subgrid correspondence -/
/-- The combinatorial polytope nerve associated to a geometric facet $H$-polytope `P` in `ℝᵈ`. -/
noncomputable def combPolytopeOfGeom {F : Type*} [Fintype F] {d : ℕ}
    (P : GeomHPolytope F d) : CombPolytope F where
  dim := d
  nerve := P.geomNerve
@[simp]
theorem dim_combPolytopeOfGeom {F : Type*} [Fintype F] {d : ℕ} (P : GeomHPolytope F d) :
    (combPolytopeOfGeom P).dim = d := rfl
@[simp]
theorem mem_combPolytopeOfGeom_nerve_iff {F : Type*} [Fintype F] {d : ℕ}
    {P : GeomHPolytope F d} {σ : Finset F} :
    σ ∈ (combPolytopeOfGeom P).nerve ↔ (P.faceSet σ).Nonempty :=
  GeomHPolytope.mem_geomNerve_iff
/-- The combinatorial product of simplices $\prod_{i < h} \Delta^{n_i}$ on facet index type
`Σ i : Fin h, Fin (n i + 1)` (Section 1, line 68). -/
noncomputable def prodSimplexCombPolytope {h : ℕ} (n : Fin h → ℕ) :
    CombPolytope (Σ i : Fin h, Fin (n i + 1)) :=
  combPolytopeOfGeom (GeomHPolytope.prodSimplex n)
@[simp]
theorem dim_prodSimplexCombPolytope {h : ℕ} (n : Fin h → ℕ) :
    (prodSimplexCombPolytope n).dim = ∑ i, n i := rfl
/-- A facet subset `σ` lies in `(prodSimplexCombPolytope n).nerve` iff no factor `i` has all
`n i + 1` facets contained in `σ`. -/
@[simp]
theorem mem_prodSimplexCombPolytope_nerve_iff {h : ℕ} (n : Fin h → ℕ)
    (σ : Finset (Σ i : Fin h, Fin (n i + 1))) :
    σ ∈ (prodSimplexCombPolytope n).nerve ↔
      ∀ i : Fin h, ¬ ∀ r : Fin (n i + 1), ⟨i, r⟩ ∈ σ :=
  GeomHPolytope.mem_geomNerve_prodSimplex_iff n σ
/-- Every product of positive-dimensional simplices is a simple combinatorial polytope. -/
theorem isSimpleCombPolytope_prodSimplexCombPolytope :
    ∀ {h : ℕ} (n : Fin h → ℕ), (∀ i, 0 < n i) →
      (prodSimplexCombPolytope n).IsSimpleCombPolytope
  | 0, n, _ => by
    have hempty : IsEmpty (Σ i : Fin 0, Fin (n i + 1)) := ⟨fun p ↦ Fin.elim0 p.1⟩
    exact (CombPolytope.isCombEquiv_cubeCombPolytope_zero_of_isEmpty
      (by simp [prodSimplexCombPolytope])
      ((mem_prodSimplexCombPolytope_nerve_iff n ∅).mpr
        fun i ↦ Fin.elim0 i)).symm.isSimpleCombPolytope
          (CombPolytope.isSimpleCombPolytope_cubeCombPolytope 0)
  | h + 1, n, hn => by
    let n' : Fin h → ℕ := fun i ↦ n i.succ
    let f0 : Fin (if n 0 = 0 then 0 else n 0 + 1) ≃ Fin (n 0 + 1) :=
      finCongr (ite_eq_right (hn 0).ne')
    let e : (Fin (if n 0 = 0 then 0 else n 0 + 1) ⊕ Σ i : Fin h, Fin (n' i + 1)) ≃
        Σ i : Fin (h + 1), Fin (n i + 1) :=
      { toFun := Sum.elim (fun r ↦ ⟨0, f0 r⟩) (fun p ↦ ⟨p.1.succ, p.2⟩)
        invFun := fun p ↦ Fin.cases (fun r ↦ Sum.inl (f0.symm r)) (fun i r ↦ Sum.inr ⟨i, r⟩) p.1 p.2
        left_inv := by rintro (r | ⟨i, r⟩) <;> simp [n']
        right_inv := by rintro ⟨i, r⟩; cases i using Fin.cases <;> simp [n'] }
    have hce : CombPolytope.CombEquiv
        ((CombPolytope.simplexCombPolytope (n 0)).prod (prodSimplexCombPolytope n'))
        (prodSimplexCombPolytope n) := by
      refine ⟨e, by simp [n', Fin.sum_univ_succ], ?_⟩
      ext σ
      · simp [n', Fin.sum_univ_succ]
      · rw [CombPolytope.mem_nerve_mapEquiv_iff, CombPolytope.mem_nerve_prod_iff,
          CombPolytope.mem_nerve_simplexCombPolytope_iff, mem_prodSimplexCombPolytope_nerve_iff,
          mem_prodSimplexCombPolytope_nerve_iff, Fin.forall_fin_succ]
        refine and_congr ?_ (forall_congr' fun i ↦ ?_)
        · have hcard : (σ.map e.symm.toEmbedding).toLeft.card =
              (Finset.univ.filter fun r : Fin (n 0 + 1) ↦ (⟨0, r⟩ : Σ i, Fin (n i + 1)) ∈ σ).card :=
            Finset.card_bij (fun r _ ↦ f0 r)
              (fun r hr ↦ by
                simp only [Finset.mem_toLeft, Finset.mem_map, Equiv.coe_toEmbedding] at hr
                rcases hr with ⟨p, hp, hpe⟩
                have hp' : p = ⟨0, f0 r⟩ := by simpa [e] using (Equiv.symm_apply_eq e).mp hpe
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp' ▸ hp⟩)
              (fun _ _ _ _ h ↦ f0.injective h)
              (fun r hr ↦ ⟨f0.symm r, by
                simp only [Finset.mem_toLeft, Finset.mem_map, Equiv.coe_toEmbedding]
                exact ⟨⟨0, r⟩, (Finset.mem_filter.mp hr).2, by simp [e]⟩, f0.apply_symm_apply r⟩)
          rw [hcard]
          refine ⟨fun hle hall ↦ ?_, fun hnot ↦ ?_⟩
          · have huniv : (Finset.univ.filter fun r : Fin (n 0 + 1) ↦
                (⟨0, r⟩ : Σ i, Fin (n i + 1)) ∈ σ) = Finset.univ :=
              Finset.eq_univ_iff_forall.mpr fun r ↦
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall r⟩
            rw [huniv, Finset.card_univ, Fintype.card_fin] at hle; omega
          · have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun huniv ↦
              hnot fun r ↦ by
                have hm : r ∈ Finset.univ.filter
                    (fun r : Fin (n 0 + 1) ↦ (⟨0, r⟩ : Σ i, Fin (n i + 1)) ∈ σ) := by
                  rw [show (Finset.univ.filter fun r : Fin (n 0 + 1) ↦
                    (⟨0, r⟩ : Σ i, Fin (n i + 1)) ∈ σ) = Finset.univ from huniv]
                  exact Finset.mem_univ r
                exact (Finset.mem_filter.mp hm).2)
            rw [Finset.card_univ, Fintype.card_fin] at hlt; omega
        · simp only [Finset.mem_toRight, Finset.mem_map, Equiv.coe_toEmbedding]
          refine not_congr (forall_congr' fun r ↦ ?_)
          refine ⟨fun ⟨p, hp, hpe⟩ ↦ ?_, fun h ↦ ⟨⟨i.succ, r⟩, h, by simp [e]⟩⟩
          have hp' : p = ⟨i.succ, r⟩ := by simpa [e] using (Equiv.symm_apply_eq e).mp hpe
          rwa [← hp']
    exact (hce.isSimpleCombPolytope_iff).mp
      ((CombPolytope.isSimpleCombPolytope_simplexCombPolytope (n 0)).prod
        (isSimpleCombPolytope_prodSimplexCombPolytope n' fun i ↦ hn i.succ))
/-- **Figure 1** (`\label{fig:simplex_products}`, Section 1, lines 70–75): the 3-dimensional
triangular prism $\Delta_1 \times \Delta_2$ with 5 facets. -/
noncomputable def fig1Delta1xDelta2 :
    GeomHPolytope (Σ i : Fin 2, Fin ((![1, 2] : Fin 2 → ℕ) i + 1))
      (∑ i : Fin 2, (![1, 2] : Fin 2 → ℕ) i) :=
  GeomHPolytope.prodSimplex (![1, 2] : Fin 2 → ℕ)
/-- Dimension `3` and facet count `5` of $\Delta_1 \times \Delta_2$ (Figure 1, line 73). -/
theorem fig1Delta1xDelta2_dim_and_facets :
    (∑ i : Fin 2, (![1, 2] : Fin 2 → ℕ) i) = 3 ∧
      Fintype.card (Σ i : Fin 2, Fin ((![1, 2] : Fin 2 → ℕ) i + 1)) = 5 := by
  decide
/-- $\Delta_1 \times \Delta_2$ is a compact simple $H$-polytope in $\mathbb{R}^3$. -/
theorem isCompactSimpleHPolytope_fig1Delta1xDelta2 :
    fig1Delta1xDelta2.IsCompactSimpleHPolytope :=
  GeomHPolytope.isCompactSimpleHPolytope_prodSimplex ![1, 2] fun i ↦ by fin_cases i <;> decide
/-- The full subgrid $\{0, \ldots, n_0\} \times \cdots \times \{0, \ldots, n_{h-1}\}$ associated to
$\prod_{i < h} \Delta^{n_i}$ (Section 1, lines 68, 79). -/
def simplexGrid {h : ℕ} (n : Fin h → ℕ) : Subgrid h where
  blocks i := Finset.range (n i + 1)
  nonempty _ := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)
@[simp]
theorem simplexGrid_blocks {h : ℕ} (n : Fin h → ℕ) (i : Fin h) :
    (simplexGrid n).blocks i = Finset.range (n i + 1) := rfl
/-- Cardinality of each block of `simplexGrid n`. -/
theorem card_simplexGrid_blocks {h : ℕ} (n : Fin h → ℕ) (i : Fin h) :
    #((simplexGrid n).blocks i) = n i + 1 := Finset.card_range _
@[simp]
theorem simplexGrid_polytopeDim {h : ℕ} (n : Fin h → ℕ) :
    (simplexGrid n).polytopeDim = ∑ i, n i := by
  rw [Subgrid.polytopeDim_def]; simp
@[simp]
theorem simplexGrid_gridDim {h : ℕ} (n : Fin h → ℕ) (hn : ∀ i, 0 < n i) :
    (simplexGrid n).gridDim = h := by
  have huniv : ({i : Fin h | 1 < #((simplexGrid n).blocks i)} : Finset (Fin h)) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, card_simplexGrid_blocks, iff_true]
    have hni := hn i; omega
  rw [Subgrid.gridDim_def, huniv, Finset.card_univ, Fintype.card_fin]
/-- The subgrid of `simplexGrid n` corresponding to a nonempty face `σ` of `prodSimplex n`
(Section 1, line 79). -/
def faceSubgrid {h : ℕ} (n : Fin h → ℕ) (σ : Finset (Σ i : Fin h, Fin (n i + 1)))
    (hσ : σ ∈ (GeomHPolytope.prodSimplex n).geomNerve) : Subgrid h where
  blocks i := (Finset.univ.filter fun r : Fin (n i + 1) ↦ ⟨i, r⟩ ∉ σ).image Fin.val
  nonempty i := by
    obtain ⟨r, hr⟩ : ∃ r : Fin (n i + 1), ⟨i, r⟩ ∉ σ := by
      by_contra! hall
      exact (GeomHPolytope.mem_geomNerve_prodSimplex_iff n σ).mp hσ i hall
    exact ⟨r.1, Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩⟩
theorem faceSubgrid_le {h : ℕ} (n : Fin h → ℕ) (σ : Finset (Σ i : Fin h, Fin (n i + 1)))
    (hσ : σ ∈ (GeomHPolytope.prodSimplex n).geomNerve) :
    faceSubgrid n σ hσ ≤ simplexGrid n := by
  intro i x hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact Finset.mem_range.mpr r.2
/-- Polytope dimension formula $\dim F = \sum_i (|S_i| - 1) = (\sum_i n_i) - |\sigma|$
(Section 1, line 79). -/
theorem faceSubgrid_polytopeDim {h : ℕ} (n : Fin h → ℕ)
    (σ : Finset (Σ i : Fin h, Fin (n i + 1)))
    (hσ : σ ∈ (GeomHPolytope.prodSimplex n).geomNerve) :
    (faceSubgrid n σ hσ).polytopeDim = (∑ i, n i) - σ.card := by
  have hblock : ∀ i : Fin h, #((faceSubgrid n σ hσ).blocks i) +
      #(Finset.univ.filter fun r : Fin (n i + 1) ↦ ⟨i, r⟩ ∈ σ) = n i + 1 := fun i ↦ by
    rw [faceSubgrid, Finset.card_image_of_injective _ Fin.val_injective]
    have hsdiff : Finset.univ \ (Finset.univ.filter fun r : Fin (n i + 1) ↦ ⟨i, r⟩ ∈ σ) =
        Finset.univ.filter fun r : Fin (n i + 1) ↦ ⟨i, r⟩ ∉ σ := by
      ext r; simp
    rw [← hsdiff]
    simpa [Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (Finset.univ.filter fun r : Fin (n i + 1) ↦ ⟨i, r⟩ ∈ σ))
  have hsum_in : ∑ i : Fin h, #(Finset.univ.filter fun r : Fin (n i + 1) ↦ ⟨i, r⟩ ∈ σ) =
      σ.card := by
    rw [← Finset.card_sigma]
    exact Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
      (fun _ hp ↦ (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2) (fun _ _ _ _ h ↦ h)
      (fun p hp ↦ ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩, rfl⟩)
  have hsum_tot : ∑ i : Fin h, (#((faceSubgrid n σ hσ).blocks i) +
      #(Finset.univ.filter fun r : Fin (n i + 1) ↦ ⟨i, r⟩ ∈ σ)) = ∑ i : Fin h, (n i + 1) :=
    Finset.sum_congr rfl fun i _ ↦ hblock i
  have hsum_h : ∑ _ : Fin h, (1 : ℕ) = h := by simp
  rw [Finset.sum_add_distrib, hsum_in, Finset.sum_add_distrib, hsum_h] at hsum_tot
  have hsum_sub : ∑ i : Fin h, (#((faceSubgrid n σ hσ).blocks i) - 1) + ∑ _ : Fin h, (1 : ℕ) =
      ∑ i : Fin h, #((faceSubgrid n σ hσ).blocks i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      Nat.sub_add_cancel ((faceSubgrid n σ hσ).one_le_card_blocks i)
  rw [hsum_h] at hsum_sub
  rw [Subgrid.polytopeDim_def]; omega
/-- Order-reversing bijection between faces of `prodSimplex n` and subgrids of `simplexGrid n`
(Section 1, lines 68, 79). -/
noncomputable def faceSubgridEquiv {h : ℕ} (n : Fin h → ℕ) :
    {σ : Finset (Σ i : Fin h, Fin (n i + 1)) // σ ∈ (GeomHPolytope.prodSimplex n).geomNerve} ≃
      {S : Subgrid h // S ≤ simplexGrid n} where
  toFun σ := ⟨faceSubgrid n σ.1 σ.2, faceSubgrid_le n σ.1 σ.2⟩
  invFun S :=
    ⟨Finset.univ.filter fun p : Σ i : Fin h, Fin (n i + 1) ↦ p.2.1 ∉ S.1.blocks p.1,
      (GeomHPolytope.mem_geomNerve_prodSimplex_iff n _).mpr fun i hall ↦ by
        obtain ⟨x, hx⟩ := S.1.nonempty i
        have hxlt := Finset.mem_range.mp (simplexGrid_blocks n i ▸ S.2 i hx)
        exact (Finset.mem_filter.mp (hall ⟨x, hxlt⟩)).2 hx⟩
  left_inv σ := Subtype.ext <| by
    ext ⟨i, r⟩
    simp only [faceSubgrid, Finset.mem_image]
    rw [Finset.mem_filter]
    refine ⟨fun ⟨_, hnot⟩ ↦ ?_, fun hm ↦ ⟨Finset.mem_univ _, fun ⟨r', hr', hval⟩ ↦ ?_⟩⟩
    · by_contra hm
      exact hnot ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
    · rw [Finset.mem_filter] at hr'
      exact hr'.2 (Fin.ext hval ▸ hm)
  right_inv S := Subtype.ext <| Subgrid.ext <| funext fun i ↦ by
    ext x
    simp only [faceSubgrid, Finset.mem_image]
    refine ⟨fun ⟨r, hr, hval⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have hr' := (Finset.mem_filter.mp hr).2
      rw [Finset.mem_filter] at hr'
      exact hval ▸ by_contra fun hnot ↦ hr' ⟨Finset.mem_univ _, hnot⟩
    · have hxlt := Finset.mem_range.mp (simplexGrid_blocks n i ▸ S.2 i hx)
      refine ⟨⟨x, hxlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm ↦ ?_⟩, rfl⟩
      exact (Finset.mem_filter.mp hm).2 hx
theorem faceSubgrid_anti {h : ℕ} (n : Fin h → ℕ)
    {σ τ : Finset (Σ i : Fin h, Fin (n i + 1))}
    (hσ : σ ∈ (GeomHPolytope.prodSimplex n).geomNerve)
    (hτ : τ ∈ (GeomHPolytope.prodSimplex n).geomNerve) (hστ : σ ⊆ τ) :
    faceSubgrid n τ hτ ≤ faceSubgrid n σ hσ := by
  intro i x hx; rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
  exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun hm ↦ (Finset.mem_filter.mp hr).2 (hστ hm)⟩, rfl⟩
/-! ### 2. Skeleton graph, simplex pivots, and Joswig–Kaibel–Körner Theorem 4 -/
/-- The 1-skeleton graph of a facet $H$-polytope `P` in `ℝᵈ`: two distinct vertices are adjacent
iff their active facet sets share `d - 1` facets. -/
noncomputable def polytopeSkeleton {F : Type*} [Fintype F] [DecidableEq F] {d : ℕ}
    (P : GeomHPolytope F d) : SimpleGraph P.vertices where
  Adj u v := u ≠ v ∧ ((P.activeFacets u.1) ∩ (P.activeFacets v.1)).card = d - 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
theorem polytopeSkeleton_adj {F : Type*} [Fintype F] [DecidableEq F] {d : ℕ}
    {P : GeomHPolytope F d} {u v : P.vertices} :
    (polytopeSkeleton P).Adj u v ↔
      u ≠ v ∧ ((P.activeFacets u.1) ∩ (P.activeFacets v.1)).card = d - 1 := Iff.rfl
/-- Bijection between vertices of a compact simple $H$-polytope and `d`-element faces in
`P.geomNerve`. -/
noncomputable def vertexActiveEquiv {F : Type*} [Fintype F] {d : ℕ}
    {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope) :
    P.vertices ≃ {σ : Finset F // σ ∈ P.geomNerve ∧ σ.card = d} where
  toFun u :=
    let hu := GeomHPolytope.mem_vertices_iff.mp u.2
    ⟨P.activeFacets u.1,
      GeomHPolytope.mem_geomNerve_iff.mpr
        ⟨u.1, (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hu.1).mp Finset.Subset.rfl⟩,
      hu.2⟩
  invFun σ := ⟨(hP.faceSet_eq_singleton
      (GeomHPolytope.mem_geomNerve_iff.mp σ.2.1) σ.2.2).choose,
    (hP.faceSet_eq_singleton
      (GeomHPolytope.mem_geomNerve_iff.mp σ.2.1) σ.2.2).choose_spec.1⟩
  left_inv u := Subtype.ext <| by
    dsimp only
    have hu := GeomHPolytope.mem_vertices_iff.mp u.2
    have hmem : u.1 ∈ P.faceSet (P.activeFacets u.1) :=
      (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hu.1).mp Finset.Subset.rfl
    rw [(hP.faceSet_eq_singleton ⟨u.1, hmem⟩ hu.2).choose_spec.2.1] at hmem
    exact (Set.mem_singleton_iff.mp hmem).symm
  right_inv σ := Subtype.ext <|
    (hP.faceSet_eq_singleton
      (GeomHPolytope.mem_geomNerve_iff.mp σ.2.1) σ.2.2).choose_spec.2.2
private lemma span_normals_eq_top {F : Type*} [Fintype F] {d : ℕ} {P : GeomHPolytope F d}
    (hP : P.IsCompactSimpleHPolytope) {τ : Finset F} (hτ : (P.faceSet τ).Nonempty)
    (hcard : τ.card = d) : Submodule.span ℝ (Set.range fun f : τ ↦ P.normal f.1) = ⊤ :=
  Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card (hP.geomSimple τ hτ), Fintype.card_coe, hcard, Module.finrank_fin_fun])
private lemma eq_of_forall_normal_dotProduct_eq {F : Type*} [Fintype F] {d : ℕ}
    {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope) {τ : Finset F}
    (hτ : (P.faceSet τ).Nonempty) (hcard : τ.card = d) {x y : Fin d → ℝ}
    (h : ∀ f ∈ τ, P.normal f ⬝ᵥ x = P.normal f ⬝ᵥ y) : x = y := by
  have hspan := span_normals_eq_top hP hτ hcard
  have hdiff : ∀ z : Fin d → ℝ, z ⬝ᵥ (x - y) = 0 := fun z ↦ by
    have hz : z ∈ Submodule.span ℝ (Set.range fun f : τ ↦ P.normal f.1) := hspan ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem _ hu => obtain ⟨f, rfl⟩ := hu; simp only [dotProduct_sub]; rw [h f.1 f.2, sub_self]
    | zero => simp
    | add _ _ _ _ hu hv => rw [add_dotProduct, hu, hv, add_zero]
    | smul _ _ _ hu => rw [smul_dotProduct, hu, smul_eq_mul, mul_zero]
  have h0 := hdiff (x - y)
  ext i
  have hle : (x - y) i * (x - y) i ≤ 0 := by
    rw [← h0]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg ((x - y) j)) (Finset.mem_univ i)
  exact sub_eq_zero.mp (mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _)))
/-- **Simplex-pivot / 1-face ray lemma**: for any vertex `w` of a compact simple $H$-polytope `P`
and active facet `f ∈ P.activeFacets w`, there exists a unique neighbor `w'` along the edge
`ρ = (P.activeFacets w).erase f`, and for any linear objective `c`, `c ⬝ᵥ w' - c ⬝ᵥ w` is a
negative multiple of `c ⬝ᵥ u ⟨f, hf⟩`. -/
theorem existsUnique_edge_neighbor {F : Type*} [Fintype F] [DecidableEq F] {d : ℕ}
    {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope)
    (w : P.vertices) {f : F} (hf : f ∈ P.activeFacets w.1) :
    ∃! w' : P.vertices, (polytopeSkeleton P).Adj w w' ∧
      P.activeFacets w.1 ∩ P.activeFacets w'.1 = (P.activeFacets w.1).erase f ∧
      ∀ (c : Fin d → ℝ) (u : P.activeFacets w.1 → (Fin d → ℝ)),
        (∀ a b : P.activeFacets w.1, P.normal b.1 ⬝ᵥ u a = if b = a then 1 else 0) →
        ∃ t : ℝ, 0 < t ∧ w'.1 = w.1 - t • u ⟨f, hf⟩ ∧
          c ⬝ᵥ w'.1 - c ⬝ᵥ w.1 = -t * (c ⬝ᵥ u ⟨f, hf⟩) := by
  classical
  have hw_v := GeomHPolytope.mem_vertices_iff.mp w.2
  set τ := P.activeFacets w.1; set ρ := τ.erase f
  have hτne : (P.faceSet τ).Nonempty :=
    ⟨w.1, (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hw_v.1).mp Finset.Subset.rfl⟩
  have hwρ : w.1 ∈ P.faceSet ρ :=
    (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hw_v.1).mp (Finset.erase_subset _ _)
  obtain ⟨u₀, hu₀⟩ := hP.exists_dual_vectors_of_card_eq hτne hw_v.2
  let dir : Fin d → ℝ := -u₀ ⟨f, hf⟩
  have hdir_f : P.normal f ⬝ᵥ dir = -1 := by simp [dir, dotProduct_neg, hu₀ ⟨f, hf⟩ ⟨f, hf⟩]
  have hdir_ρ : ∀ g ∈ ρ, P.normal g ⬝ᵥ dir = 0 := fun g hg ↦ by
    obtain ⟨hgf, hgτ⟩ := Finset.mem_erase.mp hg
    simp [dir, dotProduct_neg, hu₀ ⟨f, hf⟩ ⟨g, hgτ⟩,
      show (⟨g, hgτ⟩ : τ) ≠ ⟨f, hf⟩ from fun h ↦ hgf (congrArg Subtype.val h)]
  have hray : ∀ y ∈ P.faceSet ρ, ∃ t : ℝ, 0 ≤ t ∧ y = w.1 + t • dir := fun y hy ↦ by
    have hy_f := GeomHPolytope.mem_faceSet_iff.mp hy
    refine ⟨P.bound f - P.normal f ⬝ᵥ y,
      sub_nonneg.mpr (GeomHPolytope.mem_carrier_iff.mp hy_f.1 f), ?_⟩
    refine eq_of_forall_normal_dotProduct_eq hP hτne hw_v.2 fun g hg ↦ ?_
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    by_cases hgf : g = f
    · subst hgf; rw [hdir_f, GeomHPolytope.mem_activeFacets_iff.mp hf]; ring
    · rw [hdir_ρ g (Finset.mem_erase.mpr ⟨hgf, hg⟩), hy_f.2 g (Finset.mem_erase.mpr ⟨hgf, hg⟩),
        GeomHPolytope.mem_activeFacets_iff.mp hg]; ring
  have hstep_ray : ∀ (y : Fin d → ℝ) (hy : y ∈ P.faceSet ρ),
      (∀ g ∉ τ, P.normal g ⬝ᵥ y < P.bound g) →
      ∃ ε : ℝ, 0 < ε ∧ y + ε • dir ∈ P.faceSet ρ := fun y hy hslack ↦ by
    have hy_f := GeomHPolytope.mem_faceSet_iff.mp hy
    set M := ∑ g : F, |P.normal g ⬝ᵥ dir| + 1
    have hM : 0 < M := by
      linarith [Finset.sum_nonneg (s := Finset.univ) fun g _ ↦ abs_nonneg (P.normal g ⬝ᵥ dir)]
    let slack (g : F) : ℝ := if g ∈ τ then 1 else P.bound g - P.normal g ⬝ᵥ y
    have hslack_pos : ∀ g : F, 0 < slack g := fun g ↦ by
      dsimp only [slack]; split_ifs with hg
      · exact one_pos
      · exact sub_pos.mpr (hslack g hg)
    have hFne : (Finset.univ : Finset F).Nonempty := ⟨f, Finset.mem_univ f⟩
    set m := Finset.univ.inf' hFne slack
    have hm : 0 < m := (Finset.lt_inf'_iff hFne).mpr fun g _ ↦ hslack_pos g
    refine ⟨m / (2 * M), by positivity, GeomHPolytope.mem_faceSet_iff.mpr
      ⟨GeomHPolytope.mem_carrier_iff.mpr fun g ↦ ?_, fun g hg ↦ ?_⟩⟩
    · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      by_cases hgτ : g ∈ τ
      · by_cases hgf : g = f
        · rw [hgf, hdir_f]
          linarith [GeomHPolytope.mem_carrier_iff.mp hy_f.1 f, show 0 < m / (2 * M) by positivity]
        · rw [hdir_ρ g (Finset.mem_erase.mpr ⟨hgf, hgτ⟩),
            hy_f.2 g (Finset.mem_erase.mpr ⟨hgf, hgτ⟩)]; linarith
      · have hgm : m ≤ P.bound g - P.normal g ⬝ᵥ y := by
          simpa [slack, hgτ] using Finset.inf'_le slack (Finset.mem_univ g)
        have hgM : P.normal g ⬝ᵥ dir ≤ M := (le_abs_self _).trans <| by
          linarith [Finset.single_le_sum (f := fun g' ↦ |P.normal g' ⬝ᵥ dir|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ g)]
        have h1 : m / (2 * M) * (P.normal g ⬝ᵥ dir) ≤ m / 2 :=
          (mul_le_mul_of_nonneg_left hgM (by positivity)).trans_eq (by field_simp)
        linarith
    · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hdir_ρ g hg, hy_f.2 g hg]; ring
  have hcont : ContinuousOn (fun y : Fin d → ℝ ↦ P.bound f - P.normal f ⬝ᵥ y) (P.faceSet ρ) := by
    let L : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ P.normal f ⬝ᵥ y, map_add' := dotProduct_add _,
        map_smul' := fun a y ↦ by simp [dotProduct_smul] }
    exact (continuous_const.sub L.continuous_of_finiteDimensional).continuousOn
  obtain ⟨y₀, hy₀ρ, hy₀max⟩ := (hP.isCompact_faceSet ρ).exists_isMaxOn ⟨w.1, hwρ⟩ hcont
  obtain ⟨tMax, _, hy₀_eq⟩ := hray y₀ hy₀ρ
  obtain ⟨δ, hδpos, hδmem⟩ := hstep_ray w.1 hwρ fun g hg ↦
    (GeomHPolytope.mem_carrier_iff.mp hw_v.1 g).lt_of_ne fun heq ↦
      hg (GeomHPolytope.mem_activeFacets_iff.mpr heq)
  have htMax_pos : 0 < tMax := by
    have hle : P.bound f - P.normal f ⬝ᵥ (w.1 + δ • dir) ≤ P.bound f - P.normal f ⬝ᵥ y₀ :=
      hy₀max hδmem
    have hdot := congrArg (fun z ↦ P.normal f ⬝ᵥ z) hy₀_eq
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hdir_f,
      GeomHPolytope.mem_activeFacets_iff.mp hf] at hle hdot
    linarith
  have hy₀_f := GeomHPolytope.mem_faceSet_iff.mp hy₀ρ
  have hex_f' : ∃ f' ∉ τ, P.normal f' ⬝ᵥ y₀ = P.bound f' := by
    by_contra! hno
    obtain ⟨ε, hε, heps⟩ := hstep_ray y₀ hy₀ρ fun g hg ↦
      (GeomHPolytope.mem_carrier_iff.mp hy₀_f.1 g).lt_of_ne (hno g hg)
    have hle : P.bound f - P.normal f ⬝ᵥ (y₀ + ε • dir) ≤ P.bound f - P.normal f ⬝ᵥ y₀ :=
      hy₀max heps
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hdir_f] at hle; linarith
  obtain ⟨f', hf'not, hf'eq⟩ := hex_f'
  have hf'ρ : f' ∉ ρ := fun h ↦ hf'not (Finset.mem_of_mem_erase h)
  have hcard_τ' : (insert f' ρ).card = d := by
    rw [Finset.card_insert_of_notMem hf'ρ, Finset.card_erase_of_mem hf, hw_v.2]
    have : 0 < d := hw_v.2 ▸ Finset.card_pos.mpr ⟨f, hf⟩; omega
  have hy₀_τ' : y₀ ∈ P.faceSet (insert f' ρ) := GeomHPolytope.mem_faceSet_iff.mpr ⟨hy₀_f.1,
    fun g hg ↦ (Finset.mem_insert.mp hg).elim (fun hEq ↦ hEq ▸ hf'eq) (hy₀_f.2 g)⟩
  obtain ⟨hy₀v, hy₀act⟩ := hP.mem_vertices_of_card_eq hy₀_τ' hcard_τ'
  let w' : P.vertices := ⟨y₀, hy₀v⟩
  have hinter : P.activeFacets w.1 ∩ P.activeFacets w'.1 = ρ := by
    rw [hy₀act]; ext g; simp only [ρ, τ, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨hgτ, h⟩ ↦ h.elim (fun hEq ↦ absurd (hEq ▸ hgτ : f' ∈ τ) hf'not) id,
      fun ⟨hgf, hgτ⟩ ↦ ⟨hgτ, Or.inr ⟨hgf, hgτ⟩⟩⟩
  have hadj : (polytopeSkeleton P).Adj w w' := by
    refine ⟨fun hEq ↦ ?_, by rw [hinter, Finset.card_erase_of_mem hf, hw_v.2]⟩
    have hfin : f ∈ P.activeFacets w'.1 := hEq ▸ hf
    exact (Finset.mem_erase.mp (hinter ▸ Finset.mem_inter.mpr ⟨hf, hfin⟩)).1 rfl
  refine ⟨w', ⟨hadj, hinter, fun c u hu ↦ ?_⟩, fun w'' ⟨hadj'', hinter'', _⟩ ↦ Subtype.ext ?_⟩
  · have hu_eq : u ⟨f, hf⟩ = u₀ ⟨f, hf⟩ :=
      eq_of_forall_normal_dotProduct_eq hP hτne hw_v.2 fun g hg ↦ by
        rw [hu ⟨f, hf⟩ ⟨g, hg⟩, hu₀ ⟨f, hf⟩ ⟨g, hg⟩]
    refine ⟨tMax, htMax_pos, ?_, ?_⟩
    · change y₀ = w.1 - tMax • u ⟨f, hf⟩
      rw [hy₀_eq, hu_eq]; simp [dir, sub_eq_add_neg]
    · change c ⬝ᵥ y₀ - c ⬝ᵥ w.1 = -tMax * (c ⬝ᵥ u ⟨f, hf⟩)
      rw [hy₀_eq, hu_eq, dotProduct_add, dotProduct_smul, smul_eq_mul]
      simp only [dir, dotProduct_neg]; ring
  · have hw''_v := GeomHPolytope.mem_vertices_iff.mp w''.2
    have hw''ρ : w''.1 ∈ P.faceSet ρ :=
      (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hw''_v.1).mp
        (hinter'' ▸ Finset.inter_subset_right)
    obtain ⟨t'', ht''0, hw''_eq⟩ := hray w''.1 hw''ρ
    have ht''_le : t'' ≤ tMax := by
      have hle : P.bound f - P.normal f ⬝ᵥ w''.1 ≤ P.bound f - P.normal f ⬝ᵥ y₀ := hy₀max hw''ρ
      have hdot := congrArg (fun z ↦ P.normal f ⬝ᵥ z) hy₀_eq
      rw [hw''_eq, dotProduct_add, dotProduct_smul, smul_eq_mul, hdir_f,
        GeomHPolytope.mem_activeFacets_iff.mp hf] at hle
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hdir_f,
        GeomHPolytope.mem_activeFacets_iff.mp hf] at hdot
      linarith
    have ht''_pos : 0 < t'' := lt_of_le_of_ne ht''0
      (fun h0 ↦ hadj''.1 (Subtype.ext (by simp [hw''_eq, ← h0])))
    have hnot_lt : ¬t'' < tMax := fun hlt ↦ by
      have hcard_sdiff : (P.activeFacets w''.1 \ τ).Nonempty := by
        refine Finset.nonempty_of_ne_empty fun hemp ↦ ?_
        have hsub : P.activeFacets w''.1 ⊆ τ := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have heq_inter : P.activeFacets w.1 ∩ P.activeFacets w''.1 = P.activeFacets w''.1 :=
          Finset.inter_eq_right.mpr hsub
        have h1 := congrArg Finset.card heq_inter
        rw [hinter'', Finset.card_erase_of_mem hf, hw_v.2, hw''_v.2] at h1
        have : 0 < d := hw_v.2 ▸ Finset.card_pos.mpr ⟨f, hf⟩; omega
      obtain ⟨f'', hf''mem⟩ := hcard_sdiff
      obtain ⟨hf''w'', hf''not⟩ := Finset.mem_sdiff.mp hf''mem
      have hconv : w''.1 = (1 - t'' / tMax) • w.1 + (t'' / tMax) • y₀ := by
        rw [hy₀_eq, hw''_eq]; ext i; simp; field_simp; ring
      have heq_f'' : P.normal f'' ⬝ᵥ w''.1 = P.bound f'' :=
        GeomHPolytope.mem_activeFacets_iff.mp hf''w''
      rw [hconv, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul] at heq_f''
      have h1pos : 0 < 1 - t'' / tMax := sub_pos.mpr ((div_lt_one htMax_pos).mpr hlt)
      have hlam_pos : 0 < t'' / tMax := div_pos ht''_pos htMax_pos
      have hw_f'' : P.normal f'' ⬝ᵥ w.1 = P.bound f'' := by
        nlinarith [GeomHPolytope.mem_carrier_iff.mp hw_v.1 f'',
          GeomHPolytope.mem_carrier_iff.mp hy₀_f.1 f'']
      exact hf''not (GeomHPolytope.mem_activeFacets_iff.mpr hw_f'')
    have heqt : t'' = tMax := le_antisymm ht''_le (not_lt.mp hnot_lt)
    change w''.1 = y₀; rw [hw''_eq, hy₀_eq, heqt]
/-- **Simplex-method improving-neighbor lemma**: if `w` lies in a face `P.faceSet σ` and does
not maximize `c ⬝ᵥ ·` on `P.faceSet σ`, then `w` has an adjacent vertex `w'` in `P.faceSet σ`
with `c ⬝ᵥ w.1 < c ⬝ᵥ w'.1`. -/
theorem exists_adj_dotProduct_lt {F : Type*} [Fintype F] [DecidableEq F] {d : ℕ}
    {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope) {σ : Finset F}
    (w : P.vertices) (hw : w.1 ∈ P.faceSet σ) (c : Fin d → ℝ)
    (hnotmax : ¬∀ y ∈ P.faceSet σ, c ⬝ᵥ y ≤ c ⬝ᵥ w.1) :
    ∃ w' : P.vertices, w'.1 ∈ P.faceSet σ ∧ (polytopeSkeleton P).Adj w w' ∧
      c ⬝ᵥ w.1 < c ⬝ᵥ w'.1 := by
  classical
  have hw_v := GeomHPolytope.mem_vertices_iff.mp w.2
  have hw_f := GeomHPolytope.mem_faceSet_iff.mp hw
  set τ := P.activeFacets w.1
  have hστ : σ ⊆ τ := (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hw_v.1).mpr hw
  have hτne : (P.faceSet τ).Nonempty :=
    ⟨w.1, (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hw_v.1).mp Finset.Subset.rfl⟩
  obtain ⟨u, hu⟩ := hP.exists_dual_vectors_of_card_eq hτne hw_v.2
  have hdiff_repr : ∀ y : Fin d → ℝ,
      c ⬝ᵥ y - c ⬝ᵥ w.1 =
        ∑ a : τ, (P.normal a.1 ⬝ᵥ y - P.normal a.1 ⬝ᵥ w.1) * (c ⬝ᵥ u a) := fun y ↦ by
    have hvec : y - w.1 = ∑ a : τ, (P.normal a.1 ⬝ᵥ y - P.normal a.1 ⬝ᵥ w.1) • u a :=
      eq_of_forall_normal_dotProduct_eq hP hτne hw_v.2 fun g hg ↦ by
        rw [dotProduct_sum, Finset.sum_eq_single ⟨g, hg⟩]
        · simp [dotProduct_smul, dotProduct_sub, hu ⟨g, hg⟩ ⟨g, hg⟩]
        · intro b _ hne
          have hne' : (⟨g, hg⟩ : τ) ≠ b := fun h ↦ hne h.symm
          simp [dotProduct_smul, hu b ⟨g, hg⟩, hne']
        · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [← dotProduct_sub, hvec, dotProduct_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [dotProduct_smul, smul_eq_mul]
  have hex_neg : ∃ a : τ, a.1 ∉ σ ∧ c ⬝ᵥ u a < 0 := by
    by_contra! hnonneg
    refine hnotmax fun y hy ↦ ?_
    have hy_f := GeomHPolytope.mem_faceSet_iff.mp hy
    have hle0 : c ⬝ᵥ y - c ⬝ᵥ w.1 ≤ 0 := by
      rw [hdiff_repr y]
      refine Finset.sum_nonpos fun a _ ↦ ?_
      by_cases haσ : a.1 ∈ σ
      · rw [hy_f.2 a.1 haσ, hw_f.2 a.1 haσ, sub_self, zero_mul]
      · rw [GeomHPolytope.mem_activeFacets_iff.mp a.2]
        exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (GeomHPolytope.mem_carrier_iff.mp hy_f.1 a.1)) (hnonneg a haσ)
    linarith
  obtain ⟨⟨f, hf⟩, hfσ, hfneg⟩ := hex_neg
  obtain ⟨w', ⟨hadj, hinter, hlin⟩, _⟩ := existsUnique_edge_neighbor hP w hf
  obtain ⟨t, htpos, _, hdiff⟩ := hlin c u hu
  have hw'_v := GeomHPolytope.mem_vertices_iff.mp w'.2
  refine ⟨w', (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hw'_v.1).mp ?_, hadj, by nlinarith⟩
  intro g hg
  exact (Finset.mem_inter.mp (hinter ▸ Finset.mem_erase.mpr
    ⟨fun hEq : g = f ↦ hfσ (hEq ▸ hg), hστ hg⟩)).2
/-- The 1-skeleton induced on any nonempty face `P.faceSet σ` is connected. -/
theorem faceSet_skeleton_connected {F : Type*} [Fintype F] [DecidableEq F] {d : ℕ}
    {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope) {σ : Finset F}
    {u v : P.vertices} (hu : u.1 ∈ P.faceSet σ) (hv : v.1 ∈ P.faceSet σ) :
    ∃ L : List P.vertices, L.head? = some u ∧ L.getLast? = some v ∧
      (∀ w ∈ L, w.1 ∈ P.faceSet σ) ∧ L.IsChain (polytopeSkeleton P).Adj := by
  classical
  have hv_v := GeomHPolytope.mem_vertices_iff.mp v.2
  let c0 : Fin d → ℝ := ∑ f ∈ P.activeFacets v.1, P.normal f
  have hv_uniq : ∀ y ∈ P.carrier, c0 ⬝ᵥ v.1 ≤ c0 ⬝ᵥ y → y = v.1 := by
    have hτne : (P.faceSet (P.activeFacets v.1)).Nonempty :=
      ⟨v.1, (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hv_v.1).mp Finset.Subset.rfl⟩
    obtain ⟨w₀, _, hw₀face, hw₀max, hw₀uniq⟩ := hP.isMaxOn_sum_normal hτne hv_v.2
    have hveq : v.1 = w₀ := by
      have hm : v.1 ∈ P.faceSet (P.activeFacets v.1) :=
        (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hv_v.1).mp Finset.Subset.rfl
      rw [hw₀face] at hm; exact Set.mem_singleton_iff.mp hm
    subst hveq; exact fun y hy hge ↦ hw₀uniq y hy (le_antisymm (hw₀max y hy) hge)
  have hfin : Fintype P.vertices := hP.finite_vertices.fintype
  let gtSet (x : P.vertices) : Finset P.vertices :=
    (@Finset.univ P.vertices hfin).filter fun z ↦ c0 ⬝ᵥ x.1 < c0 ⬝ᵥ z.1
  have hmain : ∀ k : ℕ, ∀ x : P.vertices, x.1 ∈ P.faceSet σ → #(gtSet x) ≤ k →
      ∃ L : List P.vertices, L.head? = some x ∧ L.getLast? = some v ∧
        (∀ w ∈ L, w.1 ∈ P.faceSet σ) ∧ L.IsChain (polytopeSkeleton P).Adj := by
    intro k; induction k with
    | zero =>
      intro x hx hcard
      have hx_v := GeomHPolytope.mem_vertices_iff.mp x.2
      have hmax : ∀ y ∈ P.faceSet σ, c0 ⬝ᵥ y ≤ c0 ⬝ᵥ x.1 := by
        by_contra! hex; obtain ⟨y, hyσ, hlt⟩ := hex
        obtain ⟨x', _, _, hlt'⟩ := exists_adj_dotProduct_lt hP x hx c0 fun hall ↦
          not_le_of_gt hlt (hall y hyσ)
        have hpos : 0 < #(gtSet x) :=
          Finset.card_pos.mpr ⟨x', Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfin _, hlt'⟩⟩
        omega
      have hxv : x = v := Subtype.ext (hv_uniq x.1 hx_v.1 (hmax v.1 hv))
      subst hxv
      exact ⟨[x], rfl, rfl, fun w hw ↦ (List.mem_singleton.mp hw) ▸ hx, List.IsChain.singleton x⟩
    | succ k ih =>
      intro x hx hcard
      have hx_v := GeomHPolytope.mem_vertices_iff.mp x.2
      by_cases hxv : x = v
      · subst hxv
        exact ⟨[x], rfl, rfl, fun w hw ↦ (List.mem_singleton.mp hw) ▸ hx, List.IsChain.singleton x⟩
      · obtain ⟨x', hx'σ, hadj, hlt⟩ := exists_adj_dotProduct_lt hP x hx c0 fun hall ↦
          hxv (Subtype.ext (hv_uniq x.1 hx_v.1 (hall v.1 hv)))
        have hsub : gtSet x' ⊂ gtSet x := Finset.ssubset_iff_subset_ne.mpr
          ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfin _,
              lt_trans hlt (Finset.mem_filter.mp hz).2⟩,
            fun hEq ↦ by
              have hm : x' ∈ gtSet x := Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfin _, hlt⟩
              rw [← hEq] at hm
              exact lt_irrefl _ (Finset.mem_filter.mp hm).2⟩
        obtain ⟨L, hhead, hlast, hmem, hchain⟩ := ih x' hx'σ
          (by have := Finset.card_lt_card hsub; omega)
        cases L with
        | nil => simp at hhead
        | cons a L' =>
          simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
          exact ⟨x :: a :: L', rfl, hlast, fun w hw ↦
            (List.mem_cons.mp hw).elim (fun hEq ↦ hEq ▸ hx) (hmem w),
            List.IsChain.cons_cons hadj hchain⟩
  exact hmain _ u hu le_rfl
/-- An orientation of the 1-skeleton graph of a facet $H$-polytope `P`. -/
structure PolytopeOrientation {F : Type*} [Fintype F] [DecidableEq F] {d : ℕ}
    (P : GeomHPolytope F d) where
  /-- Directed edge relation on vertices of `P`. -/
  arc : P.vertices → P.vertices → Prop
  /-- Every directed edge is a skeleton edge of `P`. -/
  arc_adj : ∀ {u v}, arc u v → (polytopeSkeleton P).Adj u v
  /-- Asymmetry of directed edges. -/
  arc_asymm : ∀ {u v}, arc u v → ¬arc v u
  /-- Totality on adjacent pairs in `polytopeSkeleton P`. -/
  arc_total : ∀ {u v}, (polytopeSkeleton P).Adj u v → arc u v ∨ arc v u
/-- Acyclicity of a polytope orientation. -/
def IsAcyclicPolytopeOrientation {F : Type*} [Fintype F] [DecidableEq F] {d : ℕ}
    {P : GeomHPolytope F d} (O : PolytopeOrientation P) : Prop :=
  ∀ v : P.vertices, ¬Relation.TransGen O.arc v v
/-- Vertex `v` is a sink of `O` on face `P.faceSet σ`. -/
def IsSinkOnFace {F : Type*} [Fintype F] [DecidableEq F] {d : ℕ} (P : GeomHPolytope F d)
    (O : PolytopeOrientation P) (σ : Finset F) (v : P.vertices) : Prop :=
  v.1 ∈ P.faceSet σ ∧
    ∀ w : P.vertices, w.1 ∈ P.faceSet σ → (polytopeSkeleton P).Adj v w → O.arc w v
/-- Vertex `v` is a source of `O` on face `P.faceSet σ`. -/
def IsSourceOnFace {F : Type*} [Fintype F] [DecidableEq F] {d : ℕ} (P : GeomHPolytope F d)
    (O : PolytopeOrientation P) (σ : Finset F) (v : P.vertices) : Prop :=
  v.1 ∈ P.faceSet σ ∧
    ∀ w : P.vertices, w.1 ∈ P.faceSet σ → (polytopeSkeleton P).Adj v w → O.arc v w

end Papers.arxiv_2604_04097
