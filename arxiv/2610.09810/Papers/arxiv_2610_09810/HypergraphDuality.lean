module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski, Paweł Sawicki,
   "Compactness in Combinatorial Banach Spaces and Beyond", arXiv:2610.09810,
   https://arxiv.org/abs/2610.09810v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski and Paweł Sawicki,
"Compactness in Combinatorial Banach Spaces and Beyond", arXiv:2610.09810 (v1),
https://arxiv.org/abs/2610.09810v1. Original paper copyright (c) 2026 Jacek Gulgowski and
Paweł Sawicki, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2610_09810/README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.FractionalPacking
public import Papers.arxiv_2610_09810.EquinormedSets

/-!
# Hypergraph Incidence Matrices, Bipartite Duals, and Fractional Duality

This module formalizes the first half of Section 7 (lines 871–958) of Jacek Gulgowski and
Paweł Sawicki, *Compactness in Combinatorial Banach Spaces and Beyond* (`arXiv:2610.09810v1`,
`combinatorial_paper.tex`): incidence-matrix uniqueness, transpose
duals, bipartite incidence graphs and side-reversal symmetry, `[0, 1]`-weighted fractional matrix
invariants and their agreement with `[0, ∞)` linear programs, Füredi's theorem (1981), and
fractional anticlique–set-cover duality.

## Main declarations

* **Incidence matrices and transpose duals (§7, Defs. 8–10)**: `eq_of_incidenceMatrix_eq`,
  `range_incEdges_comp_eq_setDual_edgeSet`, and `eq_setDual_of_incidenceMatrix_eq_transpose`.
* **Bipartite incidence representations (§7, Rem. 12)**: `hypergraphBipartite`,
  `isIndepSet_inl_hypergraphBipartite`, `isIndepSet_inr_hypergraphBipartite`,
  `isBipartite_hypergraphBipartite`, `hypergraphBipartite_adj_iff_mem`,
  `inducedHypergraphBipartite`, `inducedHypergraphBipartiteSetDualIso`,
  `incidenceMatrixBipartite`, and `incidenceMatrixBipartiteTransposeIso`.
* **`[0, 1]`-weighted fractional matrix invariants & LP agreement (§7, Defs. 14–16, 18)**:
  `IsUnitFracMatching`, `unitFracMatchingNum`, `IsUnitFracVertexCover`, `unitFracVertexCoverNum`,
  `IsUnitFracSetCover`, `unitFracSetCoverNum`, `IsUnitFracAnticlique`, `unitFracAnticliqueNum`,
  `unitFracSetCoverNum_eq_transpose`, `unitFracAnticliqueNum_eq_transpose`,
  `unitFracMatchingNum_eq_fracMatchingNum`, `unitFracVertexCoverNum_eq_fracVertexCoverNum`,
  `unitFracSetCoverNum_eq_fracSetCoverNum`, and `unitFracAnticliqueNum_eq_fracAnticliqueNum`.
* **Füredi's theorem, anticlique–set-cover duality, and sharpness (§7, Thms. 15 & 17)**:
  `unitFracMatchingNum_eq_unitFracVertexCoverNum`, `unitFracAnticliqueNum_eq_unitFracSetCoverNum`,
  `furedi_hypergraph_and_incidence_duality`, `hypergraph_fracAnticliqueNum_eq_fracSetCoverNum`,
  `exists_empty_edge_unitFrac_duality_failure`, and
  `exists_isolated_vertex_unitFrac_duality_failure`.

## Source correspondence

* `combinatorial_paper.tex` (`arXiv:2610.09810v1`), Section 7:
  - Lines 875–891 (Definitions 8–10, Remark 12): hypergraphs, incidence matrices, transpose duals,
    and bipartite side-reversal.
  - Lines 895–941, 952–958 (Definitions 11–18, Theorem 15 `th:furedi`, Theorem 17): discrete and
    fractional invariants, Füredi's theorem, and fractional anticlique–set-cover duality.

## Formalization Notes

* Remark 12 (lines 889–891): for incidence matrices (`H` vs. `Hᵀ`), reversing the sides of the
  bipartite graph is unconditionally an isomorphism (`incidenceMatrixBipartiteTransposeIso`); for
  set-based duals (`Hypergraph.setDual`), where identical incident-hyperedge sets collapse, the
  induced bipartite side-reversal isomorphism holds when distinct vertices have distinct incident
  hyperedge sets (`inducedHypergraphBipartiteSetDualIso`).
* Theorem 15 (`th:furedi`, lines 927–929) and Theorem 17 (lines 952–954): Definition 8 (lines
  875–877) permits empty hyperedges and isolated vertices, whereas fractional matching–vertex-cover
  duality requires nonempty hyperedges (`exists_empty_edge_unitFrac_duality_failure`) and fractional
  anticlique–set-cover duality requires `⋃₀ E(H) = V(H)`
  (`exists_isolated_vertex_unitFrac_duality_failure`).
-/

public section

open scoped Hypergraph Matrix

namespace Papers.arxiv_2610_09810

/-! ### 1. Incidence Matrix Uniqueness and Transpose Duals -/

section IncidenceAndDual

variable {V : Type*}

/-- An `n × m` `{0, 1}` incidence matrix `Hypergraph.incidenceMatrix v e` over vertex and hyperedge
enumerations covering `V(H)` and `E(H)` uniquely determines both the hyperedge family `e` and the
hypergraph `H`. -/
theorem eq_of_incidenceMatrix_eq {n m : ℕ} {H₁ H₂ : Hypergraph V} {v : Fin n → V}
    {e₁ e₂ : Fin m → Set V} (hv₁ : Set.range v = V(H₁)) (hv₂ : Set.range v = V(H₂))
    (he₁ : Set.range e₁ = E(H₁)) (he₂ : Set.range e₂ = E(H₂))
    (hinc : Hypergraph.incidenceMatrix v e₁ = Hypergraph.incidenceMatrix v e₂) :
    e₁ = e₂ ∧ H₁ = H₂ := by
  have he_eq : e₁ = e₂ := funext fun j ↦ Set.ext fun u ↦ by
    constructor
    · intro hu
      have huV : u ∈ V(H₁) := H₁.mem_vertexSet_of_mem_edgeSet (he₁ ▸ Set.mem_range_self j) hu
      obtain ⟨i, rfl⟩ := hv₁.symm.subset huV
      have h1 : Hypergraph.incidenceMatrix v e₁ i j = 1 :=
        (Hypergraph.incidenceMatrix_apply_eq_one_iff v e₁ i j).mpr hu
      exact (Hypergraph.incidenceMatrix_apply_eq_one_iff v e₂ i j).mp (hinc ▸ h1)
    · intro hu
      have huV : u ∈ V(H₂) := H₂.mem_vertexSet_of_mem_edgeSet (he₂ ▸ Set.mem_range_self j) hu
      obtain ⟨i, rfl⟩ := hv₂.symm.subset huV
      have h1 : Hypergraph.incidenceMatrix v e₂ i j = 1 :=
        (Hypergraph.incidenceMatrix_apply_eq_one_iff v e₂ i j).mpr hu
      exact (Hypergraph.incidenceMatrix_apply_eq_one_iff v e₁ i j).mp (hinc.symm ▸ h1)
  refine ⟨he_eq, ?_⟩
  have hV : V(H₁) = V(H₂) := hv₁.symm.trans hv₂
  have hE : E(H₁) = E(H₂) := by rw [← he₁, he_eq, he₂]
  cases H₁
  cases H₂
  congr

/-- If `v : Fin n → V` enumerates `V(H)`, then `fun i ↦ {f ∈ E(H) | v i ∈ f}` enumerates the
hyperedge set `E(H.setDual)` of the transpose dual hypergraph `H.setDual`. -/
theorem range_incEdges_comp_eq_setDual_edgeSet {n : ℕ} {H : Hypergraph V} {v : Fin n → V}
    (hv : Set.range v = V(H)) :
    Set.range (fun i ↦ {f ∈ E(H) | v i ∈ f}) = E(H.setDual) := by
  rw [Hypergraph.setDual_edgeSet, ← hv, ← Set.range_comp]
  rfl

/-- When `v` enumerates `V(H)` and `e` enumerates `E(H)`, `H.setDual` is the unique hypergraph on
`Set V` with vertex enumeration `e` whose incidence matrix equals
`(Hypergraph.incidenceMatrix v e)ᵀ`. -/
theorem eq_setDual_of_incidenceMatrix_eq_transpose {n m : ℕ} {H : Hypergraph V}
    {D : Hypergraph (Set V)} {v : Fin n → V} {e : Fin m → Set V} {e' : Fin n → Set (Set V)}
    (hv : Set.range v = V(H)) (he : Set.range e = E(H))
    (hVD : Set.range e = V(D)) (hED : Set.range e' = E(D))
    (hinc : Hypergraph.incidenceMatrix e e' = (Hypergraph.incidenceMatrix v e)ᵀ) :
    e' = (fun i ↦ {f ∈ E(H) | v i ∈ f}) ∧ D = H.setDual := by
  have htrans : (Hypergraph.incidenceMatrix v e)ᵀ =
      Hypergraph.incidenceMatrix e (fun i ↦ {f ∈ E(H) | v i ∈ f}) :=
    H.transpose_incidenceMatrix_eq_setDual v e fun j ↦ he ▸ Set.mem_range_self j
  exact eq_of_incidenceMatrix_eq hVD (he.trans H.setDual_vertexSet.symm) hED
    (range_incEdges_comp_eq_setDual_edgeSet hv) (hinc.trans htrans)

end IncidenceAndDual

/-! ### 2. Bipartite Incidence Graphs and Dual Side-Reversal -/

section BipartiteRepresentation

variable {V : Type*}

/-- The ambient bipartite incidence graph of a hypergraph `H : Hypergraph V` on `V ⊕ Set V`, where
`Sum.inl u` and `Sum.inr e` are adjacent if and only if `u ∈ V(H)`, `e ∈ E(H)`, and `u ∈ e`. -/
def hypergraphBipartite (H : Hypergraph V) : SimpleGraph (V ⊕ Set V) where
  Adj
    | Sum.inl u, Sum.inr e => u ∈ V(H) ∧ e ∈ E(H) ∧ u ∈ e
    | Sum.inr e, Sum.inl u => u ∈ V(H) ∧ e ∈ E(H) ∧ u ∈ e
    | _, _ => False
  symm := ⟨fun x y ↦ by cases x <;> cases y <;> exact id⟩
  loopless := ⟨fun x ↦ by cases x <;> exact id⟩

theorem hypergraphBipartite_def (H : Hypergraph V) :
    (hypergraphBipartite H).Adj = fun x y ↦ match x, y with
      | Sum.inl u, Sum.inr e => u ∈ V(H) ∧ e ∈ E(H) ∧ u ∈ e
      | Sum.inr e, Sum.inl u => u ∈ V(H) ∧ e ∈ E(H) ∧ u ∈ e
      | _, _ => False := by rfl

@[simp, grind =]
theorem hypergraphBipartite_adj_inl_inr {H : Hypergraph V} {u : V} {e : Set V} :
    (hypergraphBipartite H).Adj (Sum.inl u) (Sum.inr e) ↔ u ∈ V(H) ∧ e ∈ E(H) ∧ u ∈ e := by
  rfl

@[simp, grind =]
theorem hypergraphBipartite_adj_inr_inl {H : Hypergraph V} {e : Set V} {u : V} :
    (hypergraphBipartite H).Adj (Sum.inr e) (Sum.inl u) ↔ u ∈ V(H) ∧ e ∈ E(H) ∧ u ∈ e := by
  rfl

@[simp]
theorem not_hypergraphBipartite_adj_inl_inl {H : Hypergraph V} {u₁ u₂ : V} :
    ¬ (hypergraphBipartite H).Adj (Sum.inl u₁) (Sum.inl u₂) := by
  exact id

@[simp]
theorem not_hypergraphBipartite_adj_inr_inr {H : Hypergraph V} {e₁ e₂ : Set V} :
    ¬ (hypergraphBipartite H).Adj (Sum.inr e₁) (Sum.inr e₂) := by
  exact id

/-- The left shore `Sum.inl '' Set.univ` of `hypergraphBipartite H` has no internal edges. -/
theorem isIndepSet_inl_hypergraphBipartite (H : Hypergraph V) :
    (hypergraphBipartite H).IsIndepSet (Sum.inl '' (Set.univ : Set V)) := by
  rw [SimpleGraph.isIndepSet_iff]
  rintro _ ⟨u₁, -, rfl⟩ _ ⟨u₂, -, rfl⟩ _ hadj
  exact not_hypergraphBipartite_adj_inl_inl hadj

/-- The right shore `Sum.inr '' Set.univ` of `hypergraphBipartite H` has no internal edges. -/
theorem isIndepSet_inr_hypergraphBipartite (H : Hypergraph V) :
    (hypergraphBipartite H).IsIndepSet (Sum.inr '' (Set.univ : Set (Set V))) := by
  rw [SimpleGraph.isIndepSet_iff]
  rintro _ ⟨e₁, -, rfl⟩ _ ⟨e₂, -, rfl⟩ _ hadj
  exact not_hypergraphBipartite_adj_inr_inr hadj

/-- `hypergraphBipartite H` is a bipartite graph (`2`-colorable). -/
theorem isBipartite_hypergraphBipartite (H : Hypergraph V) :
    (hypergraphBipartite H).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2))) ?_⟩
  intro x y hadj
  cases x <;> cases y <;> simp_all [hypergraphBipartite]

/-- For `u ∈ V(H)` and `e ∈ E(H)`, adjacency in `hypergraphBipartite H` recovers `u ∈ e`. -/
theorem hypergraphBipartite_adj_iff_mem {H : Hypergraph V} {u : V} {e : Set V}
    (hu : u ∈ V(H)) (he : e ∈ E(H)) :
    (hypergraphBipartite H).Adj (Sum.inl u) (Sum.inr e) ↔ u ∈ e := by
  simp [hu, he]

/-- The induced vertex–hyperedge bipartite incidence graph of `H` on `↥V(H) ⊕ ↥E(H)`, where
`Sum.inl u` and `Sum.inr e` are adjacent if and only if `u.1 ∈ e.1`. -/
def inducedHypergraphBipartite (H : Hypergraph V) : SimpleGraph (↥V(H) ⊕ ↥E(H)) where
  Adj
    | Sum.inl u, Sum.inr e => u.1 ∈ e.1
    | Sum.inr e, Sum.inl u => u.1 ∈ e.1
    | _, _ => False
  symm := ⟨fun x y ↦ by cases x <;> cases y <;> exact id⟩
  loopless := ⟨fun x ↦ by cases x <;> exact id⟩

theorem inducedHypergraphBipartite_def (H : Hypergraph V) :
    (inducedHypergraphBipartite H).Adj = fun x y ↦ match x, y with
      | Sum.inl u, Sum.inr e => u.1 ∈ e.1
      | Sum.inr e, Sum.inl u => u.1 ∈ e.1
      | _, _ => False := by rfl

@[simp, grind =]
theorem inducedHypergraphBipartite_adj_inl_inr {H : Hypergraph V} {u : ↥V(H)} {e : ↥E(H)} :
    (inducedHypergraphBipartite H).Adj (Sum.inl u) (Sum.inr e) ↔ u.1 ∈ e.1 := by rfl

@[simp, grind =]
theorem inducedHypergraphBipartite_adj_inr_inl {H : Hypergraph V} {e : ↥E(H)} {u : ↥V(H)} :
    (inducedHypergraphBipartite H).Adj (Sum.inr e) (Sum.inl u) ↔ u.1 ∈ e.1 := by rfl

@[simp]
theorem not_inducedHypergraphBipartite_adj_inl_inl {H : Hypergraph V} {u₁ u₂ : ↥V(H)} :
    ¬ (inducedHypergraphBipartite H).Adj (Sum.inl u₁) (Sum.inl u₂) := by exact id

@[simp]
theorem not_inducedHypergraphBipartite_adj_inr_inr {H : Hypergraph V} {e₁ e₂ : ↥E(H)} :
    ¬ (inducedHypergraphBipartite H).Adj (Sum.inr e₁) (Sum.inr e₂) := by exact id

/-- `inducedHypergraphBipartite H` coincides with the canonical Levi graph `H.leviGraph`. -/
theorem inducedHypergraphBipartite_eq_leviGraph (H : Hypergraph V) :
    inducedHypergraphBipartite H = H.leviGraph := by rfl

/-- When distinct vertices of `H` have distinct incident hyperedge sets, swapping the vertex and
hyperedge shores yields an explicit graph isomorphism between the bipartite incidence graph of
`H.setDual` and that of `H`. -/
noncomputable def inducedHypergraphBipartiteSetDualIso {H : Hypergraph V}
    (hinj : Set.InjOn (fun v : V ↦ {e ∈ E(H) | v ∈ e}) V(H)) :
    inducedHypergraphBipartite H.setDual ≃g inducedHypergraphBipartite H := by
  let eEdge : ↥V(H) ≃ ↥E(H.setDual) :=
    Equiv.ofBijective
      (fun u ↦ ⟨{e ∈ E(H) | u.1 ∈ e}, ⟨u.1, u.2, rfl⟩⟩)
      ⟨fun u₁ u₂ h ↦ Subtype.ext (hinj u₁.2 u₂.2 (congrArg Subtype.val h)),
       fun ⟨f, u, hu, hfu⟩ ↦ ⟨⟨u, hu⟩, Subtype.ext hfu⟩⟩
  let eVert : ↥V(H.setDual) ≃ ↥E(H) := Equiv.refl ↥E(H)
  refine
    { toEquiv := (Equiv.sumCongr eVert eEdge.symm).trans (Equiv.sumComm ↥E(H) ↥V(H))
      map_rel_iff' := ?_ }
  intro x y
  cases x with
  | inl e =>
    cases y with
    | inl e' => simp
    | inr f =>
      obtain ⟨u, rfl⟩ := eEdge.surjective f
      change (eEdge.symm (eEdge u)).1 ∈ e.1 ↔ e.1 ∈ {e' ∈ E(H) | u.1 ∈ e'}
      rw [eEdge.symm_apply_apply]
      exact ⟨fun h ↦ ⟨e.2, h⟩, fun h ↦ h.2⟩
  | inr f =>
    cases y with
    | inl e =>
      obtain ⟨u, rfl⟩ := eEdge.surjective f
      change (eEdge.symm (eEdge u)).1 ∈ e.1 ↔ e.1 ∈ {e' ∈ E(H) | u.1 ∈ e'}
      rw [eEdge.symm_apply_apply]
      exact ⟨fun h ↦ ⟨e.2, h⟩, fun h ↦ h.2⟩
    | inr f' => simp

/-- The bipartite graph on `Fin n ⊕ Fin m` associated with an `n × m` matrix `A`, connecting left
index `i` and right index `j` precisely when `A i j = 1`. -/
def incidenceMatrixBipartite {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    SimpleGraph (Fin n ⊕ Fin m) where
  Adj
    | Sum.inl i, Sum.inr j => A i j = 1
    | Sum.inr j, Sum.inl i => A i j = 1
    | _, _ => False
  symm := ⟨fun x y ↦ by cases x <;> cases y <;> exact id⟩
  loopless := ⟨fun x ↦ by cases x <;> exact id⟩

theorem incidenceMatrixBipartite_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    (incidenceMatrixBipartite A).Adj = fun x y ↦ match x, y with
      | Sum.inl i, Sum.inr j => A i j = 1
      | Sum.inr j, Sum.inl i => A i j = 1
      | _, _ => False := by rfl

@[simp, grind =]
theorem incidenceMatrixBipartite_adj_inl_inr {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {i : Fin n} {j : Fin m} :
    (incidenceMatrixBipartite A).Adj (Sum.inl i) (Sum.inr j) ↔ A i j = 1 := by rfl

@[simp, grind =]
theorem incidenceMatrixBipartite_adj_inr_inl {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {j : Fin m} {i : Fin n} :
    (incidenceMatrixBipartite A).Adj (Sum.inr j) (Sum.inl i) ↔ A i j = 1 := by rfl

/-- Reversing the two shores of `incidenceMatrixBipartite` unconditionally gives an isomorphism
between the bipartite graph of `Aᵀ` and the bipartite graph of `A`. -/
def incidenceMatrixBipartiteTransposeIso {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    incidenceMatrixBipartite Aᵀ ≃g incidenceMatrixBipartite A where
  toEquiv := Equiv.sumComm (Fin m) (Fin n)
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> rfl

/-- For `Hypergraph.incidenceMatrix v e`, adjacency in `incidenceMatrixBipartite` agrees with
membership `v i ∈ e j`, and transposing the incidence matrix reverses the bipartite shores. -/
theorem incidenceMatrixBipartite_incidenceMatrix_adj_iff {n m : ℕ} (v : Fin n → V)
    (e : Fin m → Set V) (i : Fin n) (j : Fin m) :
    (incidenceMatrixBipartite (Hypergraph.incidenceMatrix v e)).Adj (Sum.inl i) (Sum.inr j) ↔
      v i ∈ e j :=
  Hypergraph.incidenceMatrix_apply_eq_one_iff v e i j

end BipartiteRepresentation

/-! ### 3. `[0, 1]`-Weighted Fractional Matrix Invariants and LP Agreement -/

section UnitFractionalMatrix

/-- A `[0, 1]`-weighted fractional matching for `A : Matrix (Fin n) (Fin m) ℝ`: weights
`w j ∈ [0, 1]` satisfying `(A *ᵥ w) i ≤ 1` for every row `i`. -/
def IsUnitFracMatching {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (w : Fin m → ℝ) : Prop :=
  (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧ ∀ i, (A *ᵥ w) i ≤ 1

theorem isUnitFracMatching_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (w : Fin m → ℝ) :
    IsUnitFracMatching A w ↔ (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧ ∀ i, (A *ᵥ w) i ≤ 1 := by rfl

@[grind =]
theorem isUnitFracMatching_iff {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {w : Fin m → ℝ} :
    IsUnitFracMatching A w ↔ (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧ ∀ i, (A *ᵥ w) i ≤ 1 := by rfl

/-- The `[0, 1]`-weighted fractional matching number of `A : Matrix (Fin n) (Fin m) ℝ`. -/
noncomputable def unitFracMatchingNum {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  sSup {c : ℝ | ∃ w : Fin m → ℝ, IsUnitFracMatching A w ∧ ∑ j, w j = c}

theorem unitFracMatchingNum_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    unitFracMatchingNum A =
      sSup {c : ℝ | ∃ w : Fin m → ℝ, IsUnitFracMatching A w ∧ ∑ j, w j = c} := by rfl

/-- A `[0, 1]`-weighted fractional vertex cover for `A : Matrix (Fin n) (Fin m) ℝ`: weights
`w i ∈ [0, 1]` satisfying `1 ≤ (Aᵀ *ᵥ w) j` for every column `j`. -/
def IsUnitFracVertexCover {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (w : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∀ j, 1 ≤ (Aᵀ *ᵥ w) j

theorem isUnitFracVertexCover_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (w : Fin n → ℝ) :
    IsUnitFracVertexCover A w ↔ (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∀ j, 1 ≤ (Aᵀ *ᵥ w) j := by rfl

@[grind =]
theorem isUnitFracVertexCover_iff {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {w : Fin n → ℝ} :
    IsUnitFracVertexCover A w ↔ (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∀ j, 1 ≤ (Aᵀ *ᵥ w) j := by rfl

/-- The `[0, 1]`-weighted fractional vertex-cover number of `A : Matrix (Fin n) (Fin m) ℝ`. -/
noncomputable def unitFracVertexCoverNum {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  sInf {c : ℝ | ∃ w : Fin n → ℝ, IsUnitFracVertexCover A w ∧ ∑ i, w i = c}

theorem unitFracVertexCoverNum_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    unitFracVertexCoverNum A =
      sInf {c : ℝ | ∃ w : Fin n → ℝ, IsUnitFracVertexCover A w ∧ ∑ i, w i = c} := by rfl

/-- A `[0, 1]`-weighted fractional set cover for `A : Matrix (Fin n) (Fin m) ℝ`: weights
`w j ∈ [0, 1]` satisfying `1 ≤ (A *ᵥ w) i` for every row `i`. -/
def IsUnitFracSetCover {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (w : Fin m → ℝ) : Prop :=
  (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧ ∀ i, 1 ≤ (A *ᵥ w) i

theorem isUnitFracSetCover_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (w : Fin m → ℝ) :
    IsUnitFracSetCover A w ↔ (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧ ∀ i, 1 ≤ (A *ᵥ w) i := by rfl

@[grind =]
theorem isUnitFracSetCover_iff {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {w : Fin m → ℝ} :
    IsUnitFracSetCover A w ↔ (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧ ∀ i, 1 ≤ (A *ᵥ w) i := by rfl

/-- The `[0, 1]`-weighted fractional set-cover number of `A : Matrix (Fin n) (Fin m) ℝ`. -/
noncomputable def unitFracSetCoverNum {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  sInf {c : ℝ | ∃ w : Fin m → ℝ, IsUnitFracSetCover A w ∧ ∑ j, w j = c}

theorem unitFracSetCoverNum_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    unitFracSetCoverNum A =
      sInf {c : ℝ | ∃ w : Fin m → ℝ, IsUnitFracSetCover A w ∧ ∑ j, w j = c} := by rfl

/-- A `[0, 1]`-weighted fractional anticlique for `A : Matrix (Fin n) (Fin m) ℝ`: weights
`w i ∈ [0, 1]` satisfying `(Aᵀ *ᵥ w) j ≤ 1` for every column `j`. -/
def IsUnitFracAnticlique {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (w : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∀ j, (Aᵀ *ᵥ w) j ≤ 1

theorem isUnitFracAnticlique_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (w : Fin n → ℝ) :
    IsUnitFracAnticlique A w ↔ (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∀ j, (Aᵀ *ᵥ w) j ≤ 1 := by rfl

@[grind =]
theorem isUnitFracAnticlique_iff {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {w : Fin n → ℝ} :
    IsUnitFracAnticlique A w ↔ (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∀ j, (Aᵀ *ᵥ w) j ≤ 1 := by rfl

/-- The `[0, 1]`-weighted fractional anticlique number of `A : Matrix (Fin n) (Fin m) ℝ`. -/
noncomputable def unitFracAnticliqueNum {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  sSup {c : ℝ | ∃ w : Fin n → ℝ, IsUnitFracAnticlique A w ∧ ∑ i, w i = c}

theorem unitFracAnticliqueNum_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    unitFracAnticliqueNum A =
      sSup {c : ℝ | ∃ w : Fin n → ℝ, IsUnitFracAnticlique A w ∧ ∑ i, w i = c} := by rfl

@[simp]
theorem isUnitFracSetCover_iff_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (w : Fin m → ℝ) :
    IsUnitFracSetCover A w ↔ IsUnitFracVertexCover Aᵀ w := by
  rw [isUnitFracSetCover_iff, isUnitFracVertexCover_iff, Matrix.transpose_transpose]

@[simp]
theorem isUnitFracAnticlique_iff_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (w : Fin n → ℝ) :
    IsUnitFracAnticlique A w ↔ IsUnitFracMatching Aᵀ w := by
  rw [isUnitFracAnticlique_iff, isUnitFracMatching_iff]

/-- Dual transpose symmetry between `[0, 1]`-weighted fractional set cover and vertex cover. -/
theorem unitFracSetCoverNum_eq_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    unitFracSetCoverNum A = unitFracVertexCoverNum Aᵀ := by
  simp [unitFracSetCoverNum_def, unitFracVertexCoverNum_def]

/-- Dual transpose symmetry between `[0, 1]`-weighted fractional anticlique and matching. -/
theorem unitFracAnticliqueNum_eq_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    unitFracAnticliqueNum A = unitFracMatchingNum Aᵀ := by
  simp [unitFracAnticliqueNum_def, unitFracMatchingNum_def]

private lemma nonneg_of_zero_one {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) (i : Fin n) (j : Fin m) : 0 ≤ A i j := by
  rcases h01 i j with h | h <;> simp [h]

/-- On any `{0, 1}` matrix whose columns each contain at least one `1`, `[0, 1]`-weighted fractional
matchings coincide with `[0, ∞)`-weighted LP fractional matchings, so `unitFracMatchingNum A =
A.fracMatchingNum`. -/
theorem unitFracMatchingNum_eq_fracMatchingNum {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) (hcol : ∀ j, ∃ i, A i j = 1) :
    unitFracMatchingNum A = A.fracMatchingNum := by
  have heq : ∀ w : Fin m → ℝ, IsUnitFracMatching A w ↔ A.IsFracMatching w := fun w ↦ by
    rw [isUnitFracMatching_iff, Matrix.isFracMatching_iff]
    refine ⟨fun ⟨hw, hAw⟩ ↦ ⟨fun j ↦ (hw j).1, hAw⟩, fun ⟨hw0, hAw⟩ ↦ ⟨fun j ↦ ⟨hw0 j, ?_⟩, hAw⟩⟩
    obtain ⟨i, hi⟩ := hcol j
    have hterm : w j ≤ ∑ k : Fin m, A i k * w k := by
      calc w j = A i j * w j := by rw [hi, one_mul]
        _ ≤ ∑ k : Fin m, A i k * w k := Finset.single_le_sum
            (fun k _ ↦ mul_nonneg (nonneg_of_zero_one h01 i k) (hw0 k)) (Finset.mem_univ j)
    exact hterm.trans (hAw i)
  simp only [unitFracMatchingNum_def, Matrix.fracMatchingNum_def, heq]

/-- On any `{0, 1}` matrix whose columns each contain at least one `1`, clamping weights via
`min (w i) 1` preserves fractional vertex-cover feasibility and shows `unitFracVertexCoverNum A =
A.fracVertexCoverNum`. -/
theorem unitFracVertexCoverNum_eq_fracVertexCoverNum {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) (hcol : ∀ j, ∃ i, A i j = 1) :
    unitFracVertexCoverNum A = A.fracVertexCoverNum := by
  have h1_unit : IsUnitFracVertexCover A (fun _ ↦ 1) := by
    refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun j ↦ ?_⟩
    obtain ⟨i, hi⟩ := hcol j
    calc (1 : ℝ) = A i j * 1 := by rw [hi, one_mul]
      _ ≤ ∑ i' : Fin n, A i' j * 1 := Finset.single_le_sum
          (fun i' _ ↦ mul_nonneg (nonneg_of_zero_one h01 i' j) zero_le_one) (Finset.mem_univ i)
      _ = (Aᵀ *ᵥ fun _ ↦ 1) j := by simp [Matrix.mulVec, dotProduct]
  have h1_lp : A.IsFracVertexCover (fun _ ↦ 1) := ⟨fun _ ↦ zero_le_one, h1_unit.2⟩
  have hclamp : ∀ w : Fin n → ℝ, A.IsFracVertexCover w →
      IsUnitFracVertexCover A (fun i ↦ min (w i) 1) ∧ ∑ i, min (w i) 1 ≤ ∑ i, w i := by
    intro w hw
    refine ⟨⟨fun i ↦ ⟨le_min (hw.1 i) zero_le_one, min_le_right _ _⟩, fun j ↦ ?_⟩,
      Finset.sum_le_sum fun i _ ↦ min_le_left _ _⟩
    by_cases hbig : ∃ i : Fin n, A i j = 1 ∧ 1 ≤ w i
    · obtain ⟨i₀, hi₀A, hi₀w⟩ := hbig
      calc (1 : ℝ) = A i₀ j * min (w i₀) 1 := by rw [hi₀A, one_mul, min_eq_right hi₀w]
        _ ≤ ∑ i : Fin n, A i j * min (w i) 1 := Finset.single_le_sum
            (fun i _ ↦ mul_nonneg (nonneg_of_zero_one h01 i j) (le_min (hw.1 i) zero_le_one))
            (Finset.mem_univ i₀)
        _ = (Aᵀ *ᵥ fun i ↦ min (w i) 1) j := by simp [Matrix.mulVec, dotProduct]
    · push Not at hbig
      have hcongr : (Aᵀ *ᵥ fun i ↦ min (w i) 1) j = (Aᵀ *ᵥ w) j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases h01 i j with h0 | h1
        · simp [h0]
        · rw [h1, min_eq_left (hbig i h1).le]
      exact hcongr ▸ hw.2 j
  have hbdd_unit : BddBelow {c : ℝ | ∃ w, IsUnitFracVertexCover A w ∧ ∑ i, w i = c} :=
    ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact Finset.sum_nonneg fun i _ ↦ (hu.1 i).1⟩
  have hbdd_lp : BddBelow {c : ℝ | ∃ w, A.IsFracVertexCover w ∧ ∑ i, w i = c} :=
    ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact Finset.sum_nonneg fun i _ ↦ hu.1 i⟩
  rw [unitFracVertexCoverNum_def, Matrix.fracVertexCoverNum_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, _, h1_lp, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hw', hsum⟩ := hclamp w hw
    exact (csInf_le hbdd_unit ⟨_, hw', rfl⟩).trans hsum
  · refine le_csInf ⟨_, _, h1_unit, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact csInf_le hbdd_lp ⟨w, ⟨fun i ↦ (hw.1 i).1, hw.2⟩, rfl⟩

/-- On any `{0, 1}` matrix whose rows each contain at least one `1`, clamping weights via
`min (w j) 1` shows `unitFracSetCoverNum A = A.fracSetCoverNum`. -/
theorem unitFracSetCoverNum_eq_fracSetCoverNum {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) (hrow : ∀ i, ∃ j, A i j = 1) :
    unitFracSetCoverNum A = A.fracSetCoverNum := by
  rw [unitFracSetCoverNum_eq_transpose, ← A.fracVertexCoverNum_transpose]
  exact unitFracVertexCoverNum_eq_fracVertexCoverNum (fun j i ↦ h01 i j) hrow

/-- On any `{0, 1}` matrix whose rows each contain at least one `1`, `[0, 1]`-weighted fractional
anticliques coincide with `[0, ∞)`-weighted LP fractional anticliques, so `unitFracAnticliqueNum A =
A.fracAnticliqueNum`. -/
theorem unitFracAnticliqueNum_eq_fracAnticliqueNum {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) (hrow : ∀ i, ∃ j, A i j = 1) :
    unitFracAnticliqueNum A = A.fracAnticliqueNum := by
  rw [unitFracAnticliqueNum_eq_transpose, ← A.fracMatchingNum_transpose]
  exact unitFracMatchingNum_eq_fracMatchingNum (fun j i ↦ h01 i j) hrow

end UnitFractionalMatrix

/-! ### 4. Füredi's Theorem, Anticlique–Set-Cover Duality, and Sharpness -/

section FurediAndAnticliqueDuality

/-- `[0, 1]`-weighted matrix formulation of Füredi's fractional matching–vertex-cover duality:
for every `{0, 1}` matrix `A` whose columns each contain at least one `1`,
`unitFracMatchingNum A = unitFracVertexCoverNum A`. -/
theorem unitFracMatchingNum_eq_unitFracVertexCoverNum {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) (hcol : ∀ j, ∃ i, A i j = 1) :
    unitFracMatchingNum A = unitFracVertexCoverNum A := by
  rw [unitFracMatchingNum_eq_fracMatchingNum h01 hcol,
    unitFracVertexCoverNum_eq_fracVertexCoverNum h01 hcol,
    Matrix.fracMatchingNum_eq_fracVertexCoverNum_of_zero_one h01 hcol]

/-- `[0, 1]`-weighted matrix formulation of fractional anticlique–set-cover duality, derived by
applying `unitFracMatchingNum_eq_unitFracVertexCoverNum` to the transpose matrix `Aᵀ`. -/
theorem unitFracAnticliqueNum_eq_unitFracSetCoverNum {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) (hrow : ∀ i, ∃ j, A i j = 1) :
    unitFracAnticliqueNum A = unitFracSetCoverNum A := by
  rw [unitFracAnticliqueNum_eq_transpose, unitFracSetCoverNum_eq_transpose]
  exact unitFracMatchingNum_eq_unitFracVertexCoverNum (fun j i ↦ h01 i j) hrow

/-- Hypergraph and `[0, 1]`-incidence-matrix formulation of Füredi's fractional
matching–vertex-cover duality for a finite hypergraph `H` with nonempty hyperedges. -/
theorem furedi_hypergraph_and_incidence_duality {V : Type*} [Fintype V] {n m : ℕ}
    {H : Hypergraph V} (hne : H.HasNonemptyEdges) {v : Fin n → V} (hv_inj : Function.Injective v)
    (hv_rng : Set.range v = V(H)) {e : Fin m → Set V} (he_inj : Function.Injective e)
    (he_rng : Set.range e = E(H)) :
    H.fracMatchingNum = unitFracMatchingNum (Hypergraph.incidenceMatrix v e) ∧
      H.fracVertexCoverNum = unitFracVertexCoverNum (Hypergraph.incidenceMatrix v e) ∧
      H.fracMatchingNum = H.fracVertexCoverNum := by
  have hcol : ∀ j : Fin m, ∃ i : Fin n, Hypergraph.incidenceMatrix v e i j = 1 := fun j ↦ by
    obtain ⟨u, hu⟩ := hne (e j) (he_rng ▸ Set.mem_range_self j)
    obtain ⟨i, rfl⟩ := hv_rng.symm.subset
      (H.mem_vertexSet_of_mem_edgeSet (he_rng ▸ Set.mem_range_self j) hu)
    exact ⟨i, (Hypergraph.incidenceMatrix_apply_eq_one_iff v e i j).mpr hu⟩
  have h01 := Hypergraph.incidenceMatrix_eq_zero_or_one v e
  refine ⟨?_, ?_, Hypergraph.fracMatchingNum_eq_fracVertexCoverNum hne⟩
  · rw [Hypergraph.fracMatchingNum_eq_incidenceMatrix hv_rng he_inj he_rng,
      unitFracMatchingNum_eq_fracMatchingNum h01 hcol]
  · rw [Hypergraph.fracVertexCoverNum_eq_incidenceMatrix hv_inj hv_rng he_rng,
      unitFracVertexCoverNum_eq_fracVertexCoverNum h01 hcol]

/-- Fractional anticlique–set-cover duality for a finite hypergraph `H` covering `V(H)`, proved by
reducing to `H.setDual` and applying Füredi's fractional matching–vertex-cover theorem to that
dual. -/
theorem hypergraph_fracAnticliqueNum_eq_fracSetCoverNum {V : Type*} [Fintype V] {H : Hypergraph V}
    (hcov : ⋃₀ E(H) = V(H)) :
    H.fracAnticliqueNum = H.fracSetCoverNum := by
  rw [Hypergraph.fracAnticliqueNum_eq_setDual_fracMatchingNum hcov,
    Hypergraph.fracSetCoverNum_eq_setDual_fracVertexCoverNum,
    Hypergraph.fracMatchingNum_eq_fracVertexCoverNum ((H.setDual_hasNonemptyEdges_iff).mpr hcov)]

/-- Sharpness witness showing that an empty hyperedge breaks fractional matching–vertex-cover
duality even for `[0, 1]`-bounded weights: on `Fin 1` with `E(H) = {∅}`, no fractional vertex cover
exists while `[0, 1]`-weighted fractional matchings achieve sum `1`. -/
theorem exists_empty_edge_unitFrac_duality_failure :
    ∃ (H : Hypergraph (Fin 1)) (v : Fin 1 → Fin 1) (e : Fin 1 → Set (Fin 1)),
      Function.Injective v ∧ Set.range v = V(H) ∧
      Function.Injective e ∧ Set.range e = E(H) ∧ ¬ H.HasNonemptyEdges ∧
      (¬ ∃ w, IsUnitFracVertexCover (Hypergraph.incidenceMatrix v e) w) ∧
      unitFracMatchingNum (Hypergraph.incidenceMatrix v e) = 1 ∧
      unitFracMatchingNum (Hypergraph.incidenceMatrix v e) ≠
        unitFracVertexCoverNum (Hypergraph.incidenceMatrix v e) := by
  let H : Hypergraph (Fin 1) :=
    { vertexSet := Set.univ
      edgeSet := {∅}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let v : Fin 1 → Fin 1 := id
  let e : Fin 1 → Set (Fin 1) := fun _ ↦ ∅
  have hv_rng : Set.range v = V(H) := by simp [v, H]
  have he_rng : Set.range e = E(H) := by ext s; simp [e, H]
  have hinc0 : Hypergraph.incidenceMatrix v e = 0 := by
    ext i j
    simp [e]
  have hno_vc : ¬ ∃ w, IsUnitFracVertexCover (Hypergraph.incidenceMatrix v e) w := by
    rintro ⟨w, hw⟩
    have h1 := hw.2 0
    simp [hinc0] at h1
    linarith
  have hvc0 : unitFracVertexCoverNum (Hypergraph.incidenceMatrix v e) = 0 := by
    rw [unitFracVertexCoverNum_def]
    have hemp : {c : ℝ | ∃ w, IsUnitFracVertexCover (Hypergraph.incidenceMatrix v e) w ∧
        ∑ i, w i = c} = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro w hw _
      exact hno_vc ⟨w, hw⟩
    rw [hemp, Real.sInf_empty]
  have hm1 : unitFracMatchingNum (Hypergraph.incidenceMatrix v e) = 1 := by
    rw [unitFracMatchingNum_def, hinc0]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, 0, ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp⟩, by simp⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      simpa using (hw.1 0).2
    · exact le_csSup ⟨1, by rintro _ ⟨w, hw, rfl⟩; simpa using (hw.1 0).2⟩
        ⟨fun _ ↦ 1, ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ by simp⟩, by simp⟩
  refine ⟨H, v, e, Function.injective_id, hv_rng, fun i j _ ↦ Subsingleton.elim i j, he_rng,
    fun hne ↦ (hne ∅ rfl).ne_empty rfl, hno_vc, hm1, ?_⟩
  rw [hm1, hvc0]
  exact one_ne_zero

/-- Sharpness witness showing that an isolated vertex breaks fractional anticlique–set-cover
duality even when all hyperedges are nonempty and weights lie in `[0, 1]`: on `Fin 2` with
`E(H) = {{0}}`, no fractional set cover exists while `[0, 1]`-weighted fractional anticliques
achieve sum `2`. -/
theorem exists_isolated_vertex_unitFrac_duality_failure :
    ∃ (H : Hypergraph (Fin 2)) (v : Fin 2 → Fin 2) (e : Fin 1 → Set (Fin 2)),
      Function.Injective v ∧ Set.range v = V(H) ∧
      Function.Injective e ∧ Set.range e = E(H) ∧ H.HasNonemptyEdges ∧ ⋃₀ E(H) ≠ V(H) ∧
      (¬ ∃ w, IsUnitFracSetCover (Hypergraph.incidenceMatrix v e) w) ∧
      unitFracAnticliqueNum (Hypergraph.incidenceMatrix v e) = 2 ∧
      unitFracAnticliqueNum (Hypergraph.incidenceMatrix v e) ≠
        unitFracSetCoverNum (Hypergraph.incidenceMatrix v e) := by
  let H : Hypergraph (Fin 2) :=
    { vertexSet := Set.univ
      edgeSet := {{0}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let v : Fin 2 → Fin 2 := id
  let e : Fin 1 → Set (Fin 2) := fun _ ↦ {0}
  have hv_rng : Set.range v = V(H) := by simp [v, H]
  have he_rng : Set.range e = E(H) := by ext s; simp [e, H]
  have hne : H.HasNonemptyEdges := fun s hs ↦ by
    rw [Set.mem_singleton_iff.mp hs]
    exact ⟨0, Set.mem_singleton 0⟩
  have hcov_ne : ⋃₀ E(H) ≠ V(H) := fun hcov ↦ by
    have h1 : (1 : Fin 2) ∈ ⋃₀ E(H) := hcov.symm ▸ Set.mem_univ 1
    simp [H] at h1
  have hrow1 : ∀ w : Fin 1 → ℝ, (Hypergraph.incidenceMatrix v e *ᵥ w) 1 = 0 := fun w ↦ by
    simp [Matrix.mulVec, dotProduct, v, e]
  have hno_sc : ¬ ∃ w, IsUnitFracSetCover (Hypergraph.incidenceMatrix v e) w := by
    rintro ⟨w, hw⟩
    have h1 := hw.2 1
    rw [hrow1 w] at h1
    linarith
  have hsc0 : unitFracSetCoverNum (Hypergraph.incidenceMatrix v e) = 0 := by
    rw [unitFracSetCoverNum_def]
    have hemp : {c : ℝ | ∃ w, IsUnitFracSetCover (Hypergraph.incidenceMatrix v e) w ∧
        ∑ j, w j = c} = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro w hw _
      exact hno_sc ⟨w, hw⟩
    rw [hemp, Real.sInf_empty]
  have hcol0 : ∀ w : Fin 2 → ℝ, ((Hypergraph.incidenceMatrix v e)ᵀ *ᵥ w) 0 = w 0 := fun w ↦ by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [v, e]
  have ha2 : unitFracAnticliqueNum (Hypergraph.incidenceMatrix v e) = 2 := by
    rw [unitFracAnticliqueNum_def]
    have hfeas1 : IsUnitFracAnticlique (Hypergraph.incidenceMatrix v e) (fun _ ↦ 1) := by
      refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun j ↦ ?_⟩
      have hj : j = 0 := Subsingleton.elim j 0
      rw [hj, hcol0]
    have hbdd : BddAbove {c : ℝ | ∃ w, IsUnitFracAnticlique (Hypergraph.incidenceMatrix v e) w ∧
        ∑ i, w i = c} := by
      refine ⟨2, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      rw [Fin.sum_univ_two]
      linarith [(hw.1 0).2, (hw.1 1).2]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, 0, ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp⟩, by simp⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [Fin.sum_univ_two]
      linarith [(hw.1 0).2, (hw.1 1).2]
    · exact le_csSup hbdd ⟨fun _ ↦ 1, hfeas1, by norm_num [Fin.sum_univ_two]⟩
  refine ⟨H, v, e, Function.injective_id, hv_rng, fun i j _ ↦ Subsingleton.elim i j, he_rng,
    hne, hcov_ne, hno_sc, ha2, ?_⟩
  rw [ha2, hsc0]
  norm_num

end FurediAndAnticliqueDuality


end Papers.arxiv_2610_09810
