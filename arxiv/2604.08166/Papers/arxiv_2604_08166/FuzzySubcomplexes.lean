module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Perera-Lago, Alvaro Torras-Casas,
   Rocio Gonzalez-Diaz, "L-fuzzy simplicial homology", arXiv:2604.08166 (v1),
   https://arxiv.org/abs/2604.08166v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08166.FuzzyFoundations
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Simplicial Complexes, $L$-Fuzzy Subcomplexes, and Poset Filtrations

This module formalizes Section 5 of Javier Perera-Lago, Alvaro Torras-Casas, and
Rocio Gonzalez-Diaz, *L-fuzzy simplicial homology* (`arXiv:2604.08166v1`), under standard Lean
axioms:

1. **Simplicial complexes, dimension, and crisp subcomplexes** (`simplicesOfDim`, `vertexSet`,
   `complexDim`, `EuclideanSimplicialComplex`, `IsCrispSubcomplex`, `geometricSubcomplex`):
   combinatorial and Euclidean geometric simplicial complexes, $d$-simplices, vertex sets, maximum
   simplex dimension on finite non-empty complexes, geometric face and intersection equivalences,
   and non-empty crisp subcomplexes.
2. **$L$-fuzzy subcomplexes and chromatic TDA** (`IsLFuzzySubcomplex`, `LFuzzySubcomplex`,
   `chromaticSubcomplex`): face-antitone membership functions on `Δ.faces`, pointwise complete and
   completely distributive lattice structures, the vertex-singleton meet bound, and free
   distributive lattice subcomplexes induced by vertex colorings with full support and monochromatic
   generator cuts.
3. **Level cuts, support complexes, restrictions, and functoriality**
   (`LFuzzySubcomplex.cutComplex`, `LFuzzySubcomplex.cutComplexFunctor`,
   `LFuzzySubcomplex.supportComplex`, `LFuzzySubcomplex.restrict`,
   `LFuzzySubcomplex.restrictToSupport`): arbitrary meets and joins of $L$-fuzzy subcomplexes,
   threshold cut subcomplexes and their contravariant functor into `Set.Iic Δ`, support complexes
   as suprema of positive cuts, restriction to subcomplexes and to the support complex, a concrete
   planar geometric counterexample for the bottom $L$-fuzzy subcomplex, and the sharp non-bottom
   characterization of crisp support subcomplexes.
4. **Poset filtrations, up-set lattices, and fuzzy representation theorems**
   (`SimplicialFiltration`, `DecreasingSimplicialFiltration`, `UpSetPoset`, `principalUpSet`,
   `filtrationSubcomplex`, `inducedDecreasingFiltration`, `filtrationFuzzySubcomplex`): covariant
   and contravariant simplicial filtrations over preorders, the completely distributive lattice of
   up-sets ordered by forward inclusion, characterization of decreasing filtrations over a CDL
   arising as level cuts of an $L$-fuzzy subcomplex, and canonical representation of arbitrary poset
   filtrations as `UpSetPoset P`-fuzzy subcomplexes.

## Main declarations

- `Papers.arxiv_2604_08166.simplicesOfDim`, `Papers.arxiv_2604_08166.vertexSet`,
  `Papers.arxiv_2604_08166.complexDim`, `Papers.arxiv_2604_08166.EuclideanSimplicialComplex`,
  `Papers.arxiv_2604_08166.IsCrispSubcomplex`, `Papers.arxiv_2604_08166.CrispSubcomplexSet`,
  `Papers.arxiv_2604_08166.geometricSubcomplex`.
- `Papers.arxiv_2604_08166.IsLFuzzySubcomplex`, `Papers.arxiv_2604_08166.LFuzzySubcomplex`,
  `Papers.arxiv_2604_08166.LFuzzySubcomplex.le_biInf_singleton`,
  `Papers.arxiv_2604_08166.chromaticSubcomplex`,
  `Papers.arxiv_2604_08166.bot_lt_chromaticSubcomplex`.
- `Papers.arxiv_2604_08166.LFuzzySubcomplex.cutComplex`,
  `Papers.arxiv_2604_08166.LFuzzySubcomplex.cutComplexFunctor`,
  `Papers.arxiv_2604_08166.LFuzzySubcomplex.supportComplex`,
  `Papers.arxiv_2604_08166.LFuzzySubcomplex.restrict`,
  `Papers.arxiv_2604_08166.LFuzzySubcomplex.restrictToSupport`,
  `Papers.arxiv_2604_08166.planarEdgeComplex`,
  `Papers.arxiv_2604_08166.bot_lfuzzySubcomplex_not_isCrispSubcomplex`,
  `Papers.arxiv_2604_08166.LFuzzySubcomplex.isCrispSubcomplex_supportComplex_iff_ne_bot`.
- `Papers.arxiv_2604_08166.SimplicialFiltration`,
  `Papers.arxiv_2604_08166.DecreasingSimplicialFiltration`,
  `Papers.arxiv_2604_08166.UpSetPoset`, `Papers.arxiv_2604_08166.principalUpSet`,
  `Papers.arxiv_2604_08166.principalUpSetFunctor`,
  `Papers.arxiv_2604_08166.filtrationSubcomplex`,
  `Papers.arxiv_2604_08166.exists_lfuzzySubcomplex_cutComplex_eq_iff`,
  `Papers.arxiv_2604_08166.inducedDecreasingFiltration`,
  `Papers.arxiv_2604_08166.filtrationFuzzySubcomplex`,
  `Papers.arxiv_2604_08166.exists_lfuzzySubcomplex_inducedDecreasingFiltration`.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2604.08166v1`):

- `\label{sec:lfuzzysubcomplexes}`, `\label{def:simplicial_complex}` (Section 5, Definition 5.1):
  `simplicesOfDim`, `vertexSet`, `vertexSet_eq_biUnion_faces`, `complexDim`,
  `simplicesOfDim_complexDim_nonempty`, `simplicesOfDim_eq_empty_of_gt_complexDim`,
  `isGreatest_complexDim`, `EuclideanSimplicialComplex`, `geometric_face_subset_iff`,
  `geometric_face_ssubset_iff`, `geometric_disjoint_or_exists_inter_eq_convexHull`,
  `geometric_inter_eq_empty_or_common_face`.
- `\label{def:subcomplex}` (Definition 5.2): `IsCrispSubcomplex`, `CrispSubcomplexSet`,
  `geometricSubcomplex`.
- `\label{def:lfuzzysubcomplex}` (Definition 5.3): `IsLFuzzySubcomplex`, `LFuzzySubcomplex`,
  `LFuzzySubcomplex.instCompleteLattice`, `LFuzzySubcomplex.instCompletelyDistribLattice`,
  `LFuzzySubcomplex.le_biInf_singleton`.
- `\label{exa:chroTDA}` (Example 5.4): `chromaticSubcomplex`,
  `chromaticSubcomplex_eq_formalMeet_image`, `bot_lt_chromaticSubcomplex`,
  `supportComplex_chromaticSubcomplex`, `mem_cutComplex_chromaticSubcomplex_gen_iff`.
- `\label{prop:subcomplexesproperties}` (Proposition 5.5): `isLFuzzySubcomplex_iInf`,
  `isLFuzzySubcomplex_iSup`, `LFuzzySubcomplex.cutComplex`,
  `LFuzzySubcomplex.cutComplex_faces_eq_empty_or_isCrispSubcomplex`,
  `LFuzzySubcomplex.cutComplexFunctor`, `LFuzzySubcomplex.supportComplex`,
  `LFuzzySubcomplex.supportComplex_eq_biSup_cutComplex`, `LFuzzySubcomplex.restrict`,
  `LFuzzySubcomplex.restrictToSupport`, `bot_lfuzzySubcomplex_not_isCrispSubcomplex`,
  `LFuzzySubcomplex.supportComplex_faces_eq_empty_or_isCrispSubcomplex`,
  `LFuzzySubcomplex.isCrispSubcomplex_supportComplex_iff_ne_bot`.
- `\label{def:filtration}` (Definition 5.6): `SimplicialFiltration`,
  `simplicialFiltrationFunctorEquiv`, `SimplicialFiltration.totalComplex`,
  `DecreasingSimplicialFiltration`, `decreasingSimplicialFiltrationFunctorEquiv`,
  `DecreasingSimplicialFiltration.totalComplex`.
- `\label{def:upset}`, `\label{prop:upsetcdl}` (Definition 5.7, Proposition 5.8): `UpSetPoset`,
  `UpSetPoset.instCompletelyDistribLattice`, `principalUpSet`, `principalUpSet_antitone`,
  `principalUpSetFunctor`.
- `\label{prop:filtration-fuzzy-characterisation}` (Proposition 5.9): `filtrationSubcomplex`,
  `exists_lfuzzySubcomplex_cutComplex_eq_iff`, `exists_lfuzzySubcomplex_cutComplex_eq_iff_iInf_Iic`,
  `exists_lfuzzySubcomplex_cutComplex_eq_iff_nonempty`,
  `exists_decreasingSimplicialFiltration_not_exists_lfuzzySubcomplex`.
- `\label{prop:any-filtration-is-fuzzy}` (Proposition 5.10): `inducedDecreasingFiltration`,
  `inducedDecreasingFiltration_principalUpSet`, `totalComplex_inducedDecreasingFiltration`,
  `filtrationFuzzySubcomplex`, `cutComplex_filtrationFuzzySubcomplex`,
  `exists_lfuzzySubcomplex_inducedDecreasingFiltration`,
  `cutComplex_filtrationFuzzySubcomplex_principalUpSet`.

## Formalization Notes

- `arXiv:2604.08166v1`, Section 5, Proposition 5.5(3):
  Definition 5.2 requires every crisp subcomplex of `Δ` to be non-empty,
  whereas Definition 5.3 admits the constant-zero $L$-fuzzy
  subcomplex `⊥` (sending every simplex of `Δ` to `⊥ : L`), whose support `μ^*` is empty. On the
  non-empty finite geometric 1-complex `planarEdgeComplex` in `EuclideanSpace ℝ (Fin 2)` valued in
  the non-degenerate completely distributive lattice `FreeDistribLattice (Fin 2)`,
  `bot_lfuzzySubcomplex_not_isCrispSubcomplex` shows that `(⊥.supportComplex).faces = ∅` and hence
  `¬ IsCrispSubcomplex Δ ⊥.supportComplex`. The sharp repaired statement is proved in
  `LFuzzySubcomplex.supportComplex_faces_eq_empty_or_isCrispSubcomplex` and
  `LFuzzySubcomplex.isCrispSubcomplex_supportComplex_iff_ne_bot`: the support is either empty or a
  crisp subcomplex of `Δ`, and is a crisp subcomplex if and only if `μ ≠ ⊥` (equivalently
  `∃ σ : Δ.faces, ⊥ < μ σ`).
-/

@[expose] public section

namespace Papers.arxiv_2604_08166

@[simp] private lemma notMem_bot_faces {V : Type*} (σ : Finset V) :
    σ ∉ (⊥ : PreAbstractSimplicialComplex V).faces := id

private lemma faces_sSup {V : Type*} (S : Set (PreAbstractSimplicialComplex V)) :
    (sSup S).faces = ⋃ K ∈ S, K.faces := rfl

private lemma faces_iSup {ι : Sort*} {V : Type*} (f : ι → PreAbstractSimplicialComplex V) :
    (⨆ i, f i).faces = ⋃ i, (f i).faces := by
  rw [iSup, faces_sSup, Set.biUnion_range]

/-! ### Simplicial Complexes, Dimension, and Crisp Subcomplexes -/

section SimplicialComplexes

variable {V : Type*}

/-- The set `Δ_d` of $d$-simplices of a simplicial complex `Δ`, consisting of all faces of `Δ`
whose spanning vertex set has cardinality `d + 1`. -/
def simplicesOfDim (Δ : PreAbstractSimplicialComplex V) (d : ℕ) : Set (Finset V) :=
  {σ ∈ Δ.faces | σ.card = d + 1}

lemma simplicesOfDim_def (Δ : PreAbstractSimplicialComplex V) (d : ℕ) :
    simplicesOfDim Δ d = {σ ∈ Δ.faces | σ.card = d + 1} := rfl

@[simp, grind =] lemma mem_simplicesOfDim_iff {Δ : PreAbstractSimplicialComplex V} {d : ℕ}
    {σ : Finset V} : σ ∈ simplicesOfDim Δ d ↔ σ ∈ Δ.faces ∧ σ.card = d + 1 := Iff.rfl

/-- Every $d$-simplex of `Δ` is a face of `Δ`. -/
theorem simplicesOfDim_subset_faces (Δ : PreAbstractSimplicialComplex V) (d : ℕ) :
    simplicesOfDim Δ d ⊆ Δ.faces := fun _ hσ ↦ hσ.1

/-- When `Δ` has finitely many faces, each set `simplicesOfDim Δ d` is finite. -/
theorem finite_simplicesOfDim (Δ : PreAbstractSimplicialComplex V) [Finite Δ.faces] (d : ℕ) :
    (simplicesOfDim Δ d).Finite :=
  (Set.toFinite Δ.faces).subset (simplicesOfDim_subset_faces Δ d)

/-- Every face `σ ∈ Δ.faces` belongs to `simplicesOfDim Δ (σ.card - 1)`. -/
theorem mem_simplicesOfDim_card_pred {Δ : PreAbstractSimplicialComplex V} {σ : Finset V}
    (hσ : σ ∈ Δ.faces) : σ ∈ simplicesOfDim Δ (σ.card - 1) :=
  ⟨hσ, (Nat.sub_add_cancel (Finset.card_pos.mpr (Δ.isRelLowerSet_faces hσ).1)).symm⟩

/-- The set of faces of `Δ` partitions as the indexed union of `simplicesOfDim Δ d` over `d : ℕ`. -/
theorem faces_eq_iUnion_simplicesOfDim (Δ : PreAbstractSimplicialComplex V) :
    Δ.faces = ⋃ d : ℕ, simplicesOfDim Δ d := by
  ext σ; simp only [Set.mem_iUnion, mem_simplicesOfDim_iff]
  exact ⟨fun hσ ↦ ⟨σ.card - 1, mem_simplicesOfDim_card_pred hσ⟩, fun ⟨_, hσ, _⟩ ↦ hσ⟩

/-- Simplex sets of distinct dimensions are disjoint. -/
theorem disjoint_simplicesOfDim (Δ : PreAbstractSimplicialComplex V) {d₁ d₂ : ℕ} (h : d₁ ≠ d₂) :
    Disjoint (simplicesOfDim Δ d₁) (simplicesOfDim Δ d₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h (Nat.succ.inj (h₁.2.symm.trans h₂.2))

/-- The vertex set of a simplicial complex `Δ`, consisting of all `v : V` whose singleton `{v}` is
a face of `Δ`. -/
def vertexSet (Δ : PreAbstractSimplicialComplex V) : Set V := {v : V | ({v} : Finset V) ∈ Δ.faces}

lemma vertexSet_def (Δ : PreAbstractSimplicialComplex V) :
    vertexSet Δ = {v : V | ({v} : Finset V) ∈ Δ.faces} := rfl

@[simp, grind =] lemma mem_vertexSet_iff {Δ : PreAbstractSimplicialComplex V} {v : V} :
    v ∈ vertexSet Δ ↔ ({v} : Finset V) ∈ Δ.faces := Iff.rfl

/-- The vertex set of `Δ` equals the union of the vertex sets of all simplices in `Δ`. -/
theorem vertexSet_eq_biUnion_faces (Δ : PreAbstractSimplicialComplex V) :
    vertexSet Δ = ⋃ σ ∈ Δ.faces, (σ : Set V) := by
  ext v; simp only [mem_vertexSet_iff, Set.mem_iUnion, Finset.mem_coe, exists_prop]
  exact ⟨fun hv ↦ ⟨{v}, hv, Finset.mem_singleton_self v⟩,
    fun ⟨σ, hσ, hv⟩ ↦ (Δ.isRelLowerSet_faces hσ).2
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)⟩

/-- Mapping `v ↦ {v}` identifies `vertexSet Δ` with the set `simplicesOfDim Δ 0` of $0$-simplices.
-/
theorem image_singleton_vertexSet_eq_simplicesOfDim_zero (Δ : PreAbstractSimplicialComplex V) :
    (fun v : V ↦ ({v} : Finset V)) '' vertexSet Δ = simplicesOfDim Δ 0 := by
  ext σ
  simp only [Set.mem_image, mem_vertexSet_iff, mem_simplicesOfDim_iff, Nat.zero_add,
    Finset.card_eq_one]
  exact ⟨fun ⟨v, hv, hσ⟩ ↦ ⟨hσ ▸ hv, v, hσ.symm⟩, fun ⟨hσ, v, hv⟩ ↦ ⟨v, hv ▸ hσ, hv.symm⟩⟩

/-- The combinatorial dimension of a finite non-empty simplicial complex `Δ`, defined as the
maximum `σ.card - 1` over all faces `σ ∈ Δ.faces`. -/
noncomputable def complexDim (Δ : PreAbstractSimplicialComplex V) [Finite Δ.faces]
    (hne : Δ.faces.Nonempty) : ℕ :=
  (Set.toFinite Δ.faces).toFinset.sup'
    ((Set.toFinite Δ.faces).toFinset_nonempty.mpr hne) (fun σ ↦ σ.card - 1)

/-- The top-dimensional simplex set `simplicesOfDim Δ (complexDim Δ hne)` is non-empty. -/
theorem simplicesOfDim_complexDim_nonempty (Δ : PreAbstractSimplicialComplex V) [Finite Δ.faces]
    (hne : Δ.faces.Nonempty) : (simplicesOfDim Δ (complexDim Δ hne)).Nonempty := by
  have hfin : (Set.toFinite Δ.faces).toFinset.Nonempty :=
    (Set.toFinite Δ.faces).toFinset_nonempty.mpr hne
  obtain ⟨σ, hσFin, hsup⟩ := Finset.exists_mem_eq_sup' hfin (fun τ : Finset V ↦ τ.card - 1)
  have hσ : σ ∈ Δ.faces := (Set.toFinite Δ.faces).mem_toFinset.mp hσFin
  exact ⟨σ, by simpa only [complexDim, hsup] using mem_simplicesOfDim_card_pred hσ⟩

/-- Every non-empty `simplicesOfDim Δ d` has degree `d ≤ complexDim Δ hne`. -/
theorem le_complexDim_of_simplicesOfDim_nonempty {Δ : PreAbstractSimplicialComplex V}
    [Finite Δ.faces] (hne : Δ.faces.Nonempty) {d : ℕ} (hd : (simplicesOfDim Δ d).Nonempty) :
    d ≤ complexDim Δ hne := by
  obtain ⟨σ, hσ, hcard⟩ := hd
  have hσFin : σ ∈ (Set.toFinite Δ.faces).toFinset := (Set.toFinite Δ.faces).mem_toFinset.mpr hσ
  have hd_eq : d = σ.card - 1 := by omega
  rw [hd_eq, complexDim]; exact Finset.le_sup' (fun τ : Finset V ↦ τ.card - 1) hσFin

/-- Every simplex set `simplicesOfDim Δ d` in degree `d > complexDim Δ hne` is empty. -/
theorem simplicesOfDim_eq_empty_of_gt_complexDim {Δ : PreAbstractSimplicialComplex V}
    [Finite Δ.faces] (hne : Δ.faces.Nonempty) {d : ℕ} (hd : complexDim Δ hne < d) :
    simplicesOfDim Δ d = ∅ := by
  by_contra hne_d
  exact hd.not_ge (le_complexDim_of_simplicesOfDim_nonempty hne
    (Set.nonempty_iff_ne_empty.mpr hne_d))

/-- `complexDim Δ hne` is the greatest `d : ℕ` with `(simplicesOfDim Δ d).Nonempty`. -/
theorem isGreatest_complexDim (Δ : PreAbstractSimplicialComplex V) [Finite Δ.faces]
    (hne : Δ.faces.Nonempty) :
    IsGreatest {d : ℕ | (simplicesOfDim Δ d).Nonempty} (complexDim Δ hne) :=
  ⟨simplicesOfDim_complexDim_nonempty Δ hne,
    fun _ hd ↦ le_complexDim_of_simplicesOfDim_nonempty hne hd⟩

/-- `complexDim Δ hne` coincides with `sSup {d : ℕ | (simplicesOfDim Δ d).Nonempty}`. -/
theorem complexDim_eq_sSup (Δ : PreAbstractSimplicialComplex V) [Finite Δ.faces]
    (hne : Δ.faces.Nonempty) :
    complexDim Δ hne = sSup {d : ℕ | (simplicesOfDim Δ d).Nonempty} :=
  (isGreatest_complexDim Δ hne).csSup_eq.symm

/-! #### Geometric Simplicial Complexes and Crisp Subcomplexes -/

/-- A geometric simplicial complex in Euclidean space $\mathbb{R}^n$, realized as
`Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))`. -/
abbrev EuclideanSimplicialComplex (n : ℕ) : Type :=
  Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))

/-- For any geometric simplicial complex `K`, `vertexSet K.toPreAbstractSimplicialComplex` agrees
with `K.vertices`. -/
@[simp] theorem vertexSet_toPreAbstractSimplicialComplex {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (K : Geometry.SimplicialComplex 𝕜 E) :
    vertexSet K.toPreAbstractSimplicialComplex = K.vertices := rfl

/-- Geometric face inclusion equivalence: for `σ₁, σ₂ ∈ K.faces`,
`convexHull ℝ ↑σ₁ ⊆ convexHull ℝ ↑σ₂` holds if and only if `σ₁ ⊆ σ₂`. -/
theorem geometric_face_subset_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) {σ₁ σ₂ : Finset E}
    (hσ₁ : σ₁ ∈ K.faces) (hσ₂ : σ₂ ∈ K.faces) :
    convexHull ℝ (σ₁ : Set E) ⊆ convexHull ℝ (σ₂ : Set E) ↔ σ₁ ⊆ σ₂ :=
  K.face_subset_face_iff hσ₁ hσ₂

/-- Geometric proper-face equivalence: for `σ₁, σ₂ ∈ K.faces`,
`convexHull ℝ ↑σ₁ ⊂ convexHull ℝ ↑σ₂` holds if and only if `σ₁ ⊂ σ₂`. -/
theorem geometric_face_ssubset_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) {σ₁ σ₂ : Finset E}
    (hσ₁ : σ₁ ∈ K.faces) (hσ₂ : σ₂ ∈ K.faces) :
    convexHull ℝ (σ₁ : Set E) ⊂ convexHull ℝ (σ₂ : Set E) ↔ σ₁ ⊂ σ₂ := by
  rw [ssubset_iff_subset_not_subset, ssubset_iff_subset_not_subset,
    K.face_subset_face_iff hσ₁ hσ₂, K.face_subset_face_iff hσ₂ hσ₁]

/-- Geometric simplex intersection property: the convex hulls of any two simplices of `K` are
either disjoint or intersect in the convex hull of a face of `K`. -/
theorem geometric_disjoint_or_exists_inter_eq_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) {σ₁ σ₂ : Finset E}
    (hσ₁ : σ₁ ∈ K.faces) (hσ₂ : σ₂ ∈ K.faces) :
    Disjoint (convexHull ℝ (σ₁ : Set E)) (convexHull ℝ (σ₂ : Set E)) ∨
      ∃ τ ∈ K.faces, convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) =
        convexHull ℝ (τ : Set E) :=
  K.disjoint_or_exists_inter_eq_convexHull hσ₁ hσ₂

/-- Refined geometric intersection property: the intersection of the convex hulls of two simplices
`σ₁, σ₂ ∈ K.faces` is either empty or the convex hull of their common face `σ₁ ∩ σ₂ ∈ K.faces`. -/
theorem geometric_inter_eq_empty_or_common_face {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) {σ₁ σ₂ : Finset E}
    (hσ₁ : σ₁ ∈ K.faces) (hσ₂ : σ₂ ∈ K.faces) :
    convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) = ∅ ∨
      ∃ τ ∈ K.faces, τ ⊆ σ₁ ∧ τ ⊆ σ₂ ∧
        convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) = convexHull ℝ (τ : Set E) := by
  classical
  rcases (convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E)).eq_empty_or_nonempty with h | hne
  · exact Or.inl h
  · right
    have hne_inter : (σ₁ ∩ σ₂).Nonempty := by
      have hconv : (convexHull ℝ ((σ₁ ∩ σ₂ : Finset E) : Set E)).Nonempty := by
        rw [Finset.coe_inter]; exact hne.mono (K.inter_subset_convexHull hσ₁ hσ₂)
      exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp hconv)
    refine ⟨σ₁ ∩ σ₂, K.down_closed hσ₁ Finset.inter_subset_left hne_inter,
      Finset.inter_subset_left, Finset.inter_subset_right, ?_⟩
    rw [Finset.coe_inter, K.convexHull_inter_convexHull hσ₁ hσ₂]

/-- A subcomplex `Γ` of `Δ` is a *crisp subcomplex* if `Γ ≤ Δ` (`Γ.faces ⊆ Δ.faces`) and `Γ` has
at least one face (`Γ.faces.Nonempty`). -/
def IsCrispSubcomplex (Δ Γ : PreAbstractSimplicialComplex V) : Prop :=
  Γ ≤ Δ ∧ Γ.faces.Nonempty

lemma isCrispSubcomplex_def (Δ Γ : PreAbstractSimplicialComplex V) :
    IsCrispSubcomplex Δ Γ ↔ Γ ≤ Δ ∧ Γ.faces.Nonempty := Iff.rfl

@[simp, grind =] lemma isCrispSubcomplex_iff {Δ Γ : PreAbstractSimplicialComplex V} :
    IsCrispSubcomplex Δ Γ ↔ Γ ≤ Δ ∧ Γ.faces.Nonempty := Iff.rfl

theorem IsCrispSubcomplex.le {Δ Γ : PreAbstractSimplicialComplex V}
    (h : IsCrispSubcomplex Δ Γ) : Γ ≤ Δ := h.1

theorem IsCrispSubcomplex.nonempty {Δ Γ : PreAbstractSimplicialComplex V}
    (h : IsCrispSubcomplex Δ Γ) : Γ.faces.Nonempty := h.2

theorem IsCrispSubcomplex.ne_bot {Δ Γ : PreAbstractSimplicialComplex V}
    (h : IsCrispSubcomplex Δ Γ) : Γ ≠ ⊥ := by
  rintro rfl; obtain ⟨_, hσ⟩ := h.2; exact hσ

/-- `IsCrispSubcomplex Δ Γ` holds if and only if `Γ ≤ Δ` and `Γ ≠ ⊥`. -/
theorem isCrispSubcomplex_iff_le_and_ne_bot {Δ Γ : PreAbstractSimplicialComplex V} :
    IsCrispSubcomplex Δ Γ ↔ Γ ≤ Δ ∧ Γ ≠ ⊥ := by
  refine ⟨fun h ↦ ⟨h.1, h.ne_bot⟩, fun ⟨hle, hne⟩ ↦ ⟨hle, ?_⟩⟩
  rw [Set.nonempty_iff_ne_empty]; intro hemp; apply hne; ext σ; simp [hemp]

/-- Every non-empty simplicial complex is a crisp subcomplex of itself. -/
theorem isCrispSubcomplex_self {Δ : PreAbstractSimplicialComplex V} (hne : Δ.faces.Nonempty) :
    IsCrispSubcomplex Δ Δ := ⟨le_rfl, hne⟩

/-- Crisp subcomplex inclusion is transitive. -/
theorem IsCrispSubcomplex.trans {Δ₁ Δ₂ Δ₃ : PreAbstractSimplicialComplex V}
    (h₁₂ : IsCrispSubcomplex Δ₂ Δ₁) (h₂₃ : IsCrispSubcomplex Δ₃ Δ₂) :
    IsCrispSubcomplex Δ₃ Δ₁ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2⟩

/-- The empty complex `⊥` is never a crisp subcomplex. -/
theorem not_isCrispSubcomplex_bot (Δ : PreAbstractSimplicialComplex V) :
    ¬ IsCrispSubcomplex Δ ⊥ := fun h ↦ h.ne_bot rfl

/-- The set `Sub(Δ)` of all crisp subcomplexes of `Δ`. -/
def CrispSubcomplexSet (Δ : PreAbstractSimplicialComplex V) :
    Set (PreAbstractSimplicialComplex V) := {Γ | IsCrispSubcomplex Δ Γ}

@[simp, grind =] lemma mem_crispSubcomplexSet_iff {Δ Γ : PreAbstractSimplicialComplex V} :
    Γ ∈ CrispSubcomplexSet Δ ↔ IsCrispSubcomplex Δ Γ := Iff.rfl

/-- Canonical lift of any combinatorial subcomplex `Γ ≤ K.toPreAbstractSimplicialComplex` to a
geometric simplicial complex in `E` inheriting affine independence and convex-hull intersection
compatibility from `K`. -/
def geometricSubcomplex {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (K : Geometry.SimplicialComplex 𝕜 E) (Γ : PreAbstractSimplicialComplex E)
    (hΓ : Γ ≤ K.toPreAbstractSimplicialComplex) : Geometry.SimplicialComplex 𝕜 E where
  toPreAbstractSimplicialComplex := Γ
  indep hs := K.indep (hΓ hs)
  inter_subset_convexHull hs ht := K.inter_subset_convexHull (hΓ hs) (hΓ ht)

@[simp] theorem geometricSubcomplex_toPreAbstractSimplicialComplex {𝕜 E : Type*} [Ring 𝕜]
    [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E] (K : Geometry.SimplicialComplex 𝕜 E)
    (Γ : PreAbstractSimplicialComplex E) (hΓ : Γ ≤ K.toPreAbstractSimplicialComplex) :
    (geometricSubcomplex K Γ hΓ).toPreAbstractSimplicialComplex = Γ := rfl

@[simp] theorem geometricSubcomplex_faces {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (K : Geometry.SimplicialComplex 𝕜 E) (Γ : PreAbstractSimplicialComplex E)
    (hΓ : Γ ≤ K.toPreAbstractSimplicialComplex) :
    (geometricSubcomplex K Γ hΓ).faces = Γ.faces := rfl

theorem geometricSubcomplex_le {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (K : Geometry.SimplicialComplex 𝕜 E) (Γ : PreAbstractSimplicialComplex E)
    (hΓ : Γ ≤ K.toPreAbstractSimplicialComplex) :
    geometricSubcomplex K Γ hΓ ≤ K := hΓ

end SimplicialComplexes

/-! ### $L$-Fuzzy Subcomplexes and Chromatic Simplicial Complexes -/

section LFuzzySubcomplexes

variable {V L C : Type*}

/-- Predicate characterizing when an $L$-fuzzy subset `μ` on the faces of `Δ` is an *$L$-fuzzy
subcomplex*: whenever `σ₁ ⊆ σ₂` are faces of `Δ`, `μ σ₂ ≤ μ σ₁`. -/
def IsLFuzzySubcomplex (Δ : PreAbstractSimplicialComplex V) [Preorder L]
    (μ : FuzzySet.LFuzzySet L Δ.faces) : Prop :=
  ∀ ⦃σ₁ σ₂ : Δ.faces⦄, (σ₁ : Finset V) ⊆ (σ₂ : Finset V) → μ σ₂ ≤ μ σ₁

lemma isLFuzzySubcomplex_def (Δ : PreAbstractSimplicialComplex V) [Preorder L]
    (μ : FuzzySet.LFuzzySet L Δ.faces) :
    IsLFuzzySubcomplex Δ μ ↔
      ∀ ⦃σ₁ σ₂ : Δ.faces⦄, (σ₁ : Finset V) ⊆ (σ₂ : Finset V) → μ σ₂ ≤ μ σ₁ := Iff.rfl

@[simp, grind =] lemma isLFuzzySubcomplex_iff {Δ : PreAbstractSimplicialComplex V} [Preorder L]
    {μ : FuzzySet.LFuzzySet L Δ.faces} :
    IsLFuzzySubcomplex Δ μ ↔
      ∀ ⦃σ₁ σ₂ : Δ.faces⦄, (σ₁ : Finset V) ⊆ (σ₂ : Finset V) → μ σ₂ ≤ μ σ₁ := Iff.rfl

/-- Arbitrary infima of $L$-fuzzy subcomplexes in `FuzzySet.LFuzzySet L Δ.faces` remain $L$-fuzzy
subcomplexes. -/
theorem isLFuzzySubcomplex_iInf {ι : Sort*} {Δ : PreAbstractSimplicialComplex V}
    [CompleteLattice L] {μ : ι → FuzzySet.LFuzzySet L Δ.faces}
    (hμ : ∀ i, IsLFuzzySubcomplex Δ (μ i)) : IsLFuzzySubcomplex Δ (⨅ i, μ i) := by
  intro σ₁ σ₂ hsub; simp only [FuzzySet.LFuzzySet.iInf_apply]; exact iInf_mono fun i ↦ hμ i hsub

/-- Arbitrary suprema of $L$-fuzzy subcomplexes in `FuzzySet.LFuzzySet L Δ.faces` remain $L$-fuzzy
subcomplexes. -/
theorem isLFuzzySubcomplex_iSup {ι : Sort*} {Δ : PreAbstractSimplicialComplex V}
    [CompleteLattice L] {μ : ι → FuzzySet.LFuzzySet L Δ.faces}
    (hμ : ∀ i, IsLFuzzySubcomplex Δ (μ i)) : IsLFuzzySubcomplex Δ (⨆ i, μ i) := by
  intro σ₁ σ₂ hsub; simp only [FuzzySet.LFuzzySet.iSup_apply]; exact iSup_mono fun i ↦ hμ i hsub

/-- Bundled $L$-fuzzy subcomplex of a simplicial complex `Δ`, consisting of an $L$-fuzzy subset
`toLFuzzySet : FuzzySet.LFuzzySet L Δ.faces` whose membership grades are antitone with respect to
face inclusion. -/
structure LFuzzySubcomplex (Δ : PreAbstractSimplicialComplex V) (L : Type*) [Preorder L] where
  /-- The underlying $L$-fuzzy subset on `Δ.faces`. -/
  toLFuzzySet : FuzzySet.LFuzzySet L Δ.faces
  /-- Antitonicity of membership grades with respect to simplex inclusion. -/
  antitone_faces : ∀ ⦃σ₁ σ₂ : Δ.faces⦄, (σ₁ : Finset V) ⊆ (σ₂ : Finset V) →
    toLFuzzySet σ₂ ≤ toLFuzzySet σ₁

namespace LFuzzySubcomplex

section Preorder

variable {Δ : PreAbstractSimplicialComplex V} [Preorder L]

/-- Coercion of an `LFuzzySubcomplex Δ L` to its membership function `Δ.faces → L`. -/
instance instCoeFun : CoeFun (LFuzzySubcomplex Δ L) (fun _ ↦ Δ.faces → L) where
  coe μ := μ.toLFuzzySet

@[simp] lemma mk_apply (μ : FuzzySet.LFuzzySet L Δ.faces)
    (h : ∀ ⦃σ₁ σ₂ : Δ.faces⦄, (σ₁ : Finset V) ⊆ (σ₂ : Finset V) → μ σ₂ ≤ μ σ₁) (σ : Δ.faces) :
    (LFuzzySubcomplex.mk μ h) σ = μ σ := rfl

/-- Extensionality for $L$-fuzzy subcomplexes by evaluation on every face `σ : Δ.faces`. -/
@[ext] theorem ext {μ₁ μ₂ : LFuzzySubcomplex Δ L} (h : ∀ σ : Δ.faces, μ₁ σ = μ₂ σ) : μ₁ = μ₂ := by
  cases μ₁; cases μ₂; congr; ext σ; exact h σ

theorem toLFuzzySet_injective : Function.Injective (toLFuzzySet (Δ := Δ) (L := L)) :=
  fun _ _ h ↦ ext fun σ ↦ congrArg (fun ν : FuzzySet.LFuzzySet L Δ.faces ↦ ν σ) h

/-- Every `μ : LFuzzySubcomplex Δ L` satisfies `IsLFuzzySubcomplex Δ μ.toLFuzzySet`. -/
theorem isLFuzzySubcomplex (μ : LFuzzySubcomplex Δ L) : IsLFuzzySubcomplex Δ μ.toLFuzzySet :=
  μ.antitone_faces

instance instLE : LE (LFuzzySubcomplex Δ L) where le μ₁ μ₂ := ∀ σ : Δ.faces, μ₁ σ ≤ μ₂ σ

instance instPreorder : Preorder (LFuzzySubcomplex Δ L) where
  le := (· ≤ ·)
  le_refl μ σ := le_refl (μ σ)
  le_trans _ _ _ h₁₂ h₂₃ σ := (h₁₂ σ).trans (h₂₃ σ)

@[simp, grind =] lemma le_iff {μ₁ μ₂ : LFuzzySubcomplex Δ L} :
    μ₁ ≤ μ₂ ↔ ∀ σ : Δ.faces, μ₁ σ ≤ μ₂ σ := Iff.rfl

end Preorder

section PartialOrder

variable {Δ : PreAbstractSimplicialComplex V} [PartialOrder L]

instance instPartialOrder : PartialOrder (LFuzzySubcomplex Δ L) where
  le_antisymm _ _ h₁₂ h₂₁ := ext fun σ ↦ le_antisymm (h₁₂ σ) (h₂₁ σ)

end PartialOrder

section CompleteLattice

variable {Δ : PreAbstractSimplicialComplex V} [CompleteLattice L]

/-- Pointwise complete lattice structure on `LFuzzySubcomplex Δ L` when `L` is a complete lattice,
witnessing closure of $L$-fuzzy subcomplexes under arbitrary meets and joins. -/
instance instCompleteLattice : CompleteLattice (LFuzzySubcomplex Δ L) where
  sup μ₁ μ₂ := ⟨μ₁.toLFuzzySet ⊔ μ₂.toLFuzzySet,
    fun _ _ h ↦ sup_le_sup (μ₁.antitone_faces h) (μ₂.antitone_faces h)⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ σ := sup_le (h₁ σ) (h₂ σ)
  inf μ₁ μ₂ := ⟨μ₁.toLFuzzySet ⊓ μ₂.toLFuzzySet,
    fun _ _ h ↦ inf_le_inf (μ₁.antitone_faces h) (μ₂.antitone_faces h)⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ σ := le_inf (h₁ σ) (h₂ σ)
  sSup S := ⟨⟨fun σ ↦ sSup ((fun μ : LFuzzySubcomplex Δ L ↦ μ σ) '' S)⟩,
    fun σ₁ _ h ↦ sSup_le fun _ ⟨μ, hμ, hval⟩ ↦
      hval ▸ (μ.antitone_faces h).trans
        (le_sSup (s := (fun ν : LFuzzySubcomplex Δ L ↦ ν σ₁) '' S) ⟨μ, hμ, rfl⟩)⟩
  isLUB_sSup _ := ⟨fun μ hμ _ ↦ le_sSup ⟨μ, hμ, rfl⟩,
    fun _ h σ ↦ sSup_le fun _ ⟨_, hν, hval⟩ ↦ hval ▸ h hν σ⟩
  sInf S := ⟨⟨fun σ ↦ sInf ((fun μ : LFuzzySubcomplex Δ L ↦ μ σ) '' S)⟩,
    fun _ σ₂ h ↦ le_sInf fun _ ⟨μ, hμ, hval⟩ ↦
      hval ▸ (sInf_le (s := (fun ν : LFuzzySubcomplex Δ L ↦ ν σ₂) '' S) ⟨μ, hμ, rfl⟩).trans
        (μ.antitone_faces h)⟩
  isGLB_sInf _ := ⟨fun μ hμ _ ↦ sInf_le ⟨μ, hμ, rfl⟩,
    fun _ h σ ↦ le_sInf fun _ ⟨_, hν, hval⟩ ↦ hval ▸ h hν σ⟩
  top := ⟨⊤, fun _ _ _ ↦ le_rfl⟩
  le_top _ _ := le_top
  bot := ⟨⊥, fun _ _ _ ↦ le_rfl⟩
  bot_le _ _ := bot_le

instance instInhabited : Inhabited (LFuzzySubcomplex Δ L) := ⟨⊥⟩

@[simp, grind =] lemma bot_apply (σ : Δ.faces) : (⊥ : LFuzzySubcomplex Δ L) σ = ⊥ := rfl
@[simp, grind =] lemma top_apply (σ : Δ.faces) : (⊤ : LFuzzySubcomplex Δ L) σ = ⊤ := rfl
@[simp, grind =] lemma sup_apply (μ₁ μ₂ : LFuzzySubcomplex Δ L) (σ : Δ.faces) :
    (μ₁ ⊔ μ₂) σ = μ₁ σ ⊔ μ₂ σ := rfl
@[simp, grind =] lemma inf_apply (μ₁ μ₂ : LFuzzySubcomplex Δ L) (σ : Δ.faces) :
    (μ₁ ⊓ μ₂) σ = μ₁ σ ⊓ μ₂ σ := rfl
@[simp, grind =] lemma sSup_apply (S : Set (LFuzzySubcomplex Δ L)) (σ : Δ.faces) :
    (sSup S) σ = sSup ((fun μ : LFuzzySubcomplex Δ L ↦ μ σ) '' S) := rfl
@[simp, grind =] lemma sInf_apply (S : Set (LFuzzySubcomplex Δ L)) (σ : Δ.faces) :
    (sInf S) σ = sInf ((fun μ : LFuzzySubcomplex Δ L ↦ μ σ) '' S) := rfl
@[grind =] lemma iSup_apply {ι : Sort*} (μ : ι → LFuzzySubcomplex Δ L) (σ : Δ.faces) :
    (⨆ i, μ i) σ = ⨆ i, μ i σ := by rw [iSup, sSup_apply, ← Set.range_comp]; rfl
@[grind =] lemma iInf_apply {ι : Sort*} (μ : ι → LFuzzySubcomplex Δ L) (σ : Δ.faces) :
    (⨅ i, μ i) σ = ⨅ i, μ i σ := by rw [iInf, sInf_apply, ← Set.range_comp]; rfl
@[simp] lemma toLFuzzySet_bot : (⊥ : LFuzzySubcomplex Δ L).toLFuzzySet = ⊥ := rfl
@[simp] lemma toLFuzzySet_top : (⊤ : LFuzzySubcomplex Δ L).toLFuzzySet = ⊤ := rfl
@[simp] lemma toLFuzzySet_sup (μ₁ μ₂ : LFuzzySubcomplex Δ L) :
    (μ₁ ⊔ μ₂).toLFuzzySet = μ₁.toLFuzzySet ⊔ μ₂.toLFuzzySet := rfl
@[simp] lemma toLFuzzySet_inf (μ₁ μ₂ : LFuzzySubcomplex Δ L) :
    (μ₁ ⊓ μ₂).toLFuzzySet = μ₁.toLFuzzySet ⊓ μ₂.toLFuzzySet := rfl
@[simp] lemma toLFuzzySet_iSup {ι : Sort*} (μ : ι → LFuzzySubcomplex Δ L) :
    (⨆ i, μ i).toLFuzzySet = ⨆ i, (μ i).toLFuzzySet := by
  ext σ; rw [iSup_apply, FuzzySet.LFuzzySet.iSup_apply]
@[simp] lemma toLFuzzySet_iInf {ι : Sort*} (μ : ι → LFuzzySubcomplex Δ L) :
    (⨅ i, μ i).toLFuzzySet = ⨅ i, (μ i).toLFuzzySet := by
  ext σ; rw [iInf_apply, FuzzySet.LFuzzySet.iInf_apply]

/-- Vertex-meet upper bound: the membership grade of any simplex `σ : Δ.faces` is bounded above by
the infimum of the membership grades of its singleton vertex faces `{v}`. -/
theorem le_biInf_singleton (μ : LFuzzySubcomplex Δ L) (σ : Δ.faces) :
    μ σ ≤ ⨅ (v : V) (hv : v ∈ (σ : Finset V)),
      μ ⟨{v}, (Δ.isRelLowerSet_faces σ.2).2
        (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)⟩ :=
  le_iInf₂ fun _ hv ↦ μ.antitone_faces (Finset.singleton_subset_iff.mpr hv)

end CompleteLattice

section CompletelyDistribLattice

variable {Δ : PreAbstractSimplicialComplex V} [CompletelyDistribLattice L]

/-- Pointwise completely distributive lattice structure on `LFuzzySubcomplex Δ L`. -/
instance instCompletelyDistribLattice : CompletelyDistribLattice (LFuzzySubcomplex Δ L) :=
  CompletelyDistribLattice.ofMinimalAxioms
    { iInf_iSup_eq := fun _ ↦ by ext σ; simp [iInf_iSup_eq] }

end CompletelyDistribLattice

/-! #### Cut Complexes, Functoriality, Support Complexes, and Restrictions -/

section CutsAndSupport

variable {Δ : PreAbstractSimplicialComplex V}

/-- The weak cut simplicial complex `μ^{\geq ℓ}` of an $L$-fuzzy subcomplex `μ` at threshold
`ℓ : L`, with faces `Subtype.val '' (μ.toLFuzzySet.weakCut ℓ)`. -/
def cutComplex [Preorder L] (μ : LFuzzySubcomplex Δ L) (ℓ : L) :
    PreAbstractSimplicialComplex V where
  faces := Subtype.val '' (μ.toLFuzzySet.weakCut ℓ)
  isRelLowerSet_faces := fun {σ} hσ ↦ by
    obtain ⟨⟨σ, hσΔ⟩, hℓ, rfl⟩ := hσ
    refine ⟨(Δ.isRelLowerSet_faces hσΔ).1, fun τ hτσ hτne ↦ ?_⟩
    have hτΔ : τ ∈ Δ.faces := (Δ.isRelLowerSet_faces hσΔ).2 hτσ hτne
    exact ⟨⟨τ, hτΔ⟩, hℓ.trans (μ.antitone_faces hτσ), rfl⟩

lemma cutComplex_faces [Preorder L] (μ : LFuzzySubcomplex Δ L) (ℓ : L) :
    (μ.cutComplex ℓ).faces = Subtype.val '' (μ.toLFuzzySet.weakCut ℓ) := rfl

@[simp, grind =] lemma mem_cutComplex_faces_iff [Preorder L] {μ : LFuzzySubcomplex Δ L} {ℓ : L}
    {σ : Finset V} : σ ∈ (μ.cutComplex ℓ).faces ↔ ∃ hσ : σ ∈ Δ.faces, ℓ ≤ μ ⟨σ, hσ⟩ :=
  ⟨fun ⟨⟨_, hσ⟩, hℓ, rfl⟩ ↦ ⟨hσ, hℓ⟩, fun ⟨hσ, hℓ⟩ ↦ ⟨⟨σ, hσ⟩, hℓ, rfl⟩⟩

@[grind =] lemma coe_mem_cutComplex_faces_iff [Preorder L] {μ : LFuzzySubcomplex Δ L}
    {ℓ : L} {σ : Δ.faces} : (σ : Finset V) ∈ (μ.cutComplex ℓ).faces ↔ ℓ ≤ μ σ := by simp [σ.2]

/-- Every cut complex `μ.cutComplex ℓ` is a subcomplex of `Δ`. -/
theorem cutComplex_le [Preorder L] (μ : LFuzzySubcomplex Δ L) (ℓ : L) :
    μ.cutComplex ℓ ≤ Δ := by rintro _ ⟨⟨_, hσ⟩, _, rfl⟩; exact hσ

/-- Cut complexes are antitone in the threshold `ℓ : L`. -/
theorem cutComplex_antitone [Preorder L] (μ : LFuzzySubcomplex Δ L) : Antitone μ.cutComplex := by
  rintro ℓ₁ ℓ₂ hℓ _ ⟨⟨σ, hσΔ⟩, hℓ₂, rfl⟩
  exact ⟨⟨σ, hσΔ⟩, hℓ.trans hℓ₂, rfl⟩

/-- At `⊥`, the cut complex `μ.cutComplex ⊥` recovers the entire ambient complex `Δ`. -/
@[simp] theorem cutComplex_bot [Preorder L] [OrderBot L] (μ : LFuzzySubcomplex Δ L) :
    μ.cutComplex ⊥ = Δ := by ext σ; simp

/-- Cuts of an $L$-fuzzy subcomplex send arbitrary joins `sSup S` in `L` to intersections of cut
faces inside `Δ.faces`. -/
theorem faces_cutComplex_sSup [CompleteLattice L] (μ : LFuzzySubcomplex Δ L) (S : Set L) :
    (μ.cutComplex (sSup S)).faces = (⋂ ℓ ∈ S, (μ.cutComplex ℓ).faces) ∩ Δ.faces := by
  ext σ; simp only [mem_cutComplex_faces_iff, sSup_le_iff, Set.mem_inter_iff, Set.mem_iInter]
  exact ⟨fun ⟨hσ, h⟩ ↦ ⟨fun ℓ hℓ ↦ ⟨hσ, h ℓ hℓ⟩, hσ⟩,
    fun ⟨h, hσ⟩ ↦ ⟨hσ, fun ℓ hℓ ↦ (h ℓ hℓ).2⟩⟩

/-- Every weak cut `μ.cutComplex ℓ` of an $L$-fuzzy subcomplex is either empty or a crisp
subcomplex of `Δ`. -/
theorem cutComplex_faces_eq_empty_or_isCrispSubcomplex [Preorder L] (μ : LFuzzySubcomplex Δ L)
    (ℓ : L) : (μ.cutComplex ℓ).faces = ∅ ∨ IsCrispSubcomplex Δ (μ.cutComplex ℓ) :=
  (μ.cutComplex ℓ).faces.eq_empty_or_nonempty.imp id fun hne ↦ ⟨μ.cutComplex_le ℓ, hne⟩

/-- `μ.cutComplex ℓ` is a crisp subcomplex of `Δ` if and only if `∃ σ : Δ.faces, ℓ ≤ μ σ`. -/
theorem isCrispSubcomplex_cutComplex_iff [Preorder L] (μ : LFuzzySubcomplex Δ L) (ℓ : L) :
    IsCrispSubcomplex Δ (μ.cutComplex ℓ) ↔ ∃ σ : Δ.faces, ℓ ≤ μ σ := by
  rw [isCrispSubcomplex_iff, and_iff_right (μ.cutComplex_le ℓ)]
  simp [cutComplex_faces, Set.Nonempty, Subtype.exists]

/-- Geometric lift of a cut complex `μ.cutComplex ℓ` on a geometric simplicial complex `K`. -/
def geometricCutComplex {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Preorder L] (K : Geometry.SimplicialComplex 𝕜 E)
    (μ : LFuzzySubcomplex K.toPreAbstractSimplicialComplex L) (ℓ : L) :
    Geometry.SimplicialComplex 𝕜 E :=
  geometricSubcomplex K (μ.cutComplex ℓ) (μ.cutComplex_le ℓ)

@[simp] theorem geometricCutComplex_faces {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Preorder L] (K : Geometry.SimplicialComplex 𝕜 E)
    (μ : LFuzzySubcomplex K.toPreAbstractSimplicialComplex L) (ℓ : L) :
    (μ.geometricCutComplex K ℓ).faces = (μ.cutComplex ℓ).faces := rfl

/-- The contravariant cut-subcomplex functor `Cut(μ) : Lᵒᵖ ⥤ Set.Iic Δ`, sending each threshold
`ℓ` to `⟨μ.cutComplex ℓ, μ.cutComplex_le ℓ⟩`. -/
def cutComplexFunctor [Preorder L] (μ : LFuzzySubcomplex Δ L) :
    CategoryTheory.Functor Lᵒᵖ (Set.Iic Δ) where
  obj ℓ := ⟨μ.cutComplex (Opposite.unop ℓ), μ.cutComplex_le (Opposite.unop ℓ)⟩
  map f := CategoryTheory.homOfLE (Subtype.mk_le_mk.mpr
    (μ.cutComplex_antitone (CategoryTheory.leOfHom f.unop)))

@[simp, grind =] lemma cutComplexFunctor_obj_coe [Preorder L] (μ : LFuzzySubcomplex Δ L)
    (ℓ : Lᵒᵖ) : ((μ.cutComplexFunctor.obj ℓ : Set.Iic Δ) : PreAbstractSimplicialComplex V) =
      μ.cutComplex (Opposite.unop ℓ) := rfl

/-- Factorization of `cutFunctor μ.toLFuzzySet` through `cutComplexFunctor`. -/
theorem cutComplexFunctor_faces_eq_image_cutFunctor [Preorder L] (μ : LFuzzySubcomplex Δ L)
    (ℓ : Lᵒᵖ) :
    (((μ.cutComplexFunctor.obj ℓ : Set.Iic Δ) : PreAbstractSimplicialComplex V)).faces =
      Subtype.val '' ((cutFunctor μ.toLFuzzySet).obj ℓ) := rfl

/-- The support simplicial complex `μ^*` of an $L$-fuzzy subcomplex `μ`, with faces
`Subtype.val '' fuzzySupport μ.toLFuzzySet`. -/
def supportComplex [Preorder L] [OrderBot L] (μ : LFuzzySubcomplex Δ L) :
    PreAbstractSimplicialComplex V where
  faces := Subtype.val '' fuzzySupport μ.toLFuzzySet
  isRelLowerSet_faces := fun {σ} hσ ↦ by
    obtain ⟨⟨σ, hσΔ⟩, hpos, rfl⟩ := hσ
    rw [mem_fuzzySupport_iff] at hpos
    refine ⟨(Δ.isRelLowerSet_faces hσΔ).1, fun τ hτσ hτne ↦ ?_⟩
    have hτΔ : τ ∈ Δ.faces := (Δ.isRelLowerSet_faces hσΔ).2 hτσ hτne
    exact ⟨⟨τ, hτΔ⟩, mem_fuzzySupport_iff.mpr (hpos.trans_le (μ.antitone_faces hτσ)), rfl⟩

lemma supportComplex_faces [Preorder L] [OrderBot L] (μ : LFuzzySubcomplex Δ L) :
    μ.supportComplex.faces = Subtype.val '' fuzzySupport μ.toLFuzzySet := rfl

@[simp, grind =] lemma mem_supportComplex_faces_iff [Preorder L] [OrderBot L]
    {μ : LFuzzySubcomplex Δ L} {σ : Finset V} :
    σ ∈ μ.supportComplex.faces ↔ ∃ hσ : σ ∈ Δ.faces, ⊥ < μ ⟨σ, hσ⟩ :=
  ⟨fun ⟨⟨_, hσ⟩, hpos, rfl⟩ ↦ ⟨hσ, mem_fuzzySupport_iff.mp hpos⟩,
    fun ⟨hσ, hpos⟩ ↦ ⟨⟨σ, hσ⟩, mem_fuzzySupport_iff.mpr hpos, rfl⟩⟩

@[grind =] lemma coe_mem_supportComplex_faces_iff [Preorder L] [OrderBot L]
    {μ : LFuzzySubcomplex Δ L} {σ : Δ.faces} :
    (σ : Finset V) ∈ μ.supportComplex.faces ↔ ⊥ < μ σ := by simp [σ.2]

/-- The support complex `μ.supportComplex` is always a subcomplex of `Δ`. -/
theorem supportComplex_le [Preorder L] [OrderBot L] (μ : LFuzzySubcomplex Δ L) :
    μ.supportComplex ≤ Δ := by rintro _ ⟨⟨_, hσ⟩, _, rfl⟩; exact hσ

/-- Over a partial order with bottom, `μ.supportComplex` equals the supremum
`⨆ (ℓ : L) (_ : ⊥ < ℓ), μ.cutComplex ℓ` of all strictly positive weak cut complexes. -/
theorem supportComplex_eq_biSup_cutComplex [PartialOrder L] [OrderBot L]
    (μ : LFuzzySubcomplex Δ L) :
    μ.supportComplex = ⨆ (ℓ : L) (_ : ⊥ < ℓ), μ.cutComplex ℓ := by
  apply PreAbstractSimplicialComplex.ext
  rw [faces_iSup]; simp_rw [faces_iSup]
  rw [supportComplex_faces, fuzzySupport_eq_biUnion_weakCut, Set.image_iUnion₂]; rfl

/-- At `⊥ : LFuzzySubcomplex Δ L`, the support complex is `⊥` (its face set is empty). -/
@[simp] theorem supportComplex_bot [CompleteLattice L] :
    (⊥ : LFuzzySubcomplex Δ L).supportComplex = ⊥ := by ext σ; simp

/-- Repaired support subcomplex dichotomy: `μ.supportComplex` either has empty face set or is a
crisp subcomplex of `Δ`. -/
theorem supportComplex_faces_eq_empty_or_isCrispSubcomplex [Preorder L] [OrderBot L]
    (μ : LFuzzySubcomplex Δ L) :
    μ.supportComplex.faces = ∅ ∨ IsCrispSubcomplex Δ μ.supportComplex :=
  μ.supportComplex.faces.eq_empty_or_nonempty.imp id fun hne ↦ ⟨μ.supportComplex_le, hne⟩

/-- `μ.supportComplex` is a crisp subcomplex of `Δ` if and only if `∃ σ : Δ.faces, ⊥ < μ σ`. -/
theorem isCrispSubcomplex_supportComplex_iff_exists_bot_lt [Preorder L] [OrderBot L]
    (μ : LFuzzySubcomplex Δ L) :
    IsCrispSubcomplex Δ μ.supportComplex ↔ ∃ σ : Δ.faces, ⊥ < μ σ := by
  rw [isCrispSubcomplex_iff, and_iff_right μ.supportComplex_le]
  simp [supportComplex_faces, Set.Nonempty, Subtype.exists]

/-- Sharp repaired support subcomplex theorem: over a complete lattice `L`, `μ.supportComplex` is a
crisp subcomplex of `Δ` if and only if `μ ≠ ⊥`. -/
theorem isCrispSubcomplex_supportComplex_iff_ne_bot [CompleteLattice L]
    (μ : LFuzzySubcomplex Δ L) : IsCrispSubcomplex Δ μ.supportComplex ↔ μ ≠ ⊥ := by
  rw [isCrispSubcomplex_supportComplex_iff_exists_bot_lt]
  refine ⟨fun ⟨σ, hpos⟩ hbot ↦ lt_irrefl ⊥ (hbot ▸ hpos), fun hne ↦ ?_⟩
  by_contra hno
  refine hne (ext fun σ ↦ ?_)
  by_contra hσ; exact hno ⟨σ, bot_lt_iff_ne_bot.mpr hσ⟩

/-- Restriction `μ|_{Δ'}` of `μ : LFuzzySubcomplex Δ L` along an inclusion `h : Δ' ≤ Δ`. -/
def restrict {Δ' : PreAbstractSimplicialComplex V} [Preorder L] (h : Δ' ≤ Δ)
    (μ : LFuzzySubcomplex Δ L) : LFuzzySubcomplex Δ' L where
  toLFuzzySet := ⟨fun σ ↦ μ ⟨σ.1, h σ.2⟩⟩
  antitone_faces := fun _ _ hsub ↦ μ.antitone_faces hsub

@[simp, grind =] lemma restrict_apply {Δ' : PreAbstractSimplicialComplex V} [Preorder L]
    (h : Δ' ≤ Δ) (μ : LFuzzySubcomplex Δ L) (σ : Δ'.faces) :
    μ.restrict h σ = μ ⟨σ.1, h σ.2⟩ := rfl

@[simp] lemma restrict_rfl [Preorder L] (μ : LFuzzySubcomplex Δ L) :
    μ.restrict (le_refl Δ) = μ := rfl

lemma restrict_trans {Δ₁ Δ₂ : PreAbstractSimplicialComplex V} [Preorder L]
    (h₁₂ : Δ₁ ≤ Δ₂) (h₂₃ : Δ₂ ≤ Δ) (μ : LFuzzySubcomplex Δ L) :
    (μ.restrict h₂₃).restrict h₁₂ = μ.restrict (h₁₂.trans h₂₃) := rfl

/-- Canonical restriction `μ|_{μ^*}` of `μ` to its support complex `μ.supportComplex`. -/
def restrictToSupport [Preorder L] [OrderBot L] (μ : LFuzzySubcomplex Δ L) :
    LFuzzySubcomplex μ.supportComplex L := μ.restrict μ.supportComplex_le

@[simp, grind =] lemma restrictToSupport_apply [Preorder L] [OrderBot L] (μ : LFuzzySubcomplex Δ L)
    (σ : μ.supportComplex.faces) :
    μ.restrictToSupport σ = μ ⟨σ.1, μ.supportComplex_le σ.2⟩ := rfl

/-- Every face of `μ.supportComplex` has strictly positive grade in `μ.restrictToSupport`. -/
theorem bot_lt_restrictToSupport [Preorder L] [OrderBot L] (μ : LFuzzySubcomplex Δ L)
    (σ : μ.supportComplex.faces) : ⊥ < μ.restrictToSupport σ :=
  (mem_supportComplex_faces_iff.mp σ.2).2

/-- `μ.restrictToSupport` always has full support equal to `μ.supportComplex`. -/
@[simp] theorem supportComplex_restrictToSupport [Preorder L] [OrderBot L]
    (μ : LFuzzySubcomplex Δ L) : μ.restrictToSupport.supportComplex = μ.supportComplex :=
  le_antisymm μ.restrictToSupport.supportComplex_le fun σ hσ ↦
    mem_supportComplex_faces_iff.mpr ⟨hσ, μ.bot_lt_restrictToSupport ⟨σ, hσ⟩⟩

end CutsAndSupport

end LFuzzySubcomplex

/-! #### Chromatic $L$-Fuzzy Subcomplexes and Planar Geometric Counterexample -/

/-- The chromatic `FreeDistribLattice C`-fuzzy subcomplex induced on `Δ` by a vertex-coloring map
`f : V → C`, sending each simplex `σ` to `⨅ v ∈ (σ : Finset V), FreeDistribLattice.gen (f v)`. -/
def chromaticSubcomplex (Δ : PreAbstractSimplicialComplex V) (f : V → C) :
    LFuzzySubcomplex Δ (FreeDistribLattice C) where
  toLFuzzySet := ⟨fun σ ↦ ⨅ v ∈ (σ : Finset V), FreeDistribLattice.gen (f v)⟩
  antitone_faces := fun _ _ hsub ↦ biInf_mono hsub

lemma chromaticSubcomplex_def (Δ : PreAbstractSimplicialComplex V) (f : V → C) :
    chromaticSubcomplex Δ f =
      ⟨⟨fun σ ↦ ⨅ v ∈ (σ : Finset V), FreeDistribLattice.gen (f v)⟩,
        fun _ _ hsub ↦ biInf_mono hsub⟩ := rfl

@[simp, grind =] lemma chromaticSubcomplex_apply (Δ : PreAbstractSimplicialComplex V) (f : V → C)
    (σ : Δ.faces) :
    chromaticSubcomplex Δ f σ = ⨅ v ∈ (σ : Finset V), FreeDistribLattice.gen (f v) := rfl

/-- On singleton vertex faces `{v}`, `chromaticSubcomplex Δ f` evaluates to
`FreeDistribLattice.gen (f v)`. -/
theorem chromaticSubcomplex_singleton (Δ : PreAbstractSimplicialComplex V) (f : V → C)
    {v : V} (hv : ({v} : Finset V) ∈ Δ.faces) :
    chromaticSubcomplex Δ f ⟨{v}, hv⟩ = FreeDistribLattice.gen (f v) := by simp

/-- Over decidable colors `C`, `chromaticSubcomplex Δ f σ` coincides with the formal meet
`FreeDistribLattice.formalMeet ((σ : Finset V).image f)`. -/
theorem chromaticSubcomplex_eq_formalMeet_image [DecidableEq C]
    (Δ : PreAbstractSimplicialComplex V) (f : V → C) (σ : Δ.faces) :
    chromaticSubcomplex Δ f σ = FreeDistribLattice.formalMeet ((σ : Finset V).image f) := by
  rw [chromaticSubcomplex_apply, FreeDistribLattice.formalMeet_eq_biInf_gen]
  refine le_antisymm
    (le_iInf₂ fun c hc ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc; exact iInf₂_le v hv)
    (le_iInf₂ fun v hv ↦ iInf₂_le (f v) (Finset.mem_image_of_mem f hv))

/-- Every simplex of `Δ` has strictly positive membership grade in `chromaticSubcomplex Δ f`. -/
theorem bot_lt_chromaticSubcomplex (Δ : PreAbstractSimplicialComplex V) (f : V → C)
    (σ : Δ.faces) : ⊥ < chromaticSubcomplex Δ f σ := by
  classical
  rw [chromaticSubcomplex_eq_formalMeet_image, bot_lt_iff_ne_bot]
  intro hbot
  have hmem : OrderDual.toDual ((σ : Finset V).image f) ∈
      FreeDistribLattice.formalMeet ((σ : Finset V).image f) :=
    FreeDistribLattice.mem_formalMeet_iff.mpr Finset.Subset.rfl
  rw [hbot] at hmem; exact FreeDistribLattice.notMem_bot _ hmem

/-- Every chromatic $L$-fuzzy subcomplex has full support `Δ`. -/
@[simp] theorem supportComplex_chromaticSubcomplex (Δ : PreAbstractSimplicialComplex V)
    (f : V → C) : (chromaticSubcomplex Δ f).supportComplex = Δ :=
  le_antisymm (LFuzzySubcomplex.supportComplex_le _) fun σ hσ ↦
    LFuzzySubcomplex.mem_supportComplex_faces_iff.mpr
      ⟨hσ, bot_lt_chromaticSubcomplex Δ f ⟨σ, hσ⟩⟩

/-- At any color generator `FreeDistribLattice.gen c`, the cut complex of `chromaticSubcomplex Δ f`
consists precisely of the monochromatic faces of color `c`. -/
theorem mem_cutComplex_chromaticSubcomplex_gen_iff (Δ : PreAbstractSimplicialComplex V)
    (f : V → C) (c : C) (σ : Finset V) :
    σ ∈ ((chromaticSubcomplex Δ f).cutComplex (FreeDistribLattice.gen c)).faces ↔
      σ ∈ Δ.faces ∧ ∀ v ∈ σ, f v = c := by
  simp only [LFuzzySubcomplex.mem_cutComplex_faces_iff, chromaticSubcomplex_apply, le_iInf_iff,
    FreeDistribLattice.gen_le_gen_iff, eq_comm]
  exact ⟨fun ⟨hσ, h⟩ ↦ ⟨hσ, h⟩, fun ⟨hσ, h⟩ ↦ ⟨hσ, h⟩⟩

private lemma zero_ne_single_fin2 :
    (0 : EuclideanSpace ℝ (Fin 2)) ≠ EuclideanSpace.single 0 1 := by
  intro h; have hn := congrArg norm h; simp at hn

/-- The 1-simplex `{0, e₁}` in `EuclideanSpace ℝ (Fin 2)` constructed without decidable equality. -/
noncomputable def planarEdgeFinset : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.cons 0 {EuclideanSpace.single 0 1} (by simp [zero_ne_single_fin2])

/-- Concrete finite 1-dimensional geometric simplicial complex in `EuclideanSpace ℝ (Fin 2)`
consisting of the two vertices `0`, `EuclideanSpace.single 0 1` and the connecting edge
`planarEdgeFinset`. -/
noncomputable def planarEdgeComplex : EuclideanSimplicialComplex 2 where
  faces := {{0}, {EuclideanSpace.single 0 1}, planarEdgeFinset}
  isRelLowerSet_faces := by
    rintro s (rfl | rfl | rfl)
    · refine ⟨Finset.singleton_nonempty _, fun t hts ht ↦ ?_⟩
      rw [(Finset.subset_singleton_iff.mp hts).resolve_left ht.ne_empty]; exact Or.inl rfl
    · refine ⟨Finset.singleton_nonempty _, fun t hts ht ↦ ?_⟩
      rw [(Finset.subset_singleton_iff.mp hts).resolve_left ht.ne_empty]
      exact Or.inr (Or.inl rfl)
    · classical
      refine ⟨⟨0, by simp [planarEdgeFinset]⟩, fun t hts ht ↦ ?_⟩
      by_cases h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ t <;>
        by_cases h1 : EuclideanSpace.single 0 1 ∈ t
      · right; right; refine Finset.Subset.antisymm hts fun x hx ↦ ?_
        rcases Finset.mem_cons.mp hx with rfl | hx'
        · exact h0
        · exact Finset.mem_singleton.mp hx' ▸ h1
      · left; refine Finset.Subset.antisymm (fun x hx ↦ ?_) (Finset.singleton_subset_iff.mpr h0)
        rcases Finset.mem_cons.mp (hts hx) with rfl | hx'
        · exact Finset.mem_singleton_self 0
        · exact (h1 (Finset.mem_singleton.mp hx' ▸ hx)).elim
      · right; left
        refine Finset.Subset.antisymm (fun x hx ↦ ?_) (Finset.singleton_subset_iff.mpr h1)
        rcases Finset.mem_cons.mp (hts hx) with rfl | hx'
        · exact (h0 hx).elim
        · exact hx'
      · obtain ⟨x, hx⟩ := ht
        rcases Finset.mem_cons.mp (hts hx) with rfl | hx'
        · exact (h0 hx).elim
        · exact (h1 (Finset.mem_singleton.mp hx' ▸ hx)).elim
  indep := by
    rintro s (rfl | rfl | rfl)
    · exact affineIndependent_of_subsingleton ℝ _
    · exact affineIndependent_of_subsingleton ℝ _
    · by_contra hnot
      obtain ⟨w, hsum_vec, hsum_wt, x, hx, hwx⟩ :=
        exists_nontrivial_relation_sum_zero_of_not_affine_ind hnot
      rw [planarEdgeFinset, Finset.sum_cons, Finset.sum_singleton] at hsum_vec hsum_wt
      rw [smul_zero, zero_add, smul_eq_zero] at hsum_vec
      have hw₁ : w (EuclideanSpace.single 0 1) = 0 :=
        hsum_vec.resolve_right zero_ne_single_fin2.symm
      have hw₀ : w 0 = 0 := by rw [hw₁, add_zero] at hsum_wt; exact hsum_wt
      rcases Finset.mem_cons.mp hx with rfl | hx'
      · exact hwx hw₀
      · exact hwx (Finset.mem_singleton.mp hx' ▸ hw₁)
  inter_subset_convexHull := by
    intro s t hs ht
    let E := EuclideanSpace ℝ (Fin 2)
    have hsub_left : ∀ {u v : Finset E}, u ⊆ v →
        convexHull ℝ (u : Set E) ∩ convexHull ℝ (v : Set E) ⊆
          convexHull ℝ ((u : Set E) ∩ (v : Set E)) :=
      fun hst ↦ by
        rw [Set.inter_eq_self_of_subset_left (Finset.coe_subset.mpr hst)]
        exact Set.inter_subset_left
    have hsub_right : ∀ {u v : Finset E}, v ⊆ u →
        convexHull ℝ (u : Set E) ∩ convexHull ℝ (v : Set E) ⊆
          convexHull ℝ ((u : Set E) ∩ (v : Set E)) :=
      fun hts ↦ by
        rw [Set.inter_eq_self_of_subset_right (Finset.coe_subset.mpr hts)]
        exact Set.inter_subset_right
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
    · exact hsub_left Finset.Subset.rfl
    · rintro x ⟨hx₀, hx₁⟩
      simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hx₀ hx₁
      exact (zero_ne_single_fin2 (hx₀.symm.trans hx₁)).elim
    · exact hsub_left (by simp [planarEdgeFinset])
    · rintro x ⟨hx₁, hx₀⟩
      simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hx₀ hx₁
      exact (zero_ne_single_fin2 (hx₀.symm.trans hx₁)).elim
    · exact hsub_left Finset.Subset.rfl
    · exact hsub_left (by simp [planarEdgeFinset])
    · exact hsub_right (by simp [planarEdgeFinset])
    · exact hsub_right (by simp [planarEdgeFinset])
    · exact hsub_left Finset.Subset.rfl

/-- `planarEdgeComplex` has finitely many faces. -/
theorem planarEdgeComplex_faces_finite : planarEdgeComplex.faces.Finite :=
  ((Set.finite_singleton _).insert _).insert _

instance instFinitePlanarEdgeComplexFaces : Finite planarEdgeComplex.faces :=
  planarEdgeComplex_faces_finite.to_subtype

/-- `planarEdgeComplex` is non-empty. -/
theorem planarEdgeComplex_faces_nonempty : planarEdgeComplex.faces.Nonempty := ⟨{0}, Or.inl rfl⟩

/-- `planarEdgeComplex` has dimension `1`. -/
theorem complexDim_planarEdgeComplex :
    complexDim planarEdgeComplex.toPreAbstractSimplicialComplex planarEdgeComplex_faces_nonempty =
      1 := by
  refine le_antisymm ?_
    (le_complexDim_of_simplicesOfDim_nonempty planarEdgeComplex_faces_nonempty
      ⟨planarEdgeFinset, Or.inr (Or.inr rfl), rfl⟩)
  obtain ⟨σ, hσ, hcard⟩ := (isGreatest_complexDim
    planarEdgeComplex.toPreAbstractSimplicialComplex planarEdgeComplex_faces_nonempty).1
  change σ ∈ ({{0}, {EuclideanSpace.single 0 1}, planarEdgeFinset} : Set _) at hσ
  rcases hσ with rfl | rfl | rfl
  · simp at hcard; omega
  · simp at hcard; omega
  · have hc : planarEdgeFinset.card = 2 := rfl
    omega

/-- Counterexample on the non-empty finite geometric 1-complex `planarEdgeComplex` in $\mathbb{R}^2$
valued in `FreeDistribLattice (Fin 2)`: the bottom $L$-fuzzy subcomplex `⊥` has empty support face
set and hence is not a crisp subcomplex. -/
theorem bot_lfuzzySubcomplex_not_isCrispSubcomplex :
    let Δ := planarEdgeComplex.toPreAbstractSimplicialComplex
    let μ : LFuzzySubcomplex Δ (FreeDistribLattice (Fin 2)) := ⊥
    Δ.faces.Finite ∧ Δ.faces.Nonempty ∧ μ.supportComplex.faces = ∅ ∧
      ¬ IsCrispSubcomplex Δ μ.supportComplex :=
  ⟨planarEdgeComplex_faces_finite, planarEdgeComplex_faces_nonempty,
    by rw [LFuzzySubcomplex.supportComplex_bot]; rfl,
    by rw [LFuzzySubcomplex.supportComplex_bot]; exact not_isCrispSubcomplex_bot _⟩

end LFuzzySubcomplexes

/-! ### Simplicial Filtrations, Up-Set Lattices, and Fuzzy Characterizations -/

section FiltrationsAndUpSets

variable {P V L : Type*}

/-- A (covariant) filtration of simplicial complexes indexed by a poset `P`, realized as an
order-preserving map `P →o PreAbstractSimplicialComplex V`. -/
abbrev SimplicialFiltration (P V : Type*) [Preorder P] : Type _ :=
  P →o PreAbstractSimplicialComplex V

/-- Equivalence between `SimplicialFiltration P V` and covariant functors
`P ⥤ PreAbstractSimplicialComplex V`. -/
def simplicialFiltrationFunctorEquiv [Preorder P] :
    SimplicialFiltration P V ≃ CategoryTheory.Functor P (PreAbstractSimplicialComplex V) where
  toFun F := F.monotone.functor
  invFun G :=
    { toFun := G.obj
      monotone' := fun _ _ h ↦ CategoryTheory.leOfHom (G.map (CategoryTheory.homOfLE h)) }
  left_inv _ := rfl
  right_inv _ := CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- The ambient total simplicial complex `Σ_F = ⨆ p : P, F p` of a filtration `F`. -/
def SimplicialFiltration.totalComplex [Preorder P] (F : SimplicialFiltration P V) :
    PreAbstractSimplicialComplex V := ⨆ p : P, F p

lemma SimplicialFiltration.totalComplex_def [Preorder P] (F : SimplicialFiltration P V) :
    SimplicialFiltration.totalComplex F = ⨆ p : P, F p := rfl

@[simp] theorem SimplicialFiltration.faces_totalComplex [Preorder P]
    (F : SimplicialFiltration P V) :
    (SimplicialFiltration.totalComplex F).faces = ⋃ p : P, (F p).faces := faces_iSup F

theorem SimplicialFiltration.le_totalComplex [Preorder P] (F : SimplicialFiltration P V) (p : P) :
    F p ≤ SimplicialFiltration.totalComplex F := le_iSup F p

/-- A decreasing (contravariant) filtration of simplicial complexes indexed by a poset `P`,
realized as an order-preserving map `Pᵒᵈ →o PreAbstractSimplicialComplex V`. -/
abbrev DecreasingSimplicialFiltration (P V : Type*) [Preorder P] : Type _ :=
  Pᵒᵈ →o PreAbstractSimplicialComplex V

/-- Equivalence between `DecreasingSimplicialFiltration P V` and contravariant functors
`Pᵒᵖ ⥤ PreAbstractSimplicialComplex V`. -/
def decreasingSimplicialFiltrationFunctorEquiv [Preorder P] :
    DecreasingSimplicialFiltration P V ≃
      CategoryTheory.Functor Pᵒᵖ (PreAbstractSimplicialComplex V) where
  toFun M :=
    { obj := fun p ↦ M (OrderDual.toDual (Opposite.unop p))
      map := fun f ↦ CategoryTheory.homOfLE
        (M.monotone (CategoryTheory.leOfHom f.unop : Opposite.unop _ ≤ Opposite.unop _)) }
  invFun G :=
    { toFun := fun p ↦ G.obj (Opposite.op (OrderDual.ofDual p))
      monotone' := fun p₁ p₂ h ↦ CategoryTheory.leOfHom
        (G.map (CategoryTheory.homOfLE (h : OrderDual.ofDual p₂ ≤ OrderDual.ofDual p₁)).op) }
  left_inv _ := rfl
  right_inv _ := CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Antitonicity of a decreasing filtration `M`: `p₁ ≤ p₂ → M (toDual p₂) ≤ M (toDual p₁)`. -/
theorem DecreasingSimplicialFiltration.antitone [Preorder P]
    (M : DecreasingSimplicialFiltration P V) ⦃p₁ p₂ : P⦄ (h : p₁ ≤ p₂) :
    M (OrderDual.toDual p₂) ≤ M (OrderDual.toDual p₁) := M.monotone h

/-- The ambient total simplicial complex `Σ_M = ⨆ p : P, M (OrderDual.toDual p)`. -/
def DecreasingSimplicialFiltration.totalComplex [Preorder P]
    (M : DecreasingSimplicialFiltration P V) : PreAbstractSimplicialComplex V :=
  ⨆ p : P, M (OrderDual.toDual p)

lemma DecreasingSimplicialFiltration.totalComplex_def [Preorder P]
    (M : DecreasingSimplicialFiltration P V) :
    DecreasingSimplicialFiltration.totalComplex M = ⨆ p : P, M (OrderDual.toDual p) := rfl

@[simp] theorem DecreasingSimplicialFiltration.faces_totalComplex [Preorder P]
    (M : DecreasingSimplicialFiltration P V) :
    (DecreasingSimplicialFiltration.totalComplex M).faces =
      ⋃ p : P, (M (OrderDual.toDual p)).faces := faces_iSup _

theorem DecreasingSimplicialFiltration.le_totalComplex [Preorder P]
    (M : DecreasingSimplicialFiltration P V) (p : P) :
    M (OrderDual.toDual p) ≤ DecreasingSimplicialFiltration.totalComplex M :=
  le_iSup (fun q : P ↦ M (OrderDual.toDual q)) p

/-- Over a poset with least element `⊥`, `M.totalComplex` agrees with `M (OrderDual.toDual ⊥)`. -/
theorem DecreasingSimplicialFiltration.totalComplex_eq_apply_bot [Preorder P] [OrderBot P]
    (M : DecreasingSimplicialFiltration P V) :
    DecreasingSimplicialFiltration.totalComplex M = M (OrderDual.toDual ⊥) :=
  le_antisymm (iSup_le fun _ ↦ DecreasingSimplicialFiltration.antitone M bot_le)
    (DecreasingSimplicialFiltration.le_totalComplex M ⊥)

/-! #### The Completely Distributive Lattice `UpSetPoset P` of Up-Sets -/

/-- The poset `(P_↑, ⊆)` of up-sets (upper sets) of a preorder `P` ordered by forward subset
inclusion `⊆`, realized as `(UpperSet P)ᵒᵈ`. -/
def UpSetPoset (P : Type*) [Preorder P] : Type _ := (UpperSet P)ᵒᵈ

namespace UpSetPoset

variable [Preorder P]

/-- Set-like membership of elements of `P` in an up-set `A : UpSetPoset P`. -/
instance instSetLike : SetLike (UpSetPoset P) P where
  coe A := ((OrderDual.ofDual A : UpperSet P) : Set P)
  coe_injective _ _ h := OrderDual.ofDual.injective (SetLike.coe_injective h)

/-- Complete lattice structure on `UpSetPoset P` ordered by forward inclusion `⊆`. -/
instance instCompleteLattice : CompleteLattice (UpSetPoset P) :=
  inferInstanceAs (CompleteLattice (UpperSet P)ᵒᵈ)

/-- Completely distributive lattice structure on `UpSetPoset P`. -/
instance instCompletelyDistribLattice : CompletelyDistribLattice (UpSetPoset P) :=
  inferInstanceAs (CompletelyDistribLattice (UpperSet P)ᵒᵈ)

instance instInhabited : Inhabited (UpSetPoset P) := ⟨⊥⟩

/-- Extensionality for `UpSetPoset P` via underlying set membership. -/
@[ext] theorem ext {A B : UpSetPoset P} (h : ∀ p : P, p ∈ A ↔ p ∈ B) : A = B := SetLike.ext h

/-- Every `A : UpSetPoset P` is an upper set in `P`: `p ∈ A → p ≤ q → q ∈ A`. -/
theorem isUpperSet (A : UpSetPoset P) : IsUpperSet (A : Set P) := (OrderDual.ofDual A).upper

/-- Construct an element of `UpSetPoset P` from `s : Set P` and `IsUpperSet s`. -/
def ofUpperSet (s : Set P) (hs : IsUpperSet s) : UpSetPoset P := OrderDual.toDual ⟨s, hs⟩

@[simp] theorem coe_ofUpperSet (s : Set P) (hs : IsUpperSet s) :
    ((ofUpperSet s hs : UpSetPoset P) : Set P) = s := rfl

@[simp, grind =] theorem mem_ofUpperSet_iff {s : Set P} {hs : IsUpperSet s} {p : P} :
    p ∈ ofUpperSet s hs ↔ p ∈ s := Iff.rfl

/-- Order characterization on `UpSetPoset P`: `A ≤ B ↔ (A : Set P) ⊆ (B : Set P)`. -/
@[simp] theorem le_iff_subset {A B : UpSetPoset P} : A ≤ B ↔ (A : Set P) ⊆ (B : Set P) := Iff.rfl

/-- The least element `⊥` of `UpSetPoset P` has empty underlying set `∅`. -/
@[simp] theorem coe_bot : ((⊥ : UpSetPoset P) : Set P) = ∅ := rfl
@[simp] theorem notMem_bot (p : P) : p ∉ (⊥ : UpSetPoset P) := id

/-- The greatest element `⊤` of `UpSetPoset P` has full underlying set `Set.univ`. -/
@[simp] theorem coe_top : ((⊤ : UpSetPoset P) : Set P) = Set.univ := rfl
@[simp] theorem mem_top (p : P) : p ∈ (⊤ : UpSetPoset P) := trivial

/-- Binary joins in `UpSetPoset P` correspond to set unions. -/
@[simp] theorem coe_sup (A B : UpSetPoset P) :
    ((A ⊔ B : UpSetPoset P) : Set P) = (A : Set P) ∪ (B : Set P) := rfl

@[simp, grind =] theorem mem_sup_iff {A B : UpSetPoset P} {p : P} :
    p ∈ A ⊔ B ↔ p ∈ A ∨ p ∈ B := Iff.rfl

/-- Binary meets in `UpSetPoset P` correspond to set intersections. -/
@[simp] theorem coe_inf (A B : UpSetPoset P) :
    ((A ⊓ B : UpSetPoset P) : Set P) = (A : Set P) ∩ (B : Set P) := rfl

@[simp, grind =] theorem mem_inf_iff {A B : UpSetPoset P} {p : P} :
    p ∈ A ⊓ B ↔ p ∈ A ∧ p ∈ B := Iff.rfl

/-- Arbitrary joins `sSup S` in `UpSetPoset P` correspond to set unions `⋃ A ∈ S, (A : Set P)`. -/
@[simp] theorem coe_sSup (S : Set (UpSetPoset P)) :
    ((sSup S : UpSetPoset P) : Set P) = ⋃ A ∈ S, (A : Set P) := by
  change ((sInf (OrderDual.ofDual ⁻¹' S) : UpperSet P) : Set P) = _
  rw [UpperSet.coe_sInf]; ext p; simp only [Set.mem_iUnion, SetLike.mem_coe]
  exact ⟨fun ⟨i, hi, hp⟩ ↦ ⟨OrderDual.toDual i, hi, hp⟩,
    fun ⟨A, hA, hp⟩ ↦ ⟨OrderDual.ofDual A, hA, hp⟩⟩

@[simp, grind =] theorem mem_sSup_iff {S : Set (UpSetPoset P)} {p : P} :
    p ∈ sSup S ↔ ∃ A ∈ S, p ∈ A := by
  rw [← SetLike.mem_coe, coe_sSup, Set.mem_iUnion₂]; simp only [SetLike.mem_coe, exists_prop]

/-- Arbitrary meets `sInf S` in `UpSetPoset P` correspond to set intersections
`⋂ A ∈ S, (A : Set P)`. -/
@[simp] theorem coe_sInf (S : Set (UpSetPoset P)) :
    ((sInf S : UpSetPoset P) : Set P) = ⋂ A ∈ S, (A : Set P) := by
  change ((sSup (OrderDual.ofDual ⁻¹' S) : UpperSet P) : Set P) = _
  rw [UpperSet.coe_sSup]; ext p; simp only [Set.mem_iInter, SetLike.mem_coe]
  exact ⟨fun h A hA ↦ h (OrderDual.ofDual A) hA, fun h i hi ↦ h (OrderDual.toDual i) hi⟩

@[simp, grind =] theorem mem_sInf_iff {S : Set (UpSetPoset P)} {p : P} :
    p ∈ sInf S ↔ ∀ A ∈ S, p ∈ A := by rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]; rfl

end UpSetPoset

/-- The principal up-set `P^{\geq p} ∈ UpSetPoset P` generated by `p : P`, with carrier
`posetGe p = {q : P | p ≤ q}`. -/
def principalUpSet [Preorder P] (p : P) : UpSetPoset P := OrderDual.toDual (UpperSet.Ici p)

lemma principalUpSet_def [Preorder P] (p : P) :
    principalUpSet p = OrderDual.toDual (UpperSet.Ici p) := rfl

@[simp] theorem coe_principalUpSet [Preorder P] (p : P) :
    ((principalUpSet p : UpSetPoset P) : Set P) = posetGe p := rfl

@[simp, grind =] theorem mem_principalUpSet_iff [Preorder P] {p q : P} :
    q ∈ principalUpSet p ↔ p ≤ q := Iff.rfl

/-- Principal up-sets reverse order: `p₁ ≤ p₂ → principalUpSet p₂ ≤ principalUpSet p₁`. -/
theorem principalUpSet_antitone [Preorder P] : Antitone (principalUpSet (P := P)) :=
  fun _ _ h _ hq ↦ h.trans hq

/-- Yoneda property for principal up-sets: `principalUpSet p ≤ A ↔ p ∈ A`. -/
theorem principalUpSet_le_iff [Preorder P] {p : P} {A : UpSetPoset P} :
    principalUpSet p ≤ A ↔ p ∈ A := by
  rw [UpSetPoset.le_iff_subset, coe_principalUpSet]
  exact ⟨fun h ↦ h (mem_posetGe_iff.mpr le_rfl),
    fun hp _ hq ↦ A.isUpperSet (mem_posetGe_iff.mp hq) hp⟩

/-- Every principal up-set is non-empty and hence distinct from `⊥ : UpSetPoset P`. -/
theorem principalUpSet_ne_bot [Preorder P] (p : P) : principalUpSet p ≠ ⊥ := fun h ↦
  UpSetPoset.notMem_bot p (h ▸ mem_principalUpSet_iff.mpr le_rfl)

/-- The contravariant principal up-set functor `ι : Pᵒᵖ ⥤ UpSetPoset P`. -/
def principalUpSetFunctor (P : Type*) [Preorder P] :
    CategoryTheory.Functor Pᵒᵖ (UpSetPoset P) where
  obj p := principalUpSet (Opposite.unop p)
  map f := CategoryTheory.homOfLE (principalUpSet_antitone (CategoryTheory.leOfHom f.unop))

@[simp, grind =] lemma principalUpSetFunctor_obj [Preorder P] (p : Pᵒᵖ) :
    (principalUpSetFunctor P).obj p = principalUpSet (Opposite.unop p) := rfl

/-! #### Fuzzy Characterization of Decreasing Filtrations over a CDL -/

/-- Canonical $L$-fuzzy subcomplex `μ_M` on `DecreasingSimplicialFiltration.totalComplex M`
sending each simplex `σ` to `sSup {c : L | (σ : Finset V) ∈ (M (toDual c)).faces}`. -/
def filtrationSubcomplex [CompleteLattice L] (M : DecreasingSimplicialFiltration L V) :
    LFuzzySubcomplex (DecreasingSimplicialFiltration.totalComplex M) L where
  toLFuzzySet := ⟨fun σ ↦ sSup {c : L | (σ : Finset V) ∈ (M (OrderDual.toDual c)).faces}⟩
  antitone_faces := fun σ₁ _ hsub ↦ sSup_le_sSup fun c hc ↦
    ((M (OrderDual.toDual c)).isRelLowerSet_faces hc).2 hsub
      (((DecreasingSimplicialFiltration.totalComplex M).isRelLowerSet_faces σ₁.2).1)

@[simp, grind =] lemma filtrationSubcomplex_apply [CompleteLattice L]
    (M : DecreasingSimplicialFiltration L V)
    (σ : (DecreasingSimplicialFiltration.totalComplex M).faces) :
    filtrationSubcomplex M σ =
      sSup {c : L | (σ : Finset V) ∈ (M (OrderDual.toDual c)).faces} := rfl

/-- Characterization of decreasing filtrations over a completely distributive lattice `L` arising
as weak cut complexes of an $L$-fuzzy subcomplex on `M.totalComplex`. -/
theorem exists_lfuzzySubcomplex_cutComplex_eq_iff [CompletelyDistribLattice L]
    (M : DecreasingSimplicialFiltration L V) :
    (∃ μ : LFuzzySubcomplex (DecreasingSimplicialFiltration.totalComplex M) L,
      ∀ ℓ : L, μ.cutComplex ℓ = M (OrderDual.toDual ℓ)) ↔
      ∀ S : Set L, (M (OrderDual.toDual (sSup S))).faces =
        (⋂ ℓ ∈ S, (M (OrderDual.toDual ℓ)).faces) ∩
          (DecreasingSimplicialFiltration.totalComplex M).faces := by
  constructor
  · rintro ⟨μ, hμ⟩ S; rw [← hμ (sSup S), μ.faces_cutComplex_sSup S]; simp_rw [hμ]
  · intro hM; refine ⟨filtrationSubcomplex M, fun ℓ ↦ ?_⟩; ext σ
    rw [LFuzzySubcomplex.mem_cutComplex_faces_iff]
    refine ⟨fun ⟨hσ, hℓ⟩ ↦ ?_,
      fun hσℓ ↦ ⟨DecreasingSimplicialFiltration.le_totalComplex M ℓ hσℓ, le_sSup hσℓ⟩⟩
    let Lσ : Set L := {c : L | σ ∈ (M (OrderDual.toDual c)).faces}
    have hmem_inter : σ ∈ (⋂ c ∈ Lσ, (M (OrderDual.toDual c)).faces) ∩
        (DecreasingSimplicialFiltration.totalComplex M).faces :=
      ⟨Set.mem_iInter₂.mpr fun _ hc ↦ hc, hσ⟩
    rw [← hM Lσ] at hmem_inter
    exact DecreasingSimplicialFiltration.antitone M hℓ hmem_inter

/-- Equivalent formulation of the decreasing-filtration fuzzy characterization via infima in the
subcomplex lattice `Set.Iic M.totalComplex`. -/
theorem exists_lfuzzySubcomplex_cutComplex_eq_iff_iInf_Iic [CompletelyDistribLattice L]
    (M : DecreasingSimplicialFiltration L V) :
    (∃ μ : LFuzzySubcomplex (DecreasingSimplicialFiltration.totalComplex M) L,
      ∀ ℓ : L, μ.cutComplex ℓ = M (OrderDual.toDual ℓ)) ↔
      ∀ S : Set L,
        (⟨M (OrderDual.toDual (sSup S)),
          DecreasingSimplicialFiltration.le_totalComplex M (sSup S)⟩ :
          Set.Iic (DecreasingSimplicialFiltration.totalComplex M)) =
          ⨅ ℓ ∈ S, ⟨M (OrderDual.toDual ℓ),
            DecreasingSimplicialFiltration.le_totalComplex M ℓ⟩ := by
  rw [exists_lfuzzySubcomplex_cutComplex_eq_iff]
  refine forall_congr' fun S ↦ ?_
  let totM := DecreasingSimplicialFiltration.totalComplex M
  let K : PreAbstractSimplicialComplex V :=
    { faces := (⋂ ℓ ∈ S, (M (OrderDual.toDual ℓ)).faces) ∩ totM.faces
      isRelLowerSet_faces := fun {σ} ⟨hS, htot⟩ ↦
        ⟨(totM.isRelLowerSet_faces htot).1, fun τ hτσ hτne ↦
          ⟨Set.mem_iInter₂.mpr fun ℓ hℓ ↦
            ((M (OrderDual.toDual ℓ)).isRelLowerSet_faces (Set.mem_iInter₂.mp hS ℓ hℓ)).2
              hτσ hτne,
            (totM.isRelLowerSet_faces htot).2 hτσ hτne⟩⟩ }
  have hK_le : K ≤ totM := Set.inter_subset_right
  have hK_eq_iInf : (⟨K, hK_le⟩ : Set.Iic totM) =
      ⨅ ℓ ∈ S, ⟨M (OrderDual.toDual ℓ), DecreasingSimplicialFiltration.le_totalComplex M ℓ⟩ := by
    refine le_antisymm
      (le_iInf₂ fun ℓ hℓ ↦ Subtype.mk_le_mk.mpr fun _ hσ ↦ Set.mem_iInter₂.mp hσ.1 ℓ hℓ)
      (Subtype.mk_le_mk.mpr fun σ hσ ↦ ⟨Set.mem_iInter₂.mpr fun ℓ hℓ ↦ ?_,
        (⨅ c ∈ S, (⟨M (OrderDual.toDual c),
          DecreasingSimplicialFiltration.le_totalComplex M c⟩ : Set.Iic totM)).2 hσ⟩)
    have hle : (⨅ c ∈ S, (⟨M (OrderDual.toDual c),
        DecreasingSimplicialFiltration.le_totalComplex M c⟩ : Set.Iic totM)) ≤
        ⟨M (OrderDual.toDual ℓ), DecreasingSimplicialFiltration.le_totalComplex M ℓ⟩ :=
      iInf₂_le ℓ hℓ
    exact Subtype.mk_le_mk.mp hle hσ
  rw [← hK_eq_iInf, Subtype.ext_iff, PreAbstractSimplicialComplex.ext_iff]

/-- Equivalent non-empty-subset formulation of the decreasing-filtration fuzzy characterization. -/
theorem exists_lfuzzySubcomplex_cutComplex_eq_iff_nonempty [CompletelyDistribLattice L]
    (M : DecreasingSimplicialFiltration L V) :
    (∃ μ : LFuzzySubcomplex (DecreasingSimplicialFiltration.totalComplex M) L,
      ∀ ℓ : L, μ.cutComplex ℓ = M (OrderDual.toDual ℓ)) ↔
      ∀ S : Set L, S.Nonempty → (M (OrderDual.toDual (sSup S))).faces =
        ⋂ ℓ ∈ S, (M (OrderDual.toDual ℓ)).faces := by
  rw [exists_lfuzzySubcomplex_cutComplex_eq_iff]
  refine ⟨fun h S ⟨ℓ₀, hℓ₀⟩ ↦ ?_, fun h S ↦ ?_⟩
  · rw [h S, Set.inter_eq_left]
    exact (Set.biInter_subset_of_mem hℓ₀).trans
      (DecreasingSimplicialFiltration.le_totalComplex M ℓ₀)
  · rcases S.eq_empty_or_nonempty with rfl | ⟨ℓ₀, hℓ₀⟩
    · rw [sSup_empty, ← DecreasingSimplicialFiltration.totalComplex_eq_apply_bot]; simp
    · rw [h S ⟨ℓ₀, hℓ₀⟩, eq_comm, Set.inter_eq_left]
      exact (Set.biInter_subset_of_mem hℓ₀).trans
        (DecreasingSimplicialFiltration.le_totalComplex M ℓ₀)

/-- Uniqueness of the representing $L$-fuzzy subcomplex: any `μ` whose cuts equal `M` coincides
with `filtrationSubcomplex M`. -/
theorem eq_filtrationSubcomplex_of_cutComplex_eq [CompleteLattice L]
    (M : DecreasingSimplicialFiltration L V)
    {μ : LFuzzySubcomplex (DecreasingSimplicialFiltration.totalComplex M) L}
    (hμ : ∀ ℓ : L, μ.cutComplex ℓ = M (OrderDual.toDual ℓ)) :
    μ = filtrationSubcomplex M := by
  ext σ
  rw [fuzzy_eq_sSup_weakCut μ.toLFuzzySet σ, filtrationSubcomplex_apply]
  congr 1; ext ℓ
  change σ ∈ μ.toLFuzzySet.weakCut ℓ ↔ (σ : Finset V) ∈ (M (OrderDual.toDual ℓ)).faces
  rw [FuzzySet.LFuzzySet.mem_weakCut_iff, ← LFuzzySubcomplex.coe_mem_cutComplex_faces_iff, hμ ℓ]

/-- Non-tautology witness over `FreeDistribLattice (Fin 2)`: there exists a decreasing filtration
`M` whose cuts do not commute with binary joins and hence admit no representing $L$-fuzzy
subcomplex. -/
theorem exists_decreasingSimplicialFiltration_not_exists_lfuzzySubcomplex :
    ∃ M : DecreasingSimplicialFiltration (FreeDistribLattice (Fin 2)) Unit,
      ¬ ∃ μ : LFuzzySubcomplex (DecreasingSimplicialFiltration.totalComplex M)
          (FreeDistribLattice (Fin 2)),
        ∀ ℓ : FreeDistribLattice (Fin 2), μ.cutComplex ℓ = M (OrderDual.toDual ℓ) := by
  classical
  let x := FreeDistribLattice.gen (0 : Fin 2)
  let y := FreeDistribLattice.gen (1 : Fin 2)
  let M : DecreasingSimplicialFiltration (FreeDistribLattice (Fin 2)) Unit :=
    { toFun := fun ℓ ↦ if OrderDual.ofDual ℓ ≤ x ∨ OrderDual.ofDual ℓ ≤ y then ⊤ else ⊥
      monotone' := fun ℓ₁ ℓ₂ h ↦ by
        have hle : OrderDual.ofDual ℓ₂ ≤ OrderDual.ofDual ℓ₁ := h
        dsimp only
        split_ifs with h₁ h₂
        · exact le_rfl
        · exact (h₂ (h₁.imp hle.trans hle.trans)).elim
        · exact bot_le
        · exact le_rfl }
  refine ⟨M, ?_⟩
  rw [exists_lfuzzySubcomplex_cutComplex_eq_iff_nonempty]
  intro h
  have hxy := h {x, y} ⟨x, Set.mem_insert x {y}⟩
  have hlhs : (M (OrderDual.toDual (sSup ({x, y} : Set (FreeDistribLattice (Fin 2)))))).faces =
      ∅ := by
    rw [sSup_pair]
    have hnot : ¬ (x ⊔ y ≤ x ∨ x ⊔ y ≤ y) := by
      rintro (hx | hy)
      · exact FreeDistribLattice.not_gen_one_le_gen_zero_fin2 (le_sup_right.trans hx)
      · exact FreeDistribLattice.not_gen_zero_le_gen_one_fin2 (le_sup_left.trans hy)
    change (if x ⊔ y ≤ x ∨ x ⊔ y ≤ y then (⊤ : PreAbstractSimplicialComplex Unit) else ⊥).faces = ∅
    split_ifs; rfl
  have hmem_rhs : ({()} : Finset Unit) ∈
      ⋂ ℓ ∈ ({x, y} : Set (FreeDistribLattice (Fin 2))), (M (OrderDual.toDual ℓ)).faces := by
    rw [Set.mem_iInter₂]
    rintro ℓ (rfl | rfl)
    · change ({()} : Finset Unit) ∈
        (if x ≤ x ∨ x ≤ y then (⊤ : PreAbstractSimplicialComplex Unit) else ⊥).faces
      split_ifs with hc
      · exact Finset.singleton_nonempty ()
      · exact (hc (Or.inl le_rfl)).elim
    · change ({()} : Finset Unit) ∈
        (if y ≤ x ∨ y ≤ y then (⊤ : PreAbstractSimplicialComplex Unit) else ⊥).faces
      split_ifs with hc
      · exact Finset.singleton_nonempty ()
      · exact (hc (Or.inr le_rfl)).elim
  rw [← hxy, hlhs] at hmem_rhs
  exact hmem_rhs

/-! #### Canonical Representation of Any Poset Filtration as an `UpSetPoset P`-Fuzzy Subcomplex -/

/-- The decreasing filtration `M_F : DecreasingSimplicialFiltration (UpSetPoset P) V` induced by
`F : SimplicialFiltration P V`, sending `A : UpSetPoset P` to
`{σ ∈ F.totalComplex.faces | ∀ p ∈ A, σ ∈ (F p).faces}`. -/
def inducedDecreasingFiltration [Preorder P] (F : SimplicialFiltration P V) :
    DecreasingSimplicialFiltration (UpSetPoset P) V where
  toFun A :=
    { faces := {σ ∈ (SimplicialFiltration.totalComplex F).faces |
        ∀ p ∈ OrderDual.ofDual A, σ ∈ (F p).faces}
      isRelLowerSet_faces := fun {_} ⟨htot, hA⟩ ↦
        ⟨((SimplicialFiltration.totalComplex F).isRelLowerSet_faces htot).1,
          fun _ hτσ hτne ↦
            ⟨((SimplicialFiltration.totalComplex F).isRelLowerSet_faces htot).2 hτσ hτne,
              fun p hp ↦ ((F p).isRelLowerSet_faces (hA p hp)).2 hτσ hτne⟩⟩ }
  monotone' _ _ h _ hσ := ⟨hσ.1, fun p hp ↦ hσ.2 p ((UpSetPoset.le_iff_subset.mp h) hp)⟩

@[simp, grind =] lemma mem_inducedDecreasingFiltration_faces_iff [Preorder P]
    (F : SimplicialFiltration P V) (A : UpSetPoset P) (σ : Finset V) :
    σ ∈ (inducedDecreasingFiltration F (OrderDual.toDual A)).faces ↔
      σ ∈ (SimplicialFiltration.totalComplex F).faces ∧ ∀ p ∈ A, σ ∈ (F p).faces := Iff.rfl

/-- For any non-empty up-set `A`, `(inducedDecreasingFiltration F (toDual A)).faces` equals
`⋂ p ∈ (A : Set P), (F p).faces`. -/
theorem faces_inducedDecreasingFiltration_of_nonempty [Preorder P] (F : SimplicialFiltration P V)
    {A : UpSetPoset P} (hA : (A : Set P).Nonempty) :
    (inducedDecreasingFiltration F (OrderDual.toDual A)).faces =
      ⋂ p ∈ (A : Set P), (F p).faces := by
  obtain ⟨p₀, hp₀⟩ := hA; ext σ
  simp only [mem_inducedDecreasingFiltration_faces_iff, Set.mem_iInter, SetLike.mem_coe]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨SimplicialFiltration.le_totalComplex F p₀ (h p₀ hp₀), h⟩⟩

/-- At the empty up-set `⊥`, `inducedDecreasingFiltration F (toDual ⊥)` recovers `F.totalComplex`.
-/
theorem inducedDecreasingFiltration_bot [Preorder P] (F : SimplicialFiltration P V) :
    inducedDecreasingFiltration F (OrderDual.toDual (⊥ : UpSetPoset P)) =
      SimplicialFiltration.totalComplex F := by
  ext σ; rw [mem_inducedDecreasingFiltration_faces_iff]; simp

/-- Factorization identity `M_F(P^{\geq p}) = F(p)` at every `p : P`. -/
@[simp] theorem inducedDecreasingFiltration_principalUpSet [Preorder P]
    (F : SimplicialFiltration P V) (p : P) :
    inducedDecreasingFiltration F (OrderDual.toDual (principalUpSet p)) = F p := by
  ext σ; simp only [mem_inducedDecreasingFiltration_faces_iff, mem_principalUpSet_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h p le_rfl,
    fun hσ ↦ ⟨SimplicialFiltration.le_totalComplex F p hσ, fun _ hpq ↦ F.monotone hpq hσ⟩⟩

/-- Order-homomorphism factorization `F = M_F ∘ ι` through `principalUpSet`. -/
theorem inducedDecreasingFiltration_comp_principalUpSet [Preorder P]
    (F : SimplicialFiltration P V) :
    (inducedDecreasingFiltration F).comp
      ⟨fun p : P ↦ OrderDual.toDual (principalUpSet p),
        fun _ _ h ↦ principalUpSet_antitone h⟩ = F :=
  OrderHom.ext _ _ (funext (inducedDecreasingFiltration_principalUpSet F))

/-- The total complex `Σ_{M_F}` of `inducedDecreasingFiltration F` agrees with `F.totalComplex`. -/
@[simp] theorem totalComplex_inducedDecreasingFiltration [Preorder P]
    (F : SimplicialFiltration P V) :
    DecreasingSimplicialFiltration.totalComplex (inducedDecreasingFiltration F) =
      SimplicialFiltration.totalComplex F := by
  rw [DecreasingSimplicialFiltration.totalComplex_eq_apply_bot, inducedDecreasingFiltration_bot]

/-- `inducedDecreasingFiltration F` preserves arbitrary joins in `UpSetPoset P`. -/
theorem faces_inducedDecreasingFiltration_sSup [Preorder P] (F : SimplicialFiltration P V)
    (S : Set (UpSetPoset P)) :
    (inducedDecreasingFiltration F (OrderDual.toDual (sSup S))).faces =
      (⋂ A ∈ S, (inducedDecreasingFiltration F (OrderDual.toDual A)).faces) ∩
        (DecreasingSimplicialFiltration.totalComplex (inducedDecreasingFiltration F)).faces := by
  rw [totalComplex_inducedDecreasingFiltration]; ext σ
  simp only [mem_inducedDecreasingFiltration_faces_iff, UpSetPoset.mem_sSup_iff,
    Set.mem_inter_iff, Set.mem_iInter]
  exact ⟨fun ⟨htot, h⟩ ↦ ⟨fun A hA ↦ ⟨htot, fun p hp ↦ h p ⟨A, hA, hp⟩⟩, htot⟩,
    fun ⟨h, htot⟩ ↦ ⟨htot, fun p ⟨A, hA, hp⟩ ↦ (h A hA).2 p hp⟩⟩

/-- Canonical `UpSetPoset P`-fuzzy subcomplex `μ_F` on `F.totalComplex` representing a poset
filtration `F : SimplicialFiltration P V`, assigning to each simplex `σ` the up-set
`{p : P | (σ : Finset V) ∈ (F p).faces}`. -/
def filtrationFuzzySubcomplex [Preorder P] (F : SimplicialFiltration P V) :
    LFuzzySubcomplex (SimplicialFiltration.totalComplex F) (UpSetPoset P) where
  toLFuzzySet := ⟨fun σ ↦ UpSetPoset.ofUpperSet
    {p : P | (σ : Finset V) ∈ (F p).faces} (fun _ _ hpq hp ↦ F.monotone hpq hp)⟩
  antitone_faces := fun σ₁ _ hsub ↦ UpSetPoset.le_iff_subset.mpr fun p hp ↦
    ((F p).isRelLowerSet_faces hp).2 hsub
      (((SimplicialFiltration.totalComplex F).isRelLowerSet_faces σ₁.2).1)

@[simp] theorem coe_filtrationFuzzySubcomplex_apply [Preorder P] (F : SimplicialFiltration P V)
    (σ : (SimplicialFiltration.totalComplex F).faces) :
    ((filtrationFuzzySubcomplex F σ : UpSetPoset P) : Set P) =
      {p : P | (σ : Finset V) ∈ (F p).faces} := rfl

@[simp, grind =] theorem mem_filtrationFuzzySubcomplex_apply_iff [Preorder P]
    {F : SimplicialFiltration P V} {σ : (SimplicialFiltration.totalComplex F).faces} {p : P} :
    p ∈ filtrationFuzzySubcomplex F σ ↔ (σ : Finset V) ∈ (F p).faces := Iff.rfl

/-- For every up-set `A : UpSetPoset P`, `(filtrationFuzzySubcomplex F).cutComplex A` coincides
with `inducedDecreasingFiltration F (OrderDual.toDual A)`. -/
@[simp] theorem cutComplex_filtrationFuzzySubcomplex [Preorder P] (F : SimplicialFiltration P V)
    (A : UpSetPoset P) :
    (filtrationFuzzySubcomplex F).cutComplex A =
      inducedDecreasingFiltration F (OrderDual.toDual A) := by
  ext σ
  simp only [LFuzzySubcomplex.mem_cutComplex_faces_iff, mem_inducedDecreasingFiltration_faces_iff,
    UpSetPoset.le_iff_subset, coe_filtrationFuzzySubcomplex_apply, Set.subset_def,
    Set.mem_ofPred_eq, SetLike.mem_coe]
  exact ⟨fun ⟨htot, h⟩ ↦ ⟨htot, h⟩, fun ⟨htot, h⟩ ↦ ⟨htot, h⟩⟩

/-- Evaluating the weak cut complex of `filtrationFuzzySubcomplex F` at `principalUpSet p` recovers
`F p` for every `p : P`. -/
theorem cutComplex_filtrationFuzzySubcomplex_principalUpSet [Preorder P]
    (F : SimplicialFiltration P V) (p : P) :
    (filtrationFuzzySubcomplex F).cutComplex (principalUpSet p) = F p := by
  rw [cutComplex_filtrationFuzzySubcomplex, inducedDecreasingFiltration_principalUpSet]

/-- Every poset filtration `F : SimplicialFiltration P V` is canonically represented by an
`UpSetPoset P`-fuzzy subcomplex `μ_F` of `F.totalComplex` whose weak cuts realize
`inducedDecreasingFiltration F` on all up-sets `A : UpSetPoset P` and recover `F p` at every
principal up-set `principalUpSet p`. -/
theorem exists_lfuzzySubcomplex_inducedDecreasingFiltration [Preorder P]
    (F : SimplicialFiltration P V) :
    ∃ μ_F : LFuzzySubcomplex (SimplicialFiltration.totalComplex F) (UpSetPoset P),
      (∀ A : UpSetPoset P, μ_F.cutComplex A =
        inducedDecreasingFiltration F (OrderDual.toDual A)) ∧
      (∀ p : P, μ_F.cutComplex (principalUpSet p) = F p) :=
  ⟨filtrationFuzzySubcomplex F,
    cutComplex_filtrationFuzzySubcomplex F,
    cutComplex_filtrationFuzzySubcomplex_principalUpSet F⟩

end FiltrationsAndUpSets

end Papers.arxiv_2604_08166
