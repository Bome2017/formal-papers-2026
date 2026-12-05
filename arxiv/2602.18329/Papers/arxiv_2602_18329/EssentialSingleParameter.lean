module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingsong Wang, Jiaxing He, Bingzhe Hou,
   Tieru Wu, Yang Cao, Cailing Yao, "G-LoG Bi-filtration for Medical Image Classification",
   arXiv:2602.18329 (v1), https://arxiv.org/abs/2602.18329v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Singular.ExcisiveMayerVietoris
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2602_18329.Preliminaries
public import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# Essential Single-Parameter Bi-Filtration Decomposition on `ℝ^n`

This module formalizes Section 1.2 Motivation (2) (Example 1.1, "Essential single-parameter",
lines 151–184) of Qingsong Wang, Jiaxing He, Bingzhe Hou, Tieru Wu, Yang Cao, and Cailing Yao,
*G-LoG Bi-filtration for Medical Image Classification* (`arXiv:2602.18329v1`) under standard Lean
axioms:

1. **Sublevel sets, paired bi-filtration, and single-parameter persistence modules**:
   the sublevel sets `M_sublevel f i = {x ∈ ℝ^n | f x ≤ i}` and
   `N_sublevel g j = {x ∈ ℝ^n | g x ≤ j}`, the paired bi-filtration
   `pairFilter f g x = ![f x, g x]`, the single-parameter persistent homology functor
   `singleParamPersistenceModule R k φ`, and vanishing of positive-degree singular homology on
   contractible `EuclideanSpace ℝ (Fin n)`.
2. **Excisive interior covering and Mayer–Vietoris direct-sum decomposition**:
   for disjoint compact subsets `M, N ⊆ ℝ^n` and functions `f, g : ℝ^n → ℝ` vanishing outside `M`
   and `N` respectively (generalizing the paper's continuous functions on compact disjoint
   $n$-dimensional submanifolds), whenever `0 ≤ i` and `0 ≤ j` the interiors of `M_sublevel f i`
   and `N_sublevel g j` cover `ℝ^n`. Applying the excisive Mayer–Vietoris sequence from
   `PaperLib.AlgebraicTopology.Singular.ExcisiveMayerVietoris` together with
   `H_k(ℝ^n; R) = 0` (`1 ≤ k`) yields a natural isomorphism
   `H_k(M_sublevel f i ∩ N_sublevel g j; R) ≅ H_k(M_sublevel f i; R) ⊞ H_k(N_sublevel g j; R)`
   intertwining bi-parameter and affine line-slice transitions with the direct sum of the
   single-parameter transition maps of `f` and `g`.
3. **Persistence diagram decompositions**:
   natural persistence isomorphisms on any monotone diagram landing in the nonnegative orthant
   (`restrictNonnegDiagramIso`), on the nonnegative orthant `{s : Fin 2 → ℝ // 0 ≤ s}`
   (`nonnegOrthantPersistenceIso`), and along nonnegative affine line slices
   (`nonnegRayLineSliceIso`), together with existence of monotone affine lines connecting any
   comparable `u ≤ v` (`exists_affineLine_connecting_of_le`).

For the concrete Figure 3 two-disk instantiation on `ℝ^2`, non-vanishing `H_1` witnesses at
`(0, 0)`, and the negative-threshold counterexample at `(-1, 0)` demonstrating the necessity of
`0 ≤ i, j`, see `Papers.arxiv_2602_18329.TwoDiskExample`.

## Main declarations

- `Papers.arxiv_2602_18329.M_sublevel`, `Papers.arxiv_2602_18329.N_sublevel`,
  `Papers.arxiv_2602_18329.pairFilter`,
  `Papers.arxiv_2602_18329.sublevelSet_pairFilter_eq_inter`,
  `Papers.arxiv_2602_18329.singleParamPersistenceModule`,
  `Papers.arxiv_2602_18329.isZero_singularHomology_euclideanSpace_of_pos`:
  sublevel sets, paired bi-filtration, single-parameter persistent homology, and contractibility
  vanishing on `ℝ^n`.
- `Papers.arxiv_2602_18329.M_sublevel_eq_empty_of_neg`,
  `Papers.arxiv_2602_18329.N_sublevel_eq_empty_of_neg`,
  `Papers.arxiv_2602_18329.interior_M_sublevel_union_interior_N_sublevel_eq_univ`,
  `Papers.arxiv_2602_18329.M_sublevel_union_N_sublevel_eq_univ`:
  negative-threshold emptiness and nonnegative-threshold excisive interior covering.
- `Papers.arxiv_2602_18329.mayerVietoris_exact₁`,
  `Papers.arxiv_2602_18329.mayerVietoris_exact₂`,
  `Papers.arxiv_2602_18329.mayerVietoris_exact₃`,
  `Papers.arxiv_2602_18329.epi_mayerVietorisFromBiprod_zero`,
  `Papers.arxiv_2602_18329.essentialSingleParamHomologyIso`,
  `Papers.arxiv_2602_18329.pairFilterHomologyIso`:
  Mayer–Vietoris exactness and direct-sum homology decomposition for `0 ≤ i`, `0 ≤ j`, `1 ≤ k`.
- `Papers.arxiv_2602_18329.exists_affineLine_connecting_of_le`,
  `Papers.arxiv_2602_18329.essentialSingleParamHomologyIso_naturality`,
  `Papers.arxiv_2602_18329.pairFilterHomologyIso_naturality`,
  `Papers.arxiv_2602_18329.lineSlice_transition_comm`,
  `Papers.arxiv_2602_18329.restrictNonnegDiagramIso`,
  `Papers.arxiv_2602_18329.nonnegOrthantPersistenceIso`,
  `Papers.arxiv_2602_18329.nonnegRayLineSliceIso`:
  commutative transition squares and persistence module direct-sum decomposition on the
  nonnegative orthant and along monotone affine line slices.

## Source correspondence

* Source file: `G-LoG_ams_arxiv.tex` (Section 1.2, Example 1.1,
  lines 152–184):
  - Lines 154–158 and 165–170 (sublevel sets $\mathcal{M}_i, \mathcal{N}_j$, covering
    $\mathbb{R}^n = \mathcal{M}_i \cup \mathcal{N}_j$ for $i, j \ge 0$, Mayer–Vietoris exact
    sequence, contractibility vanishing $H_k(\mathbb{R}^n) = 0$ for $k \ge 1$, and isomorphism
    $H_k(\mathcal{M}_i \cap \mathcal{N}_j) \cong H_k(\mathcal{M}_i) \oplus H_k(\mathcal{N}_j)$):
    `M_sublevel`, `N_sublevel`, `pairFilter`, `sublevelSet_pairFilter_eq_inter`,
    `interior_M_sublevel_union_interior_N_sublevel_eq_univ`,
    `M_sublevel_union_N_sublevel_eq_univ`, `mayerVietoris_exact₁`, `mayerVietoris_exact₂`,
    `mayerVietoris_exact₃`, `epi_mayerVietorisFromBiprod_zero`,
    `isZero_singularHomology_euclideanSpace_of_pos`, `essentialSingleParamHomologyIso`,
    `pairFilterHomologyIso`.
  - Lines 171–181 (bi-parameter persistence module $M_{i, j}(f, g)$, line-slice persistence module
    $M(f, g)|_{\vec{l}}$, single-parameter persistence modules $M(f)$ and $M(g)$, existence of an
    affine line connecting $\vec{u} \le \vec{v}$, commutative transition diagram, and direct-sum
    persistence isomorphism):
    `singleParamPersistenceModule`, `exists_affineLine_connecting_of_le`,
    `essentialSingleParamHomologyIso_naturality`, `pairFilterHomologyIso_naturality`,
    `lineSlice_transition_comm`, `restrictNonnegDiagramIso`, `nonnegOrthantPersistenceIso`,
    `nonnegRayLineSliceIso`.

## Formalization Notes

* `G-LoG_ams_arxiv.tex`, Example 1.1, lines 165–170 and 174–181
  (`arXiv:2602.18329v1`): Line 165 states $\mathbb{R}^n = \mathcal{M}_i \cup \mathcal{N}_j$ for
  arbitrary $i, j \in \mathbb{R}$, from which line 170 deduces
  $H_k(\mathcal{M}_i \cap \mathcal{N}_j) \cong H_k(\mathcal{M}_i) \oplus H_k(\mathcal{N}_j)$ for
  $k \ge 1$. Because $f \ge 0$ and $g \ge 0$ on $\mathbb{R}^n$, any negative threshold $i < 0$
  gives $\mathcal{M}_i = \emptyset$ (`M_sublevel_eq_empty_of_neg`). Both the covering identity and
  the Mayer–Vietoris direct-sum isomorphism hold for $i \ge 0$ and $j \ge 0$
  (`M_sublevel_union_N_sublevel_eq_univ`, `essentialSingleParamHomologyIso`); see
  `Papers.arxiv_2602_18329.TwoDiskExample` and `README.md#formalization-notes` for the
  negative-threshold
  counterexample at $(i, j) = (-1, 0)$.
-/

public section

open CategoryTheory Limits Topology PaperLib.CategoryTheory

universe w u

namespace Papers.arxiv_2602_18329

section SublevelAndSingleParam

variable {n : ℕ}

/-- Sublevel set `M_sublevel f i = {x ∈ ℝ^n | f x ≤ i}` ($\mathcal{M}_i$) of a real-valued filter
function `f : EuclideanSpace ℝ (Fin n) → ℝ` at threshold `i : ℝ`. -/
@[expose] def M_sublevel (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | f x ≤ i}

/-- Definitional unfolding of `M_sublevel`. -/
lemma M_sublevel_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : ℝ) :
    M_sublevel f i = {x : EuclideanSpace ℝ (Fin n) | f x ≤ i} := by
  rfl

@[simp, grind =]
lemma mem_M_sublevel_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : x ∈ M_sublevel f i ↔ f x ≤ i :=
  Iff.rfl

lemma M_sublevel_mono (f : EuclideanSpace ℝ (Fin n) → ℝ) {i₁ i₂ : ℝ} (hi : i₁ ≤ i₂) :
    M_sublevel f i₁ ⊆ M_sublevel f i₂ := fun _ hx ↦ hx.trans hi

/-- Sublevel set `N_sublevel g j = {x ∈ ℝ^n | g x ≤ j}` ($\mathcal{N}_j$) of a real-valued filter
function `g : EuclideanSpace ℝ (Fin n) → ℝ` at threshold `j : ℝ`. -/
@[expose] def N_sublevel (g : EuclideanSpace ℝ (Fin n) → ℝ) (j : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | g x ≤ j}

/-- Definitional unfolding of `N_sublevel`. -/
lemma N_sublevel_def (g : EuclideanSpace ℝ (Fin n) → ℝ) (j : ℝ) :
    N_sublevel g j = {x : EuclideanSpace ℝ (Fin n) | g x ≤ j} := by
  rfl

@[simp, grind =]
lemma mem_N_sublevel_iff (g : EuclideanSpace ℝ (Fin n) → ℝ) (j : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : x ∈ N_sublevel g j ↔ g x ≤ j :=
  Iff.rfl

lemma N_sublevel_mono (g : EuclideanSpace ℝ (Fin n) → ℝ) {j₁ j₂ : ℝ} (hj : j₁ ≤ j₂) :
    N_sublevel g j₁ ⊆ N_sublevel g j₂ := fun _ hx ↦ hx.trans hj

/-- Paired bi-parameter filter function `pairFilter f g : EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ`
defined by `x ↦ ![f x, g x]`. -/
@[expose] def pairFilter (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin 2 → ℝ := ![f x, g x]

/-- Definitional unfolding of `pairFilter`. -/
lemma pairFilter_def (f g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pairFilter f g x = ![f x, g x] := by
  rfl

@[simp, grind =]
lemma pairFilter_apply_zero (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : pairFilter f g x 0 = f x := by
  rfl

@[simp, grind =]
lemma pairFilter_apply_one (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : pairFilter f g x 1 = g x := by
  rfl

/-- The bi-parameter sublevel set `{x | pairFilter f g x ≤ s}` at threshold `s : Fin 2 → ℝ` is the
intersection `M_sublevel f (s 0) ∩ N_sublevel g (s 1)`. -/
theorem sublevelSet_pairFilter_eq_inter (f g : EuclideanSpace ℝ (Fin n) → ℝ) (s : Fin 2 → ℝ) :
    {x : EuclideanSpace ℝ (Fin n) | pairFilter f g x ≤ s} =
      M_sublevel f (s 0) ∩ N_sublevel g (s 1) := by
  ext x
  simp only [Set.mem_ofPred_eq, Pi.le_def, Fin.forall_fin_two, pairFilter_apply_zero,
    pairFilter_apply_one, Set.mem_inter_iff, mem_M_sublevel_iff, mem_N_sublevel_iff]

/-- Canonical isomorphism in `TopCat` identifying the bi-parameter sublevel subspace
`{x | pairFilter f g x ≤ s}` with `↥(M_sublevel f (s 0) ∩ N_sublevel g (s 1))` via mutual
continuous inclusions. -/
def pairFilterSublevelTopIso (f g : EuclideanSpace ℝ (Fin n) → ℝ) (s : Fin 2 → ℝ) :
    TopCat.of {x : EuclideanSpace ℝ (Fin n) | pairFilter f g x ≤ s} ≅
      TopCat.of ↥(M_sublevel f (s 0) ∩ N_sublevel g (s 1)) where
  hom := TopCat.ofHom (ContinuousMap.inclusion (sublevelSet_pairFilter_eq_inter f g s).le)
  inv := TopCat.ofHom (ContinuousMap.inclusion (sublevelSet_pairFilter_eq_inter f g s).ge)
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

@[simp, grind =]
lemma pairFilterSublevelTopIso_hom (f g : EuclideanSpace ℝ (Fin n) → ℝ) (s : Fin 2 → ℝ) :
    (pairFilterSublevelTopIso f g s).hom =
      TopCat.ofHom (ContinuousMap.inclusion (sublevelSet_pairFilter_eq_inter f g s).le) := by
  rfl

@[simp, grind =]
lemma pairFilterSublevelTopIso_inv (f g : EuclideanSpace ℝ (Fin n) → ℝ) (s : Fin 2 → ℝ) :
    (pairFilterSublevelTopIso f g s).inv =
      TopCat.ofHom (ContinuousMap.inclusion (sublevelSet_pairFilter_eq_inter f g s).ge) := by
  rfl

/-- Single-parameter sublevel persistent singular homology module `t ↦ H_k({x ∈ X | φ x ≤ t}; R)`
associated with a real-valued filter function `φ : X → ℝ`. -/
@[expose] noncomputable def singleParamPersistenceModule {X : Type w} [TopologicalSpace X]
    (R : Type u) [CommRing R] [Limits.HasCoproducts.{w} (ModuleCat.{u} R)]
    (k : ℕ) (φ : X → ℝ) : Preorder.Diagram ℝ (ModuleCat.{u} R) :=
  PaperLib.AlgebraicTopology.sublevelPersistentHomologyFunctor φ
    (ModuleCat.{u} R) (ModuleCat.of R R) k

/-- Definitional unfolding of `singleParamPersistenceModule`. -/
lemma singleParamPersistenceModule_def {X : Type w} [TopologicalSpace X]
    (R : Type u) [CommRing R] [Limits.HasCoproducts.{w} (ModuleCat.{u} R)]
    (k : ℕ) (φ : X → ℝ) :
    singleParamPersistenceModule R k φ =
      PaperLib.AlgebraicTopology.sublevelPersistentHomologyFunctor φ
        (ModuleCat.{u} R) (ModuleCat.of R R) k := by
  rfl

@[simp, grind =]
lemma singleParamPersistenceModule_obj {X : Type w} [TopologicalSpace X]
    (R : Type u) [CommRing R] [Limits.HasCoproducts.{w} (ModuleCat.{u} R)]
    (k : ℕ) (φ : X → ℝ) (t : ℝ) :
    (singleParamPersistenceModule R k φ).obj t =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (ModuleCat.of R R)).obj (TopCat.of {x : X | φ x ≤ t}) := by
  rfl

@[simp]
lemma singleParamPersistenceModule_map {X : Type w} [TopologicalSpace X]
    (R : Type u) [CommRing R] [Limits.HasCoproducts.{w} (ModuleCat.{u} R)]
    (k : ℕ) (φ : X → ℝ) {s t : ℝ} (h : s ⟶ t) :
    (singleParamPersistenceModule R k φ).map h =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (ModuleCat.of R R)).map ((TauCeti.sublevelPair φ (leOfHom h)).map) := by
  rfl

/-- Vanishing of the positive-degree singular homology of `EuclideanSpace ℝ (Fin n)`:
since `EuclideanSpace ℝ (Fin n)` is contractible, `H_k(ℝ^n; R) = 0` for all `1 ≤ k`. -/
theorem isZero_singularHomology_euclideanSpace_of_pos
    (R : Type u) [CommRing R] (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
      (ModuleCat.of R R)).obj (TopCat.of (EuclideanSpace ℝ (Fin n)))) :=
  TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of R R)
    (TopCat.of (EuclideanSpace ℝ (Fin n))) (Nat.one_le_iff_ne_zero.mp hk)

end SublevelAndSingleParam

/-! ### Disjoint-support covering and excisive Mayer–Vietoris direct-sum decomposition -/

section DisjointSupportDecomposition

variable {n : ℕ}

/-- Global nonnegativity on `ℝ^n` for a function that is nonnegative on `M` and vanishes outside
`M`. -/
theorem nonneg_of_nonneg_on_of_zero_outside {M : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_nonneg : ∀ x ∈ M, 0 ≤ f x) (hf_zero : ∀ x ∉ M, f x = 0)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ f x := by
  by_cases hx : x ∈ M
  · exact hf_nonneg x hx
  · rw [hf_zero x hx]

/-- At any negative threshold `i < 0`, the sublevel set `M_sublevel f i` is empty whenever `f` is
nonnegative on `M` and vanishes outside `M`. -/
theorem M_sublevel_eq_empty_of_neg {M : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_nonneg : ∀ x ∈ M, 0 ≤ f x) (hf_zero : ∀ x ∉ M, f x = 0)
    {i : ℝ} (hi : i < 0) : M_sublevel f i = ∅ := by
  ext x
  simp only [mem_M_sublevel_iff, Set.mem_empty_iff_false, iff_false, not_le]
  exact hi.trans_le (nonneg_of_nonneg_on_of_zero_outside hf_nonneg hf_zero x)

/-- At any negative threshold `j < 0`, the sublevel set `N_sublevel g j` is empty whenever `g` is
nonnegative on `N` and vanishes outside `N`. -/
theorem N_sublevel_eq_empty_of_neg {N : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_nonneg : ∀ x ∈ N, 0 ≤ g x) (hg_zero : ∀ x ∉ N, g x = 0)
    {j : ℝ} (hj : j < 0) : N_sublevel g j = ∅ := by
  ext x
  simp only [mem_N_sublevel_iff, Set.mem_empty_iff_false, iff_false, not_le]
  exact hj.trans_le (nonneg_of_nonneg_on_of_zero_outside hg_nonneg hg_zero x)

/-- For a compact set `M ⊆ ℝ^n` and a function `f` vanishing outside `M`, the open complement `Mᶜ`
lies inside `interior (M_sublevel f i)` for every `0 ≤ i`. -/
theorem compl_subset_interior_M_sublevel {M : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hf_zero : ∀ x ∉ M, f x = 0) {i : ℝ} (hi : 0 ≤ i) :
    Mᶜ ⊆ interior (M_sublevel f i) :=
  interior_maximal (fun x hx ↦ by rw [mem_M_sublevel_iff, hf_zero x hx]; exact hi)
    hM.isClosed.isOpen_compl

/-- For a compact set `N ⊆ ℝ^n` and a function `g` vanishing outside `N`, the open complement `Nᶜ`
lies inside `interior (N_sublevel g j)` for every `0 ≤ j`. -/
theorem compl_subset_interior_N_sublevel {N : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hN : IsCompact N) (hg_zero : ∀ x ∉ N, g x = 0) {j : ℝ} (hj : 0 ≤ j) :
    Nᶜ ⊆ interior (N_sublevel g j) :=
  interior_maximal (fun x hx ↦ by rw [mem_N_sublevel_iff, hg_zero x hx]; exact hj)
    hN.isClosed.isOpen_compl

/-- For compact disjoint subsets `M, N ⊆ ℝ^n` and functions `f, g : ℝ^n → ℝ` vanishing outside `M`
and `N`, the interiors of `M_sublevel f i` and `N_sublevel g j` cover `ℝ^n` whenever `0 ≤ i` and
`0 ≤ j`. -/
theorem interior_M_sublevel_union_interior_N_sublevel_eq_univ
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    interior (M_sublevel f i) ∪ interior (N_sublevel g j) = Set.univ := by
  have hcompl : Mᶜ ∪ Nᶜ = Set.univ := by
    rw [← Set.compl_inter, hMN.inter_eq, Set.compl_empty]
  exact Set.eq_univ_of_subset
    (Set.union_subset_union
      (compl_subset_interior_M_sublevel hM hf_zero hi)
      (compl_subset_interior_N_sublevel hN hg_zero hj))
    hcompl

/-- For compact disjoint subsets `M, N ⊆ ℝ^n` and functions `f, g : ℝ^n → ℝ` vanishing outside `M`
and `N`, the sublevel sets `M_sublevel f i` and `N_sublevel g j` cover `ℝ^n` whenever `0 ≤ i` and
`0 ≤ j`: $\mathcal{M}_i \cup \mathcal{N}_j = \mathbb{R}^n$. -/
theorem M_sublevel_union_N_sublevel_eq_univ
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    M_sublevel f i ∪ N_sublevel g j = Set.univ :=
  Set.eq_univ_of_subset (Set.union_subset_union interior_subset interior_subset)
    (interior_M_sublevel_union_interior_N_sublevel_eq_univ hM hN hMN hf_zero hg_zero hi hj)

/-- Exactness of the Mayer–Vietoris sequence of `(M_sublevel f i, N_sublevel g j)` at
`H_q(M_sublevel f i ∩ N_sublevel g j; R)` for `0 ≤ i` and `0 ≤ j`. -/
theorem mayerVietoris_exact₁ (R : Type u) [CommRing R]
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (p q : ℕ) (hpq : q + 1 = p := by lia) :
    (ShortComplex.mk _ _
      (TopCat.excisiveMayerVietorisδ_toBiprod (ModuleCat.of R R)
        (X := TopCat.of (EuclideanSpace ℝ (Fin n)))
        (interior_M_sublevel_union_interior_N_sublevel_eq_univ
          hM hN hMN hf_zero hg_zero hi hj) p q hpq)).Exact :=
  TopCat.excisiveMayerVietoris_exact₁ (ModuleCat.of R R)
    (X := TopCat.of (EuclideanSpace ℝ (Fin n)))
    (interior_M_sublevel_union_interior_N_sublevel_eq_univ hM hN hMN hf_zero hg_zero hi hj)
    p q hpq

/-- Exactness of the Mayer–Vietoris sequence of `(M_sublevel f i, N_sublevel g j)` at
`H_p(M_sublevel f i; R) ⊞ H_p(N_sublevel g j; R)` for `0 ≤ i` and `0 ≤ j`. -/
theorem mayerVietoris_exact₂ (R : Type u) [CommRing R]
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (p : ℕ) :
    (ShortComplex.mk _ _
      (SSet.mayerVietorisToBiprod_fromBiprod (ModuleCat.of R R)
        ((TopCat.commSq_ofHom_inter
          (M_sublevel f i : Set (TopCat.of (EuclideanSpace ℝ (Fin n))))
          (N_sublevel g j : Set (TopCat.of (EuclideanSpace ℝ (Fin n))))).map
          TopCat.toSSet) p)).Exact :=
  TopCat.excisiveMayerVietoris_exact₂ (ModuleCat.of R R)
    (X := TopCat.of (EuclideanSpace ℝ (Fin n)))
    (interior_M_sublevel_union_interior_N_sublevel_eq_univ hM hN hMN hf_zero hg_zero hi hj) p

/-- Exactness of the Mayer–Vietoris sequence of `(M_sublevel f i, N_sublevel g j)` at
`H_p(ℝ^n; R)` for `0 ≤ i` and `0 ≤ j`. -/
theorem mayerVietoris_exact₃ (R : Type u) [CommRing R]
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (p q : ℕ) (hpq : q + 1 = p := by lia) :
    (ShortComplex.mk _ _
      (TopCat.excisiveMayerVietorisFromBiprod_δ (ModuleCat.of R R)
        (X := TopCat.of (EuclideanSpace ℝ (Fin n)))
        (interior_M_sublevel_union_interior_N_sublevel_eq_univ
          hM hN hMN hf_zero hg_zero hi hj) p q hpq)).Exact :=
  TopCat.excisiveMayerVietoris_exact₃ (ModuleCat.of R R)
    (X := TopCat.of (EuclideanSpace ℝ (Fin n)))
    (interior_M_sublevel_union_interior_N_sublevel_eq_univ hM hN hMN hf_zero hg_zero hi hj)
    p q hpq

/-- Surjectivity of `H_0(M_sublevel f i; R) ⊞ H_0(N_sublevel g j; R) ⟶ H_0(ℝ^n; R)` at the
degree-zero endpoint of the Mayer–Vietoris sequence for `0 ≤ i` and `0 ≤ j`. -/
theorem epi_mayerVietorisFromBiprod_zero (R : Type u) [CommRing R]
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    Epi (SSet.mayerVietorisFromBiprod (ModuleCat.of R R)
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (M_sublevel f i))))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (N_sublevel g j)))) 0) :=
  TopCat.epi_excisiveMayerVietorisFromBiprod_zero (ModuleCat.of R R)
    (X := TopCat.of (EuclideanSpace ℝ (Fin n)))
    (interior_M_sublevel_union_interior_N_sublevel_eq_univ hM hN hMN hf_zero hg_zero hi hj)

/-- Direct-sum homology isomorphism
`H_k(M_sublevel f i ∩ N_sublevel g j; R) ≅ H_k(M_sublevel f i; R) ⊞ H_k(N_sublevel g j; R)`
induced by the Mayer–Vietoris morphism $\Phi = (i_{\mathcal{M}*}, -i_{\mathcal{N}*})$ for any
`1 ≤ k` and nonnegative thresholds `0 ≤ i` and `0 ≤ j`. -/
noncomputable def essentialSingleParamHomologyIso (R : Type u) [CommRing R]
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {k : ℕ} (hk : 1 ≤ k) {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
      (ModuleCat.of R R)).obj (TopCat.of ↥(M_sublevel f i ∩ N_sublevel g j)) ≅
      (singleParamPersistenceModule R k f).obj i ⊞
        (singleParamPersistenceModule R k g).obj j :=
  TopCat.excisiveMayerVietorisIso (ModuleCat.of R R)
    (X := TopCat.of (EuclideanSpace ℝ (Fin n)))
    (interior_M_sublevel_union_interior_N_sublevel_eq_univ hM hN hMN hf_zero hg_zero hi hj) k
    (isZero_singularHomology_euclideanSpace_of_pos R n (Nat.le_add_right_of_le hk))
    (isZero_singularHomology_euclideanSpace_of_pos R n hk)

@[simp]
lemma essentialSingleParamHomologyIso_hom (R : Type u) [CommRing R]
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {k : ℕ} (hk : 1 ≤ k) {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    (essentialSingleParamHomologyIso R hM hN hMN hf_zero hg_zero hk hi hj).hom =
      SSet.mayerVietorisToBiprod (ModuleCat.of R R)
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion
            (Set.inter_subset_left (s := M_sublevel f i) (t := N_sublevel g j)))))
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion
            (Set.inter_subset_right (s := M_sublevel f i) (t := N_sublevel g j))))) k := by
  exact TopCat.excisiveMayerVietorisIso_hom (ModuleCat.of R R)
    (X := TopCat.of (EuclideanSpace ℝ (Fin n)))
    (interior_M_sublevel_union_interior_N_sublevel_eq_univ hM hN hMN hf_zero hg_zero hi hj) k
    (isZero_singularHomology_euclideanSpace_of_pos R n (Nat.le_add_right_of_le hk))
    (isZero_singularHomology_euclideanSpace_of_pos R n hk)

/-- Naturality of `essentialSingleParamHomologyIso` under threshold transitions `i₁ ≤ i₂` and
`j₁ ≤ j₂` in the nonnegative orthant (`0 ≤ i₁`, `0 ≤ j₁`). -/
@[reassoc]
theorem essentialSingleParamHomologyIso_naturality (R : Type u) [CommRing R]
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {k : ℕ} (hk : 1 ≤ k) {i₁ i₂ j₁ j₂ : ℝ}
    (hi₁ : 0 ≤ i₁) (hj₁ : 0 ≤ j₁) (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    (essentialSingleParamHomologyIso R hM hN hMN hf_zero hg_zero hk hi₁ hj₁).hom ≫
      Limits.biprod.map
        ((singleParamPersistenceModule R k f).map (homOfLE hi))
        ((singleParamPersistenceModule R k g).map (homOfLE hj)) =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (ModuleCat.of R R)).map
          (TopCat.ofHom (ContinuousMap.inclusion
            (Set.inter_subset_inter (M_sublevel_mono f hi) (N_sublevel_mono g hj)))) ≫
        (essentialSingleParamHomologyIso R hM hN hMN hf_zero hg_zero hk
          (hi₁.trans hi) (hj₁.trans hj)).hom := by
  rw [essentialSingleParamHomologyIso_hom, essentialSingleParamHomologyIso_hom,
    singleParamPersistenceModule_map, singleParamPersistenceModule_map]
  exact TopCat.mayerVietorisToBiprod_inclusion_naturality
    (X := TopCat.of (EuclideanSpace ℝ (Fin n))) (ModuleCat.of R R)
    (M_sublevel_mono f hi) (N_sublevel_mono g hj) k

section
attribute [local instance 10] CategoryTheory.pi

/-- Direct-sum homology isomorphism at threshold `s : Fin 2 → ℝ` (`0 ≤ s`) for the paired
bi-parameter persistence module `sublevelPersistenceModule R k (pairFilter f g)`:
`M_s(f, g) ≅ M_{s 0}(f) ⊞ M_{s 1}(g)`. -/
noncomputable def pairFilterHomologyIso (R : Type u) [CommRing R]
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {k : ℕ} (hk : 1 ≤ k) {s : Fin 2 → ℝ} (hs : 0 ≤ s) :
    (sublevelPersistenceModule R k (pairFilter f g)).obj s ≅
      (singleParamPersistenceModule R k f).obj (s 0) ⊞
        (singleParamPersistenceModule R k g).obj (s 1) :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
    (ModuleCat.of R R)).mapIso (pairFilterSublevelTopIso f g s)) ≪≫
    essentialSingleParamHomologyIso R hM hN hMN hf_zero hg_zero hk (hs 0) (hs 1)

lemma pairFilterHomologyIso_hom (R : Type u) [CommRing R]
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {k : ℕ} (hk : 1 ≤ k) {s : Fin 2 → ℝ} (hs : 0 ≤ s) :
    (pairFilterHomologyIso R hM hN hMN hf_zero hg_zero hk hs).hom =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (ModuleCat.of R R)).map (pairFilterSublevelTopIso f g s).hom ≫
        (essentialSingleParamHomologyIso R hM hN hMN hf_zero hg_zero hk (hs 0) (hs 1)).hom := by
  rfl

lemma pairFilterHomologyIso_inv (R : Type u) [CommRing R]
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {k : ℕ} (hk : 1 ≤ k) {s : Fin 2 → ℝ} (hs : 0 ≤ s) :
    (pairFilterHomologyIso R hM hN hMN hf_zero hg_zero hk hs).inv =
      (essentialSingleParamHomologyIso R hM hN hMN hf_zero hg_zero hk (hs 0) (hs 1)).inv ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
          (ModuleCat.of R R)).map (pairFilterSublevelTopIso f g s).inv := by
  rfl

/-- Commutative transition square for the paired bi-parameter persistence module
`sublevelPersistenceModule R k (pairFilter f g)`: for any `u ≤ v` in `Fin 2 → ℝ` with `0 ≤ u`,
`pairFilterHomologyIso` intertwines the bi-parameter transition map `π(f, g)_{u, v}` with the
direct sum `π(f)_{u 0, v 0} ⊞ π(g)_{u 1, v 1}` of the single-parameter transition maps. -/
@[reassoc]
theorem pairFilterHomologyIso_naturality (R : Type u) [CommRing R]
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {k : ℕ} (hk : 1 ≤ k) {u v : Fin 2 → ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (pairFilterHomologyIso R hM hN hMN hf_zero hg_zero hk hu).hom ≫
      Limits.biprod.map
        ((singleParamPersistenceModule R k f).map (homOfLE (huv 0)))
        ((singleParamPersistenceModule R k g).map (homOfLE (huv 1))) =
      (sublevelPersistenceModule R k (pairFilter f g)).map (homOfLE huv) ≫
        (pairFilterHomologyIso R hM hN hMN hf_zero hg_zero hk (hu.trans huv)).hom := by
  rw [pairFilterHomologyIso_hom, pairFilterHomologyIso_hom]
  change (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
      (ModuleCat.of R R)).map (pairFilterSublevelTopIso f g u).hom ≫
      (essentialSingleParamHomologyIso R hM hN hMN hf_zero hg_zero hk (hu 0) (hu 1)).hom) ≫
    Limits.biprod.map
      ((singleParamPersistenceModule R k f).map (homOfLE (huv 0)))
      ((singleParamPersistenceModule R k g).map (homOfLE (huv 1))) =
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
      (ModuleCat.of R R)).map
        (TopCat.ofHom (ContinuousMap.inclusion
          (show {x : EuclideanSpace ℝ (Fin n) | pairFilter f g x ≤ u} ⊆
            {x : EuclideanSpace ℝ (Fin n) | pairFilter f g x ≤ v} from
            fun _ hx ↦ hx.trans huv))) ≫
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (ModuleCat.of R R)).map (pairFilterSublevelTopIso f g v).hom ≫
        (essentialSingleParamHomologyIso R hM hN hMN hf_zero hg_zero hk
          ((hu.trans huv) 0) ((hu.trans huv) 1)).hom)
  rw [Category.assoc,
    essentialSingleParamHomologyIso_naturality R hM hN hMN hf_zero hg_zero hk
      (hu 0) (hu 1) (huv 0) (huv 1),
    ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
      (ModuleCat.of R R)).map_comp,
    ← ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
      (ModuleCat.of R R)).map_comp]
  rfl

/-- Commutative diagram along an affine line `ℓ = Preorder.affineLine a b` (`0 ≤ a`) joining
`u = ℓ s'` and `v = ℓ t'` for `s' ≤ t'` with `0 ≤ u`: the line-slice transition map
`(M(f, g)|_ℓ).map (homOfLE hs't')` intertwines under `pairFilterHomologyIso` with
`π(f)_{u 0, v 0} ⊞ π(g)_{u 1, v 1}`. -/
@[reassoc]
theorem lineSlice_transition_comm (R : Type u) [CommRing R]
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {k : ℕ} (hk : 1 ≤ k) {a : Fin 2 → ℝ} (ha : 0 ≤ a) (b : Fin 2 → ℝ)
    {s' t' : ℝ} (hs' : 0 ≤ Preorder.affineLine a b s') (hs't' : s' ≤ t') :
    (pairFilterHomologyIso R hM hN hMN hf_zero hg_zero hk hs').hom ≫
      Limits.biprod.map
        ((singleParamPersistenceModule R k f).map
          (homOfLE (Preorder.monotone_affineLine ha b hs't' 0)))
        ((singleParamPersistenceModule R k g).map
          (homOfLE (Preorder.monotone_affineLine ha b hs't' 1))) =
      (Preorder.lineSlice ha b
        (sublevelPersistenceModule R k (pairFilter f g))).map (homOfLE hs't') ≫
        (pairFilterHomologyIso R hM hN hMN hf_zero hg_zero hk
          (hs'.trans (Preorder.monotone_affineLine ha b hs't'))).hom :=
  pairFilterHomologyIso_naturality R hM hN hMN hf_zero hg_zero hk hs'
    (Preorder.monotone_affineLine ha b hs't')

/-- Natural isomorphism of persistence diagrams over any preordered parameter space `Q` equipped
with a monotone map `γ : Q → (Fin 2 → ℝ)` landing in the nonnegative orthant (`∀ q, 0 ≤ γ q`):
the restricted bi-parameter persistence module `(M(f, g))|_γ` is naturally isomorphic to the
direct sum `directSumDiagram (M(f)|_{γ_0}) (M(g)|_{γ_1})` of the pulled-back single-parameter
persistence modules of `f` and `g`. -/
noncomputable def restrictNonnegDiagramIso {Q : Type*} [Preorder Q]
    (R : Type u) [CommRing R]
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {k : ℕ} (hk : 1 ≤ k)
    {γ : Q → Fin 2 → ℝ} (hγ : Monotone γ) (hγ_nonneg : ∀ q : Q, 0 ≤ γ q) :
    Preorder.restrictDiagram hγ (sublevelPersistenceModule R k (pairFilter f g)) ≅
      directSumDiagram
        (Preorder.restrictDiagram (fun _ _ h ↦ hγ h 0) (singleParamPersistenceModule R k f))
        (Preorder.restrictDiagram (fun _ _ h ↦ hγ h 1) (singleParamPersistenceModule R k g)) :=
  NatIso.ofComponents
    (fun q ↦ pairFilterHomologyIso R hM hN hMN hf_zero hg_zero hk (hγ_nonneg q))
    (fun {q₁ _} φ ↦
      (pairFilterHomologyIso_naturality R hM hN hMN hf_zero hg_zero hk
        (hγ_nonneg q₁) (hγ φ.le)).symm)

@[simp, grind =]
lemma restrictNonnegDiagramIso_hom_app {Q : Type*} [Preorder Q]
    (R : Type u) [CommRing R]
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {k : ℕ} (hk : 1 ≤ k)
    {γ : Q → Fin 2 → ℝ} (hγ : Monotone γ) (hγ_nonneg : ∀ q : Q, 0 ≤ γ q) (q : Q) :
    (restrictNonnegDiagramIso R hM hN hMN hf_zero hg_zero hk hγ hγ_nonneg).hom.app q =
      (pairFilterHomologyIso R hM hN hMN hf_zero hg_zero hk (hγ_nonneg q)).hom := by
  rfl

@[simp, grind =]
lemma restrictNonnegDiagramIso_inv_app {Q : Type*} [Preorder Q]
    (R : Type u) [CommRing R]
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {k : ℕ} (hk : 1 ≤ k)
    {γ : Q → Fin 2 → ℝ} (hγ : Monotone γ) (hγ_nonneg : ∀ q : Q, 0 ≤ γ q) (q : Q) :
    (restrictNonnegDiagramIso R hM hN hMN hf_zero hg_zero hk hγ hγ_nonneg).inv.app q =
      (pairFilterHomologyIso R hM hN hMN hf_zero hg_zero hk (hγ_nonneg q)).inv := by
  rfl

/-- Direct-sum decomposition of the bi-parameter persistence module
`sublevelPersistenceModule R k (pairFilter f g)` restricted to the nonnegative orthant
`{s : Fin 2 → ℝ // 0 ≤ s}` into the direct sum of the coordinate pullbacks of
`singleParamPersistenceModule R k f` and `singleParamPersistenceModule R k g`. -/
noncomputable def nonnegOrthantPersistenceIso (R : Type u) [CommRing R]
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    Preorder.restrictDiagram
      (Subtype.mono_coe (p := fun s : Fin 2 → ℝ ↦ 0 ≤ s))
      (sublevelPersistenceModule R k (pairFilter f g)) ≅
      directSumDiagram
        (Preorder.restrictDiagram
          (fun (s t : {s : Fin 2 → ℝ // 0 ≤ s}) (h : s ≤ t) ↦ h 0)
          (singleParamPersistenceModule R k f))
        (Preorder.restrictDiagram
          (fun (s t : {s : Fin 2 → ℝ // 0 ≤ s}) (h : s ≤ t) ↦ h 1)
          (singleParamPersistenceModule R k g)) :=
  restrictNonnegDiagramIso R hM hN hMN hf_zero hg_zero hk
    (Subtype.mono_coe (p := fun s : Fin 2 → ℝ ↦ 0 ≤ s)) (fun s ↦ s.2)

/-- Direct-sum decomposition of the 1-parameter affine line slice of
`sublevelPersistenceModule R k (pairFilter f g)` along `Preorder.affineLine a b` (`0 ≤ a`,
`0 ≤ b`) restricted to the nonnegative parameter ray `{t : ℝ // 0 ≤ t}`. -/
noncomputable def nonnegRayLineSliceIso (R : Type u) [CommRing R]
    {M N : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsCompact M) (hN : IsCompact N) (hMN : Disjoint M N)
    (hf_zero : ∀ x ∉ M, f x = 0) (hg_zero : ∀ x ∉ N, g x = 0)
    {k : ℕ} (hk : 1 ≤ k) {a b : Fin 2 → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Preorder.restrictDiagram
      ((Preorder.monotone_affineLine ha b).comp (Subtype.mono_coe (p := fun t : ℝ ↦ 0 ≤ t)))
      (sublevelPersistenceModule R k (pairFilter f g)) ≅
      directSumDiagram
        (Preorder.restrictDiagram
          (fun (s t : {t : ℝ // 0 ≤ t}) (h : s ≤ t) ↦ Preorder.monotone_affineLine ha b h 0)
          (singleParamPersistenceModule R k f))
        (Preorder.restrictDiagram
          (fun (s t : {t : ℝ // 0 ≤ t}) (h : s ≤ t) ↦ Preorder.monotone_affineLine ha b h 1)
          (singleParamPersistenceModule R k g)) :=
  restrictNonnegDiagramIso R hM hN hMN hf_zero hg_zero hk
    ((Preorder.monotone_affineLine ha b).comp (Subtype.mono_coe (p := fun t : ℝ ↦ 0 ≤ t)))
    (fun t i ↦ add_nonneg (hb i) (mul_nonneg t.2 (ha i)))

end

/-- For any comparable parameter vectors `u ≤ v` in `Fin 2 → ℝ`, there exists an affine line
`Preorder.affineLine a' b'` with nonnegative nonzero direction vector `0 ≤ a'` and `a' ≠ 0` and
parameters `s' ≤ t'` in `ℝ` such that `Preorder.affineLine a' b' s' = u` and
`Preorder.affineLine a' b' t' = v`. -/
theorem exists_affineLine_connecting_of_le {u v : Fin 2 → ℝ} (huv : u ≤ v) :
    ∃ (a' b' : Fin 2 → ℝ) (s' t' : ℝ),
      0 ≤ a' ∧ a' ≠ 0 ∧ s' ≤ t' ∧
        Preorder.affineLine a' b' s' = u ∧ Preorder.affineLine a' b' t' = v := by
  by_cases heq : u = v
  · subst heq
    refine ⟨![1, 1], u, 0, 0, ?_, ?_, le_rfl, Preorder.affineLine_zero _ _,
      Preorder.affineLine_zero _ _⟩
    · intro i; fin_cases i <;> exact zero_le_one
    · intro h; exact one_ne_zero (congrFun h 0)
  · refine ⟨v - u, u, 0, 1, sub_nonneg.mpr huv, sub_ne_zero.mpr (Ne.symm heq), zero_le_one,
      Preorder.affineLine_zero _ _, ?_⟩
    ext i
    simp [Preorder.affineLine_apply]

end DisjointSupportDecomposition

end Papers.arxiv_2602_18329
