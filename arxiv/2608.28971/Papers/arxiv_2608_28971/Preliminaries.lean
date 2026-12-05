module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Pena, Elias Wirth, "Calculus of the
   Facial Distance", arXiv:2608.28971, https://arxiv.org/abs/2608.28971. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Facial Distance Preliminaries and Affine-Span Minimization

Foundational definitions and structural lemmas for the facial distance and diameter of convex
polytopes in finite-dimensional real normed spaces, built on
`PaperLib.Analysis.PolyhedralBanach.Polytope` (`Convex.IsPolytope`, `Convex.IsFace`,
`Convex.IsCompactPolyhedron`) and `TauCeti.Analysis.Convex`:

- **Nonempty faces and vertex-complement polytopes**: `nonemptyFaces`, proper-face finiteness and
  nonemptiness, and the vertex-complement polytope
  $\mathcal{C}[G] = \mathrm{conv}(\mathrm{vert}(\mathcal{C}) \setminus G)$ (`vertexComp`).
- **Set-to-set distance and diameter**: `setDist`, compact-compact and closed-compact attainment,
  positivity via disjointness, and norm-supremum / compact attainment characterizations of
  `Metric.diam`.
- **Facial distance and Hahn–Banach affine separation**: `facialDistFrom` ($\Phi(F, \mathcal{C})$),
  `facialDist` ($\Phi(\mathcal{C})$), monotonicity, attainment, strict positivity via exposing
  functionals, and unit-norm Hahn–Banach separation between $\mathrm{aff}(G)$ and $\mathcal{C}[G]$
  (`exists_strongDual_norm_one_affineSpan_sep`).
- **Affine-span characterization of facial distance**: when $G$ minimizes
  $\mathrm{dist}(\mathrm{aff}(G'), \mathcal{C}[G'])$ over proper nonempty faces $G'$ of $F$ in
  $\mathcal{C}$, every minimizer $p \in \mathrm{aff}(G)$ lies in $G$ itself, yielding equality of
  $\Phi(F, \mathcal{C})$ with $\min_{G'} \mathrm{dist}(\mathrm{aff}(G'), \mathcal{C}[G'])$, together
  with concrete interval evaluations on $[a, b] \subseteq \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2608_28971.nonemptyFaces`, `Papers.arxiv_2608_28971.vertexComp`:
  nonempty faces of a set and the convex hull of extreme points outside a face.
- `Papers.arxiv_2608_28971.setDist`, `Papers.arxiv_2608_28971.diam_eq_sSup_norm_sub`,
  `Papers.arxiv_2608_28971.exists_mem_norm_sub_eq_diam`,
  `Papers.arxiv_2608_28971.diam_pos_of_isPolytope`:
  set-to-set infimal norm distance and diameter characterizations.
- `Papers.arxiv_2608_28971.facialDistFrom`, `Papers.arxiv_2608_28971.facialDist`,
  `Papers.arxiv_2608_28971.facialDist_le_facialDistFrom`,
  `Papers.arxiv_2608_28971.facialDistFrom_pos`, `Papers.arxiv_2608_28971.facialDist_pos`,
  `Papers.arxiv_2608_28971.exists_strongDual_norm_one_affineSpan_sep`:
  facial distance from a face, polytope facial distance, positivity, and dual separation.
- `Papers.arxiv_2608_28971.mem_of_norm_sub_eq_setDist_affineSpan_min`,
  `Papers.arxiv_2608_28971.facialDistFrom_eq_setDist_affineSpan`,
  `Papers.arxiv_2608_28971.facialDistFrom_eq_sInf_setDist_affineSpan`,
  `Papers.arxiv_2608_28971.facialDist_eq_sInf_setDist_affineSpan`,
  `Papers.arxiv_2608_28971.isPolytope_Icc`, `Papers.arxiv_2608_28971.extremePoints_Icc`,
  `Papers.arxiv_2608_28971.diam_Icc`, `Papers.arxiv_2608_28971.facialDist_Icc`:
  attainment inside $G$ at affine-distance minimizers, equivalence of facial distance with the
  affine-span distance minimum, and exact evaluations on closed intervals $[a, b]$.

## Source correspondence

`arxiv.tex` (`arXiv:2608.28971v1`, formalized under standard Lean
axioms):
- Section 2 (, lines 104–126): `nonemptyFaces`, `vertexComp`, `setDist`,
  Definition 2.1 (`facialDistFrom`, `facialDist`, `facialDist_le_facialDistFrom`), and
  Definition 2.2 (`diam_eq_sSup_norm_sub`, `exists_mem_norm_sub_eq_diam`).
- Section 3, Lemma 3.3 (, lines 175–204) and dual separation (lines 263–266):
  `exists_strongDual_norm_one_affineSpan_sep`, `mem_of_norm_sub_eq_setDist_affineSpan_min`,
  `facialDistFrom_eq_setDist_affineSpan`, `facialDistFrom_eq_sInf_setDist_affineSpan`,
  `facialDist_eq_sInf_setDist_affineSpan`.
- Section 6, Example 6.3 (lines 529–539, interval factor $[-1, 1]$): `isPolytope_Icc`,
  `extremePoints_Icc`, `diam_Icc`, `facialDist_Icc`, `facialDist_Icc_neg_one_one`.

## Formalization Notes

None. For Definition 2.1 (`\Phi(F, \mathcal{C})`) and Lemma 3.3, the proper-face index set
$\{G \in \mathrm{faces}(F) : G \subsetneq \mathcal{C}\}$ is nonempty precisely when either
$F \subsetneq \mathcal{C}$ or $\mathcal{C}$ has at least two distinct points (`C.Nontrivial`),
ruling out the singleton case $F = \mathcal{C} = \{x_0\}$ where no proper nonempty face exists.
-/

public section

open Set Filter Topology

namespace Papers.arxiv_2608_28971

/-! ### Nonempty faces and vertex-complement polytopes -/

section FacesAndVertexComp

variable {E : Type*}

/-- The family of **nonempty faces** $\mathrm{faces}(\mathcal{C})$ of a subset $\mathcal{C}$ of a
real topological vector space. -/
@[expose] def nonemptyFaces [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (C : Set E) :
    Set (Set E) := {F : Set E | Convex.IsFace C F ∧ F.Nonempty}

theorem nonemptyFaces_def [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (C : Set E) :
    nonemptyFaces C = {F : Set E | Convex.IsFace C F ∧ F.Nonempty} := rfl
@[simp, grind =]
theorem mem_nonemptyFaces_iff [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {C F : Set E} :
    F ∈ nonemptyFaces C ↔ Convex.IsFace C F ∧ F.Nonempty := Iff.rfl
theorem self_mem_nonemptyFaces [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {C : Set E}
    (hC : C.Nonempty) : C ∈ nonemptyFaces C := ⟨Convex.isFace_self C, hC⟩
theorem subset_of_mem_nonemptyFaces [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {C F : Set E}
    (hF : F ∈ nonemptyFaces C) : F ⊆ C := hF.1.subset

/-- If `F` and `G` are nonempty faces of `C` with `G ⊆ F`, then `G` is a nonempty face of `F`. -/
theorem mem_nonemptyFaces_mono [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {C F G : Set E}
    (hF : F ∈ nonemptyFaces C) (hG : G ∈ nonemptyFaces C) (hGF : G ⊆ F) :
    G ∈ nonemptyFaces F := ⟨(Convex.isFace_iff.mp hG.1).mono hF.1.subset hGF, hG.2⟩

/-- Any set with a proper nonempty face is nontrivial. -/
theorem nontrivial_of_mem_nonemptyFaces_of_ssubset [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {C F : Set E} (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C) : C.Nontrivial := by
  obtain ⟨x, hxF⟩ := hF.2
  obtain ⟨y, hyC, hyF⟩ := Set.exists_of_ssubset hFC
  exact ⟨x, hFC.subset hxF, y, hyC, fun hxy ↦ hyF (hxy ▸ hxF)⟩

/-- A convex polytope in a real normed space has only finitely many nonempty faces. -/
theorem finite_nonemptyFaces [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : Convex.IsPolytope C) : (nonemptyFaces C).Finite := hC.finite_faces.subset fun _ h ↦ h.1

/-- For a convex polytope `C` and `F ∈ nonemptyFaces C`, `{G ∈ nonemptyFaces F | G ⊂ C}` is
finite. -/
theorem finite_properNonemptyFaces [NormedAddCommGroup E] [NormedSpace ℝ E] {C F : Set E}
    (hC : Convex.IsPolytope C) (hF : F ∈ nonemptyFaces C) :
    {G ∈ nonemptyFaces F | G ⊂ C}.Finite :=
  (finite_nonemptyFaces (hC.of_isFace hF.1)).subset fun _ h ↦ h.1

/-- Transitivity of `nonemptyFaces` on a convex polytope in finite dimensions. -/
theorem mem_nonemptyFaces_trans [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C F G : Set E} (hC : Convex.IsPolytope C) (hF : F ∈ nonemptyFaces C)
    (hG : G ∈ nonemptyFaces F) : G ∈ nonemptyFaces C := ⟨hF.1.trans hC hG.1, hG.2⟩

/-- Every extreme point `v` of a convex polytope `C` in finite dimensions defines a singleton
nonempty face `{v} ∈ nonemptyFaces C`. -/
theorem singleton_mem_nonemptyFaces_of_mem_extremePoints [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C : Set E} (hC : Convex.IsPolytope C) {v : E}
    (hv : v ∈ C.extremePoints ℝ) : ({v} : Set E) ∈ nonemptyFaces C :=
  ⟨(hC.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hv),
    singleton_nonempty v⟩

/-- For a convex polytope `C` and `F ∈ nonemptyFaces C`, `{G ∈ nonemptyFaces F | G ⊂ C}` is
nonempty whenever `F ⊂ C` or `C.Nontrivial`. -/
theorem properNonemptyFaces_nonempty [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C F : Set E} (hC : Convex.IsPolytope C) (hF : F ∈ nonemptyFaces C)
    (h : F ⊂ C ∨ C.Nontrivial) : {G ∈ nonemptyFaces F | G ⊂ C}.Nonempty := by
  rcases h with hFC | hCn
  · exact ⟨F, self_mem_nonemptyFaces hF.2, hFC⟩
  · have hFpoly : Convex.IsPolytope F := hC.of_isFace hF.1
    have hExtNe : (F.extremePoints ℝ).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hFeq := hFpoly.convexHull_extremePoints
      rw [hempty, convexHull_empty] at hFeq
      exact hF.2.ne_empty hFeq
    obtain ⟨v, hv⟩ := hExtNe
    obtain ⟨w, hwC, hwv⟩ := hCn.exists_ne v
    refine ⟨{v}, singleton_mem_nonemptyFaces_of_mem_extremePoints hFpoly hv, ?_⟩
    exact ssubset_iff_subset_not_subset.mpr ⟨singleton_subset_iff.mpr (hF.1.subset hv.1),
      fun hsub ↦ hwv (mem_singleton_iff.mp (hsub hwC))⟩

theorem properNonemptyFaces_nonempty_of_nontrivial [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C F : Set E} (hC : Convex.IsPolytope C) (hCn : C.Nontrivial)
    (hF : F ∈ nonemptyFaces C) : {G ∈ nonemptyFaces F | G ⊂ C}.Nonempty :=
  properNonemptyFaces_nonempty hC hF (Or.inr hCn)

/-- The **vertex-complement polytope** $\mathcal{C}[G] = \mathrm{conv}(\mathrm{vert}(\mathcal{C})
\setminus G)$, defined as the convex hull of the extreme points of `C` outside `G`. -/
@[expose] noncomputable def vertexComp [AddCommGroup E] [Module ℝ E] (C G : Set E) : Set E :=
  convexHull ℝ (C.extremePoints ℝ \ G)
theorem vertexComp_def [AddCommGroup E] [Module ℝ E] (C G : Set E) :
    vertexComp C G = convexHull ℝ (C.extremePoints ℝ \ G) := rfl
theorem convex_vertexComp [AddCommGroup E] [Module ℝ E] (C G : Set E) :
    Convex ℝ (vertexComp C G) := convex_convexHull ℝ _
theorem subset_vertexComp [AddCommGroup E] [Module ℝ E] {C G : Set E} :
    C.extremePoints ℝ \ G ⊆ vertexComp C G := subset_convexHull ℝ _
theorem vertexComp_subset [AddCommGroup E] [Module ℝ E] {C G : Set E} (hC : Convex ℝ C) :
    vertexComp C G ⊆ C := convexHull_min (Set.sdiff_subset.trans extremePoints_subset) hC
theorem vertexComp_anti [AddCommGroup E] [Module ℝ E] {C G₁ G₂ : Set E} (h : G₁ ⊆ G₂) :
    vertexComp C G₂ ⊆ vertexComp C G₁ := convexHull_mono (Set.sdiff_subset_sdiff_right h)

/-- If `C` is a convex polytope, `vertexComp C G` is also a convex polytope. -/
theorem isPolytope_vertexComp [AddCommGroup E] [Module ℝ E] {C : Set E}
    (hC : Convex.IsPolytope C) (G : Set E) : Convex.IsPolytope (vertexComp C G) := by
  classical
  have hfin : (C.extremePoints ℝ \ G).Finite := hC.extremePoints_finite.subset Set.sdiff_subset
  exact Convex.isPolytope_iff.mpr ⟨hfin.toFinset, by rw [hfin.coe_toFinset]; rfl⟩
theorem isCompact_vertexComp [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : Convex.IsPolytope C) (G : Set E) : IsCompact (vertexComp C G) :=
  (isPolytope_vertexComp hC G).isCompact
theorem isClosed_vertexComp [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : Convex.IsPolytope C) (G : Set E) : IsClosed (vertexComp C G) :=
  (isCompact_vertexComp hC G).isClosed

/-- If `C` is a convex polytope and `G` is a convex set not containing `C`, then `C` has at least
one extreme point outside `G`. -/
theorem extremePoints_diff_nonempty [NormedAddCommGroup E] [NormedSpace ℝ E] {C G : Set E}
    (hC : Convex.IsPolytope C) (hG : Convex ℝ G) (hnot : ¬ C ⊆ G) :
    (C.extremePoints ℝ \ G).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hsub : C.extremePoints ℝ ⊆ G := fun x hx ↦
    by_contra fun hxG ↦ Set.notMem_empty x (hempty ▸ ⟨hx, hxG⟩)
  exact hnot (hC.convexHull_extremePoints ▸ convexHull_min hsub hG)

theorem vertexComp_nonempty_of_not_subset [NormedAddCommGroup E] [NormedSpace ℝ E] {C G : Set E}
    (hC : Convex.IsPolytope C) (hG : Convex ℝ G) (hnot : ¬ C ⊆ G) :
    (vertexComp C G).Nonempty :=
  (extremePoints_diff_nonempty hC hG hnot).mono subset_vertexComp

/-- If `C` is a convex polytope and `G` is a proper face of `C`, `vertexComp C G` is nonempty. -/
theorem vertexComp_nonempty [NormedAddCommGroup E] [NormedSpace ℝ E] {C G : Set E}
    (hC : Convex.IsPolytope C) (hG : Convex.IsFace C G) (hGC : G ⊂ C) :
    (vertexComp C G).Nonempty :=
  vertexComp_nonempty_of_not_subset hC (hG.convex hC.convex) hGC.2

end FacesAndVertexComp

/-! ### Set-to-set distance and polytope diameter -/

section SetDistAndDiam

variable {E : Type*} [NormedAddCommGroup E]

private lemma bddBelow_image_norm_sub (A B : Set E) :
    BddBelow ((fun p : E × E ↦ ‖p.1 - p.2‖) '' (A ×ˢ B)) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _⟩

/-- The **set-to-set distance** $\mathrm{dist}(A, B) = \inf_{x \in A, y \in B} \|x - y\|$ between
two subsets of a normed group. -/
@[expose] noncomputable def setDist (A B : Set E) : ℝ :=
  sInf ((fun p : E × E ↦ ‖p.1 - p.2‖) '' (A ×ˢ B))
theorem setDist_def (A B : Set E) :
    setDist A B = sInf ((fun p : E × E ↦ ‖p.1 - p.2‖) '' (A ×ˢ B)) := rfl
theorem setDist_nonneg (A B : Set E) : 0 ≤ setDist A B :=
  Real.sInf_nonneg (by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _)
theorem setDist_comm (A B : Set E) : setDist A B = setDist B A := by
  rw [setDist_def, setDist_def]; congr 1; ext r; constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact ⟨(y, x), ⟨hy, hx⟩, by dsimp; exact norm_sub_rev y x⟩
  · rintro ⟨⟨y, x⟩, ⟨hy, hx⟩, rfl⟩; exact ⟨(x, y), ⟨hx, hy⟩, by dsimp; exact norm_sub_rev x y⟩
theorem setDist_le_norm_sub {A B : Set E} {x y : E} (hx : x ∈ A) (hy : y ∈ B) :
    setDist A B ≤ ‖x - y‖ :=
  csInf_le (bddBelow_image_norm_sub A B) ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- Greatest-lower-bound characterization of `setDist` for nonempty sets `A` and `B`. -/
theorem le_setDist_iff {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty) {c : ℝ} :
    c ≤ setDist A B ↔ ∀ x ∈ A, ∀ y ∈ B, c ≤ ‖x - y‖ := by
  rw [setDist_def, le_csInf_iff (bddBelow_image_norm_sub A B) ((hA.prod hB).image _)]
  refine ⟨fun h x hx y hy ↦ h ‖x - y‖ ⟨(x, y), ⟨hx, hy⟩, rfl⟩, ?_⟩
  rintro h _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact h x hx y hy

/-- Anti-monotonicity of `setDist` under set inclusion on nonempty sets. -/
theorem setDist_mono {A₁ A₂ B₁ B₂ : Set E} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂)
    (hA₁ : A₁.Nonempty) (hB₁ : B₁.Nonempty) : setDist A₂ B₂ ≤ setDist A₁ B₁ :=
  (le_setDist_iff hA₁ hB₁).mpr fun _ hx _ hy ↦ setDist_le_norm_sub (hA hx) (hB hy)
@[simp]
theorem setDist_singleton (x y : E) : setDist ({x} : Set E) ({y} : Set E) = ‖x - y‖ := by
  rw [setDist_def, singleton_prod_singleton, image_singleton, csInf_singleton]
theorem setDist_eq_zero_of_not_disjoint {A B : Set E} (h : ¬ Disjoint A B) : setDist A B = 0 := by
  obtain ⟨x, hxA, hxB⟩ := Set.not_disjoint_iff.mp h
  exact le_antisymm (by simpa using setDist_le_norm_sub hxA hxB) (setDist_nonneg A B)

/-- **Compact-compact attainment**: if `A` and `B` are nonempty compact sets, there exist `x ∈ A`
and `y ∈ B` with `‖x - y‖ = setDist A B`. -/
theorem exists_mem_norm_sub_eq_setDist_of_isCompact {A B : Set E}
    (hA : IsCompact A) (hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, ‖x - y‖ = setDist A B := by
  obtain ⟨⟨x, y⟩, ⟨hxA, hyB⟩, hmin⟩ := (hA.prod hB).exists_isMinOn (hAne.prod hBne)
    (continuous_fst.sub continuous_snd).norm.continuousOn
  refine ⟨x, hxA, y, hyB, le_antisymm ?_ (setDist_le_norm_sub hxA hyB)⟩
  exact (le_setDist_iff hAne hBne).mpr fun x' hx' y' hy' ↦ hmin (a := (x', y')) ⟨hx', hy'⟩

/-- **Closed-compact attainment**: in a finite-dimensional real normed space, if `A` is closed and
nonempty and `B` is compact and nonempty, then `setDist A B` is attained at some `x ∈ A` and
`y ∈ B`. -/
theorem exists_mem_norm_sub_eq_setDist_of_isClosed_isCompact [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A B : Set E} (hA : IsClosed A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBne : B.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, ‖x - y‖ = setDist A B := by
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀⟩ := hBne
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (0 : E) |>.mp hB.isBounded
  let r : ℝ := max ‖a₀‖ (‖a₀ - b₀‖ + max M 0)
  let A' : Set E := A ∩ Metric.closedBall 0 r
  have ha₀' : a₀ ∈ A' := ⟨ha₀, by simp [Metric.mem_closedBall, dist_zero_right, r]⟩
  have hA'comp : IsCompact A' := Metric.isCompact_of_isClosed_isBounded
    (hA.inter Metric.isClosed_closedBall)
    (Metric.isBounded_closedBall.subset Set.inter_subset_right)
  obtain ⟨x, hxA', y, hyB, hxy⟩ :=
    exists_mem_norm_sub_eq_setDist_of_isCompact hA'comp ⟨a₀, ha₀'⟩ hB ⟨b₀, hb₀⟩
  refine ⟨x, hxA'.1, y, hyB, le_antisymm ?_ (setDist_le_norm_sub hxA'.1 hyB)⟩
  refine (le_setDist_iff ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩).mpr fun x' hx' y' hy' ↦ ?_
  by_cases hball : x' ∈ Metric.closedBall (0 : E) r
  · exact hxy ▸ setDist_le_norm_sub ⟨hx', hball⟩ hy'
  · have hxr : r < ‖x'‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hball
    have hy'M : ‖y'‖ ≤ max M 0 :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hM hy' : ‖y'‖ ≤ M).trans
        (le_max_left M 0)
    have hxy_le : ‖x - y‖ ≤ ‖a₀ - b₀‖ := hxy ▸ setDist_le_norm_sub ha₀' hb₀
    have htri : ‖x'‖ - ‖y'‖ ≤ ‖x' - y'‖ := norm_sub_norm_le x' y'
    linarith [le_max_right ‖a₀‖ (‖a₀ - b₀‖ + max M 0)]

/-- In a finite-dimensional real normed space, for closed nonempty `A` and compact nonempty `B`,
`0 < setDist A B` holds if and only if `Disjoint A B`. -/
theorem setDist_pos_iff_disjoint [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A B : Set E}
    (hA : IsClosed A) (hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty) :
    0 < setDist A B ↔ Disjoint A B := by
  refine ⟨fun hpos ↦ by_contra fun hnd ↦ by linarith [setDist_eq_zero_of_not_disjoint hnd],
    fun hdisj ↦ ?_⟩
  obtain ⟨x, hxA, y, hyB, hxy⟩ :=
    exists_mem_norm_sub_eq_setDist_of_isClosed_isCompact hA hAne hB hBne
  rw [← hxy, norm_sub_pos_iff]
  exact fun heq ↦ Set.disjoint_left.mp hdisj hxA (heq ▸ hyB)

/-- For any nonempty bounded set `C`, `Metric.diam C` equals the supremum of `‖x - y‖` over
`(x, y) ∈ C ×ˢ C`. -/
theorem diam_eq_sSup_norm_sub {C : Set E} (hCne : C.Nonempty) (hCbd : Bornology.IsBounded C) :
    Metric.diam C = sSup ((fun p : E × E ↦ ‖p.1 - p.2‖) '' (C ×ˢ C)) := by
  have hbdd : BddAbove ((fun p : E × E ↦ ‖p.1 - p.2‖) '' (C ×ˢ C)) :=
    ⟨Metric.diam C, by rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; simpa [dist_eq_norm] using
      Metric.dist_le_diam_of_mem hCbd hx hy⟩
  refine le_antisymm (Metric.diam_le_of_forall_dist_le_of_nonempty hCne fun x hx y hy ↦
    dist_eq_norm x y ▸ le_csSup hbdd ⟨(x, y), ⟨hx, hy⟩, rfl⟩)
    (csSup_le ((hCne.prod hCne).image _) ?_)
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hCbd hx hy

/-- **Diameter attainment**: for any nonempty compact set `C`, there exist `x ∈ C` and `y ∈ C`
with `‖x - y‖ = Metric.diam C`. -/
theorem exists_mem_norm_sub_eq_diam {C : Set E} (hC : IsCompact C) (hCne : C.Nonempty) :
    ∃ x ∈ C, ∃ y ∈ C, ‖x - y‖ = Metric.diam C := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmax⟩ := (hC.prod hC).exists_isMaxOn (hCne.prod hCne)
    (continuous_fst.sub continuous_snd).norm.continuousOn
  refine ⟨x, hx, y, hy, le_antisymm
    (by simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hC.isBounded hx hy) ?_⟩
  exact Metric.diam_le_of_forall_dist_le_of_nonempty hCne fun x' hx' y' hy' ↦
    dist_eq_norm x' y' ▸ hmax (a := (x', y')) ⟨hx', hy'⟩

/-- Every nontrivial convex polytope in a real normed space has strictly positive diameter. -/
theorem diam_pos_of_isPolytope [NormedSpace ℝ E] {C : Set E} (hC : Convex.IsPolytope C)
    (hCn : C.Nontrivial) : 0 < Metric.diam C :=
  Metric.diam_pos hCn hC.isCompact.isBounded

end SetDistAndDiam

/-! ### Facial distance and Hahn–Banach separation -/

section FacialDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma bddBelow_facialDistFrom_image (F C : Set E) :
    BddBelow ((fun G : Set E ↦ setDist G (vertexComp C G)) '' {G ∈ nonemptyFaces F | G ⊂ C}) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact setDist_nonneg _ _⟩

/-- The **facial distance from a face** $F$ of $\mathcal{C}$,
$\Phi(F, \mathcal{C}) = \inf \{ \mathrm{dist}(G, \mathcal{C}[G]) \mid G \in \mathrm{faces}(F),\;
G \subsetneq \mathcal{C} \}$. -/
@[expose] noncomputable def facialDistFrom (F C : Set E) : ℝ :=
  sInf ((fun G : Set E ↦ setDist G (vertexComp C G)) '' {G ∈ nonemptyFaces F | G ⊂ C})

theorem facialDistFrom_def (F C : Set E) :
    facialDistFrom F C =
      sInf ((fun G : Set E ↦ setDist G (vertexComp C G)) '' {G ∈ nonemptyFaces F | G ⊂ C}) := rfl

/-- The **facial distance** (pyramidal width) $\Phi(\mathcal{C}) = \Phi(\mathcal{C}, \mathcal{C})$
of a polytope $\mathcal{C}$. -/
@[expose] noncomputable def facialDist (C : Set E) : ℝ := facialDistFrom C C

theorem facialDist_def (C : Set E) : facialDist C = facialDistFrom C C := rfl

theorem facialDistFrom_nonneg (F C : Set E) : 0 ≤ facialDistFrom F C :=
  Real.sInf_nonneg (by rintro _ ⟨_, -, rfl⟩; exact setDist_nonneg _ _)

theorem facialDist_nonneg (C : Set E) : 0 ≤ facialDist C := facialDistFrom_nonneg C C

theorem facialDistFrom_le_setDist {F C G : Set E} (hGF : G ∈ nonemptyFaces F) (hGC : G ⊂ C) :
    facialDistFrom F C ≤ setDist G (vertexComp C G) :=
  csInf_le (bddBelow_facialDistFrom_image F C) ⟨G, ⟨hGF, hGC⟩, rfl⟩

theorem facialDist_le_setDist {C G : Set E} (hGC : G ∈ nonemptyFaces C) (hss : G ⊂ C) :
    facialDist C ≤ setDist G (vertexComp C G) := facialDistFrom_le_setDist hGC hss

/-- Greatest-lower-bound characterization of `facialDistFrom F C` when `{G ∈ nonemptyFaces F |
G ⊂ C}` is nonempty. -/
theorem le_facialDistFrom_iff {F C : Set E}
    (hne : {G ∈ nonemptyFaces F | G ⊂ C}.Nonempty) {c : ℝ} :
    c ≤ facialDistFrom F C ↔
      ∀ G ∈ nonemptyFaces F, G ⊂ C → c ≤ setDist G (vertexComp C G) := by
  rw [facialDistFrom_def, le_csInf_iff (bddBelow_facialDistFrom_image F C) (hne.image _)]
  refine ⟨fun h G hGF hGC ↦ h _ ⟨G, ⟨hGF, hGC⟩, rfl⟩, ?_⟩
  rintro h _ ⟨G, ⟨hGF, hGC⟩, rfl⟩; exact h G hGF hGC

/-- For any nonempty face `G` of a subset `C`, `affineSpan ℝ G` is disjoint from
`vertexComp C G`. -/
theorem disjoint_affineSpan_vertexComp {C G : Set E} (hG : G ∈ nonemptyFaces C) :
    Disjoint (affineSpan ℝ G : Set E) (vertexComp C G) := by
  obtain ⟨l, hl⟩ := Convex.isFace_iff.mp hG.1 hG.2
  obtain ⟨g₀, hg₀⟩ := hG.2
  have hg₀_max : g₀ ∈ C ∧ ∀ y ∈ C, l y ≤ l g₀ := by rwa [hl] at hg₀
  have hl_eq_on : ∀ x ∈ G, l x = l g₀ := fun x hx ↦ by
    have hx_max : x ∈ C ∧ ∀ y ∈ C, l y ≤ l x := by rwa [hl] at hx
    exact le_antisymm (hg₀_max.2 x hx_max.1) (hx_max.2 g₀ hg₀_max.1)
  have hl_aff : ∀ x ∈ affineSpan ℝ G, l x = l g₀ := fun x hx ↦
    AffineMap.eqOn_affineSpan (f := l.toLinearMap.toAffineMap)
      (g := AffineMap.const ℝ E (l g₀)) hl_eq_on hx
  have hl_vc : vertexComp C G ⊆ {y : E | l y < l g₀} := by
    refine convexHull_min (fun v hv ↦ ?_) ((convex_Iio (l g₀)).linear_preimage l.toLinearMap)
    have hvC : v ∈ C := extremePoints_subset hv.1
    refine lt_of_le_of_ne (hg₀_max.2 v hvC) fun heq ↦ hv.2 ?_
    rw [hl]; exact ⟨hvC, fun y hyC ↦ heq ▸ hg₀_max.2 y hyC⟩
  exact Set.disjoint_left.mpr fun x hxA hxV ↦ (hl_vc hxV).ne (hl_aff x hxA)

/-- For a proper nonempty face `G` of a polytope `C`, the distance from `affineSpan ℝ G` to
`vertexComp C G` is at most `setDist G (vertexComp C G)`. -/
theorem setDist_affineSpan_le_setDist {C G : Set E} (hC : Convex.IsPolytope C)
    (hG : G ∈ nonemptyFaces C) (hGC : G ⊂ C) :
    setDist (affineSpan ℝ G : Set E) (vertexComp C G) ≤ setDist G (vertexComp C G) :=
  setDist_mono (subset_affineSpan ℝ G) Subset.rfl hG.2 (vertexComp_nonempty hC hG.1 hGC)

section FiniteDimFacial

variable [FiniteDimensional ℝ E]

theorem le_facialDistFrom_iff_of_isPolytope {C F : Set E} (hC : Convex.IsPolytope C)
    (hF : F ∈ nonemptyFaces C) (h : F ⊂ C ∨ C.Nontrivial) {c : ℝ} :
    c ≤ facialDistFrom F C ↔
      ∀ G ∈ nonemptyFaces F, G ⊂ C → c ≤ setDist G (vertexComp C G) :=
  le_facialDistFrom_iff (properNonemptyFaces_nonempty hC hF h)

theorem le_facialDist_iff {C : Set E} (hC : Convex.IsPolytope C) (hCn : C.Nontrivial) {c : ℝ} :
    c ≤ facialDist C ↔ ∀ G ∈ nonemptyFaces C, G ⊂ C → c ≤ setDist G (vertexComp C G) :=
  le_facialDistFrom_iff_of_isPolytope hC (self_mem_nonemptyFaces hCn.nonempty) (Or.inr hCn)

/-- **Attainment of `facialDistFrom`**: for a polytope `C` and `F ∈ nonemptyFaces C` with
`F ⊂ C ∨ C.Nontrivial`, there exists `G ∈ nonemptyFaces F` with `G ⊂ C` attaining
`setDist G (vertexComp C G) = facialDistFrom F C`. -/
theorem exists_mem_properNonemptyFaces_eq_facialDistFrom {C F : Set E}
    (hC : Convex.IsPolytope C) (hF : F ∈ nonemptyFaces C) (h : F ⊂ C ∨ C.Nontrivial) :
    ∃ G ∈ nonemptyFaces F, G ⊂ C ∧ setDist G (vertexComp C G) = facialDistFrom F C := by
  have hfin := (finite_properNonemptyFaces hC hF).image (fun G ↦ setDist G (vertexComp C G))
  have hne := (properNonemptyFaces_nonempty hC hF h).image (fun G ↦ setDist G (vertexComp C G))
  obtain ⟨G, ⟨hGF, hGC⟩, hGeq⟩ := hfin.isClosed.csInf_mem hne (bddBelow_facialDistFrom_image F C)
  exact ⟨G, hGF, hGC, hGeq⟩

/-- **Attainment of `facialDist`**: for a nontrivial polytope `C`, there exists a proper nonempty
face `G` of `C` with `setDist G (vertexComp C G) = facialDist C`. -/
theorem exists_mem_properNonemptyFaces_eq_facialDist {C : Set E}
    (hC : Convex.IsPolytope C) (hCn : C.Nontrivial) :
    ∃ G ∈ nonemptyFaces C, G ⊂ C ∧ setDist G (vertexComp C G) = facialDist C :=
  exists_mem_properNonemptyFaces_eq_facialDistFrom hC (self_mem_nonemptyFaces hCn.nonempty)
    (Or.inr hCn)

/-- Monotonicity of facial distance across faces: for any nontrivial polytope `C` and
`F ∈ nonemptyFaces C`, `facialDist C ≤ facialDistFrom F C`. -/
theorem facialDist_le_facialDistFrom {C F : Set E} (hC : Convex.IsPolytope C)
    (hCn : C.Nontrivial) (hF : F ∈ nonemptyFaces C) :
    facialDist C ≤ facialDistFrom F C :=
  (le_facialDistFrom_iff_of_isPolytope hC hF (Or.inr hCn)).mpr fun _ hGF hGC ↦
    facialDist_le_setDist (mem_nonemptyFaces_trans hC hF hGF) hGC

/-- Strict positivity of `setDist (affineSpan ℝ G) (vertexComp C G)` for any proper nonempty face
`G` of a polytope `C` in finite dimensions. -/
theorem setDist_affineSpan_vertexComp_pos {C G : Set E} (hC : Convex.IsPolytope C)
    (hG : G ∈ nonemptyFaces C) (hGC : G ⊂ C) :
    0 < setDist (affineSpan ℝ G : Set E) (vertexComp C G) :=
  (setDist_pos_iff_disjoint (AffineSubspace.isClosed_of_finiteDimensional (s := affineSpan ℝ G))
    (hG.2.mono (subset_affineSpan ℝ G)) (isCompact_vertexComp hC G)
    (vertexComp_nonempty hC hG.1 hGC)).mpr (disjoint_affineSpan_vertexComp hG)

/-- Strict positivity of `setDist G (vertexComp C G)` for any proper nonempty face `G` of a
polytope `C` in finite dimensions. -/
theorem setDist_vertexComp_pos {C G : Set E} (hC : Convex.IsPolytope C)
    (hG : G ∈ nonemptyFaces C) (hGC : G ⊂ C) :
    0 < setDist G (vertexComp C G) :=
  (setDist_affineSpan_vertexComp_pos hC hG hGC).trans_le (setDist_affineSpan_le_setDist hC hG hGC)

/-- Strict positivity of `facialDistFrom F C` for a polytope `C` and `F ∈ nonemptyFaces C` with
`F ⊂ C ∨ C.Nontrivial`. -/
theorem facialDistFrom_pos {C F : Set E} (hC : Convex.IsPolytope C) (hF : F ∈ nonemptyFaces C)
    (h : F ⊂ C ∨ C.Nontrivial) : 0 < facialDistFrom F C := by
  obtain ⟨G, hGF, hGC, hGeq⟩ := exists_mem_properNonemptyFaces_eq_facialDistFrom hC hF h
  exact hGeq ▸ setDist_vertexComp_pos hC (mem_nonemptyFaces_trans hC hF hGF) hGC

/-- Strict positivity of `facialDist C` for any nontrivial polytope `C` in finite dimensions. -/
theorem facialDist_pos {C : Set E} (hC : Convex.IsPolytope C) (hCn : C.Nontrivial) :
    0 < facialDist C :=
  facialDistFrom_pos hC (self_mem_nonemptyFaces hCn.nonempty) (Or.inr hCn)

/-- **Hahn–Banach affine-distance separation**: for any proper nonempty face `G` of a polytope `C`
in finite dimensions, there exists a unit-norm functional `a : StrongDual ℝ E` (`‖a‖ = 1`)
vanishing on `vectorSpan ℝ G` (hence constant on `affineSpan ℝ G`) such that
`setDist (affineSpan ℝ G) (vertexComp C G) ≤ a (y - x)` for all `x ∈ affineSpan ℝ G` and
`y ∈ vertexComp C G`. -/
theorem exists_strongDual_norm_one_affineSpan_sep {C G : Set E} (hC : Convex.IsPolytope C)
    (hG : G ∈ nonemptyFaces C) (hGC : G ⊂ C) :
    ∃ a : StrongDual ℝ E, ‖a‖ = 1 ∧
      (∀ v ∈ vectorSpan ℝ G, a v = 0) ∧
      (∀ x₁ ∈ affineSpan ℝ G, ∀ x₂ ∈ affineSpan ℝ G, a x₁ = a x₂) ∧
      ∀ x ∈ affineSpan ℝ G, ∀ y ∈ vertexComp C G,
        setDist (affineSpan ℝ G : Set E) (vertexComp C G) ≤ a (y - x) := by
  let δ : ℝ := setDist (affineSpan ℝ G : Set E) (vertexComp C G)
  have hδ : 0 < δ := setDist_affineSpan_vertexComp_pos hC hG hGC
  obtain ⟨x₀, hx₀G⟩ := hG.2
  have hx₀A : x₀ ∈ affineSpan ℝ G := subset_affineSpan ℝ G hx₀G
  obtain ⟨y₀, hy₀V⟩ := vertexComp_nonempty hC hG.1 hGC
  let V : Submodule ℝ E := vectorSpan ℝ G
  let K : Set E := {z : E | ∃ y ∈ vertexComp C G, ∃ v ∈ V, z = y - x₀ + v}
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨y₁, hy₁, v₁, hv₁, rfl⟩ _ ⟨y₂, hy₂, v₂, hv₂, rfl⟩ c₁ c₂ hc₁ hc₂ hsum
    refine ⟨c₁ • y₁ + c₂ • y₂, convex_vertexComp C G hy₁ hy₂ hc₁ hc₂ hsum,
      c₁ • v₁ + c₂ • v₂, V.add_mem (V.smul_mem c₁ hv₁) (V.smul_mem c₂ hv₂), ?_⟩
    have hx₀_comb : c₁ • x₀ + c₂ • x₀ = x₀ := by rw [← add_smul, hsum, one_smul]
    calc c₁ • (y₁ - x₀ + v₁) + c₂ • (y₂ - x₀ + v₂)
        = (c₁ • y₁ + c₂ • y₂) - (c₁ • x₀ + c₂ • x₀) + (c₁ • v₁ + c₂ • v₂) := by
          simp only [smul_add, smul_sub]; abel
      _ = (c₁ • y₁ + c₂ • y₂) - x₀ + (c₁ • v₁ + c₂ • v₂) := by rw [hx₀_comb]
  have hdisj : Disjoint (Metric.ball (0 : E) δ) K := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hzB ⟨y, hyV, v, hvV, rfl⟩
    have hnorm : ‖y - (x₀ - v)‖ < δ := by
      rw [show y - (x₀ - v) = y - x₀ + v by abel]
      simpa [Metric.mem_ball, dist_zero_right] using hzB
    have hx_mem : x₀ - v ∈ affineSpan ℝ G := by
      rw [sub_eq_neg_add, ← vadd_eq_add]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (direction_affineSpan ℝ G ▸ V.neg_mem hvV) hx₀A
    have hle : δ ≤ ‖(x₀ - v) - y‖ := setDist_le_norm_sub hx_mem hyV
    rw [norm_sub_rev] at hle; linarith
  obtain ⟨f, u, hf_ball, hf_K⟩ :=
    geometric_hahn_banach_open (convex_ball 0 δ) Metric.isOpen_ball hK_conv hdisj
  have hu_pos : 0 < u := by simpa using hf_ball 0 (Metric.mem_ball_self hδ)
  have hz₀K : y₀ - x₀ ∈ K := ⟨y₀, hy₀V, 0, V.zero_mem, by simp⟩
  have hf_ne : f ≠ 0 := by
    rintro rfl
    have := hf_K (y₀ - x₀) hz₀K
    simp only [zero_apply] at this; linarith
  have hfnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  have hfnorm_le : ‖f‖ ≤ u / δ := by
    refine f.opNorm_le_bound (div_nonneg hu_pos.le hδ.le) fun w ↦ ?_
    by_cases hfw0 : f w = 0
    · simp only [hfw0, norm_zero]
      exact mul_nonneg (div_nonneg hu_pos.le hδ.le) (norm_nonneg w)
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ hfw0 (by simp [h0])
      rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hδ]
      by_contra hgt; push Not at hgt
      let A : ℝ := |f w| * δ / ‖w‖
      have hA_gt : u < A := by dsimp [A]; rwa [lt_div_iff₀ hw_pos]
      let t : ℝ := (u + A) / (2 * A)
      have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
      have ht_lt1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      let s : ℝ := if 0 ≤ f w then 1 else -1
      have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
      have hs_fw : s * f w = |f w| := by
        dsimp [s]; split_ifs with hsign
        · rw [one_mul, abs_of_nonneg hsign]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hsign)]
      let wt : E := (t * δ / ‖w‖) • (s • w)
      have hwt_ball : wt ∈ Metric.ball (0 : E) δ := by
        rw [Metric.mem_ball, dist_zero_right]; dsimp [wt]
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg (mul_nonneg ht_pos.le hδ.le)
          hw_pos.le), Real.norm_eq_abs, hs_abs, one_mul, div_mul_cancel₀ _ hw_pos.ne']
        nlinarith
      have hwt_lt : f wt < u := hf_ball wt hwt_ball
      have hwt_val : f wt = (u + A) / 2 := by
        dsimp [wt]; rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hs_fw]
        have hA_ne : A ≠ 0 := by linarith
        calc (t * δ / ‖w‖) * |f w| = t * A := by dsimp [A]; ring
          _ = (u + A) / 2 := by dsimp [t]; field_simp
      linarith
  have hf_vanish : ∀ v ∈ V, f v = 0 := fun v hv ↦ by
    by_contra hfv
    let c : ℝ := (f (y₀ - x₀) - u + 1) / f v
    have hcK : y₀ - x₀ + (-(c • v)) ∈ K := ⟨y₀, hy₀V, -(c • v), V.neg_mem (V.smul_mem c hv), rfl⟩
    have hle := hf_K _ hcK
    rw [map_add, map_neg, map_smul, smul_eq_mul] at hle
    have hcancel : c * f v = f (y₀ - x₀) - u + 1 := div_mul_cancel₀ _ hfv
    linarith
  let a : StrongDual ℝ E := ‖f‖⁻¹ • f
  have ha_vec : ∀ v ∈ V, a v = 0 := fun v hv ↦ by simp [a, hf_vanish v hv]
  refine ⟨a, ?_, ha_vec, ?_, ?_⟩
  · dsimp [a]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfnorm_pos.le),
      inv_mul_cancel₀ hfnorm_pos.ne']
  · intro x₁ hx₁ x₂ hx₂
    have hdiff : x₁ - x₂ ∈ V := by
      simpa [V, vsub_eq_sub] using
        (direction_affineSpan ℝ G ▸ AffineSubspace.vsub_mem_direction hx₁ hx₂)
    have h0 := ha_vec (x₁ - x₂) hdiff
    rwa [map_sub, sub_eq_zero] at h0
  · intro x hxA y hyV
    have hx_diff : x₀ - x ∈ V := by
      simpa [V, vsub_eq_sub] using
        (direction_affineSpan ℝ G ▸ AffineSubspace.vsub_mem_direction hx₀A hxA)
    have hyxK : y - x ∈ K := ⟨y, hyV, x₀ - x, hx_diff, by abel⟩
    have hu_le : u ≤ f (y - x) := hf_K (y - x) hyxK
    have hδ_le : δ ≤ ‖f‖⁻¹ * u :=
      (le_inv_mul_iff₀ hfnorm_pos).mpr ((le_div_iff₀ hδ).mp hfnorm_le)
    calc δ ≤ ‖f‖⁻¹ * u := hδ_le
      _ ≤ ‖f‖⁻¹ * f (y - x) := mul_le_mul_of_nonneg_left hu_le (inv_nonneg.mpr hfnorm_pos.le)
      _ = a (y - x) := by simp [a]

end FiniteDimFacial

end FacialDistance

/-! ### Affine-span characterization of facial distance and interval benchmark -/

section AffineSpanMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma isFace_active_affine {M : Set E} (g : E →ᴬ[ℝ] ℝ) (hM : ∀ y ∈ M, g y ≤ 0) :
    Convex.IsFace M {y ∈ M | g y = 0} := by
  rw [Convex.isFace_iff]
  rintro ⟨x₀, hx₀M, hx₀eq⟩; refine ⟨g.contLinear, ?_⟩
  have hval (z : E) : g z = g.contLinear z + g 0 := by
    have h := g.contLinear_apply_vsub z 0; simp only [vsub_eq_sub, sub_zero] at h; linarith
  ext y
  exact and_congr_right fun hyM ↦
    ⟨fun hgy z hzM ↦ by have hz := hM z hzM; rw [hval z] at hz; rw [hval y] at hgy; linarith,
     fun hmax ↦ by
       have hy := hM y hyM; have hx₀ := hmax x₀ hx₀M
       rw [hval x₀] at hx₀eq; rw [hval y] at *; linarith⟩

/-- If `G ∈ nonemptyFaces F` (`G ⊂ C`) minimizes `setDist (affineSpan ℝ G') (vertexComp C G')`
over all `G' ∈ nonemptyFaces F` with `G' ⊂ C`, then every `p ∈ affineSpan ℝ G` attaining
`‖p - q‖ = setDist (affineSpan ℝ G) (vertexComp C G)` for some `q ∈ vertexComp C G` satisfies
`p ∈ G`. -/
theorem mem_of_norm_sub_eq_setDist_affineSpan_min {C F G : Set E}
    (hC : Convex.IsPolytope C) (hF : F ∈ nonemptyFaces C)
    (hG : G ∈ nonemptyFaces F) (hGC : G ⊂ C)
    (hGmin : ∀ G' ∈ nonemptyFaces F, G' ⊂ C →
      setDist (affineSpan ℝ G : Set E) (vertexComp C G) ≤
        setDist (affineSpan ℝ G' : Set E) (vertexComp C G'))
    {p q : E} (hp : p ∈ affineSpan ℝ G) (hq : q ∈ vertexComp C G)
    (hpq : ‖p - q‖ = setDist (affineSpan ℝ G : Set E) (vertexComp C G)) :
    p ∈ G := by
  classical
  by_contra hpG
  have hGC_face : G ∈ nonemptyFaces C := mem_nonemptyFaces_trans hC hF hG
  have hGpoly : Convex.IsPolytope G := hC.of_isFace hGC_face.1
  have hGcp : Convex.IsCompactPolyhedron G :=
    Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hG.2, hGpoly⟩
  obtain ⟨n, g, hGeq⟩ := TauCeti.isConvexPolyhedron_iff.mp hGcp.isConvexPolyhedron
  let I : Finset (Fin n) := Finset.univ.filter (fun j ↦ ∃ x ∈ G, g j x < 0)
  have hG_I : G = {x | x ∈ affineSpan ℝ G ∧ ∀ j ∈ I, g j x ≤ 0} := by
    ext x; simp only [mem_ofPred_eq]
    refine ⟨fun hxG ↦ ⟨subset_affineSpan ℝ G hxG, fun j _ ↦ by rw [hGeq] at hxG; exact hxG j⟩,
      fun ⟨hxA, hI⟩ ↦ ?_⟩
    rw [hGeq]; intro j
    exact if hj : j ∈ I then hI j hj else le_of_eq (AffineMap.eqOn_affineSpan
      (f := (g j).toAffineMap) (g := (0 : E →ᵃ[ℝ] ℝ)) (fun w hw ↦
        le_antisymm (by rw [hGeq] at hw; exact hw j) (not_lt.mp fun hlt ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, w, hw, hlt⟩))) hxA)
  let valid := I.powerset.filter (fun J ↦ G = {x | x ∈ affineSpan ℝ G ∧ ∀ j ∈ J, g j x ≤ 0})
  obtain ⟨J, hJvalid, hJmin⟩ := Finset.exists_min_image valid Finset.card
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self I, hG_I⟩⟩
  have hJI : J ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hJvalid).1
  have hGJ : G = {x | x ∈ affineSpan ℝ G ∧ ∀ j ∈ J, g j x ≤ 0} := (Finset.mem_filter.mp hJvalid).2
  have hnot_le : ¬ ∀ j ∈ J, g j p ≤ 0 := fun hall ↦ hpG (by rw [hGJ]; exact ⟨hp, hall⟩)
  push Not at hnot_le; obtain ⟨j₀, hj₀J, hgp_pos⟩ := hnot_le
  have hz_ex : ∃ z ∈ affineSpan ℝ G, (∀ j ∈ J.erase j₀, g j z ≤ 0) ∧ 0 < g j₀ z := by
    by_contra hall; push Not at hall
    have hv : J.erase j₀ ∈ valid := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset j₀ J).trans hJI),
       Subset.antisymm
        (fun x hx ↦ by rw [hGJ] at hx; exact ⟨hx.1, fun j hj ↦
          hx.2 j (Finset.mem_of_mem_erase hj)⟩)
        (fun x ⟨hxA, hxJ⟩ ↦ by rw [hGJ]; exact ⟨hxA, fun j hj ↦
          if h : j = j₀ then h ▸ hall x hxA hxJ else hxJ j (Finset.mem_erase.mpr ⟨h, hj⟩)⟩)⟩
    have := hJmin (J.erase j₀) hv; have := Finset.card_erase_lt_of_mem hj₀J; omega
  obtain ⟨p₀, hp₀int⟩ := hG.2.intrinsicInterior hGpoly.convex
  have hp₀G : p₀ ∈ G := intrinsicInterior_subset hp₀int
  have hp₀_lt : ∀ j ∈ J, g j p₀ < 0 := fun j hj ↦
    ((TauCeti.mem_intrinsicInterior_iff_forall_lt g hGeq).mp hp₀int).2 j
      (Finset.mem_filter.mp (hJI hj)).2
  obtain ⟨z, hzA, hzerase, hgj₀z_pos⟩ := hz_ex
  let G' : Set E := {x ∈ G | g j₀ x = 0}
  have ht_den : 0 < g j₀ z - g j₀ p₀ := by linarith [hp₀_lt j₀ hj₀J]
  let t : ℝ := (-g j₀ p₀) / (g j₀ z - g j₀ p₀)
  let y : E := AffineMap.lineMap p₀ z t
  have ht_pos : 0 < t := div_pos (by linarith [hp₀_lt j₀ hj₀J]) ht_den
  have ht_lt1 : t < 1 := (div_lt_one ht_den).mpr (by linarith)
  have hyA : y ∈ affineSpan ℝ G := AffineMap.lineMap_mem t (subset_affineSpan ℝ G hp₀G) hzA
  have hgy (j : Fin n) : g j y = (1 - t) * g j p₀ + t * g j z := by
    change (g j).toAffineMap (AffineMap.lineMap p₀ z t) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]; rfl
  have hgy₀ : g j₀ y = 0 := by rw [hgy j₀]; dsimp [t]; field_simp; ring
  have hgy_erase : ∀ j ∈ J.erase j₀, g j y < 0 := fun j hj ↦ by
    rw [hgy j]
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht_lt1) (hp₀_lt j (Finset.mem_of_mem_erase hj)),
      mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hzerase j hj)]
  have hyG : y ∈ G := by
    rw [hGJ]
    exact ⟨hyA, fun j hj ↦ if h : j = j₀ then h ▸ hgy₀.le
      else (hgy_erase j (Finset.mem_erase.mpr ⟨h, hj⟩)).le⟩
  have hyG' : y ∈ G' := ⟨hyG, hgy₀⟩
  have hhyp_sub : ∀ x ∈ affineSpan ℝ G, g j₀ x = 0 → x ∈ affineSpan ℝ G' := fun x hxA hgx0 ↦ by
    let w : E := x - y
    have hw_dir : w ∈ (affineSpan ℝ G).direction := by
      simpa [w, vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxA hyA
    have hgw0 : (g j₀).contLinear w = 0 := by
      have hdiff := (g j₀).contLinear_apply_vsub x y
      simp only [vsub_eq_sub, hgx0, hgy₀, sub_self] at hdiff; exact hdiff
    have hev_lt : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ∀ j ∈ J.erase j₀, g j (y + ε • w) < 0 :=
      (Filter.eventually_all_finset (J.erase j₀)).mpr fun j hj ↦
        (((g j).continuous.comp (continuous_const.add
          (continuous_id.smul continuous_const))).continuousAt (x := (0 : ℝ))).eventually_lt
          continuousAt_const (by change g j (y + (0 : ℝ) • w) < 0; rw [zero_smul, add_zero]
                                 exact hgy_erase j hj)
    obtain ⟨ε, hε_pos, hε_lt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      (hev_lt.filter_mono nhdsWithin_le_nhds)).exists
    have hε_pos' : 0 < ε := mem_Ioi.mp hε_pos
    have hye_A : y + ε • w ∈ affineSpan ℝ G := by
      rw [add_comm, ← vadd_eq_add]
      exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ ε hw_dir) hyA
    have hye_eq : g j₀ (y + ε • w) = 0 := by
      have hdiff := (g j₀).contLinear_apply_vsub (y + ε • w) y
      simp only [vsub_eq_sub, add_sub_cancel_left, map_smul, hgw0, smul_zero, hgy₀,
        sub_zero] at hdiff
      exact hdiff.symm
    have hye_G' : y + ε • w ∈ G' := ⟨by
      rw [hGJ]; exact ⟨hye_A, fun j hj ↦ if h : j = j₀ then h ▸ hye_eq.le
        else (hε_lt j (Finset.mem_erase.mpr ⟨h, hj⟩)).le⟩, hye_eq⟩
    have hw_G' : w ∈ (affineSpan ℝ G').direction := by
      have hεw : ε • w ∈ (affineSpan ℝ G').direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ G' hye_G') (subset_affineSpan ℝ G' hyG')
      simpa [inv_smul_smul₀ hε_pos'.ne'] using (affineSpan ℝ G').direction.smul_mem ε⁻¹ hεw
    simpa [w, vadd_eq_add, sub_add_cancel] using
      AffineSubspace.vadd_mem_of_mem_direction hw_G' (subset_affineSpan ℝ G' hyG')
  have hv_ex : ∃ v ∈ G.extremePoints ℝ, g j₀ v < 0 := by
    by_contra hall; push Not at hall
    have hv_zero : G.extremePoints ℝ ⊆ {x : E | g j₀ x = 0} := fun v hv ↦
      le_antisymm (by have hvG := extremePoints_subset hv; rw [hGeq] at hvG; exact hvG j₀)
        (hall v hv)
    have hconv_zero : Convex ℝ {x : E | g j₀ x = 0} := by
      intro x₁ hx₁ x₂ hx₂ a b _ _ hab
      change (g j₀).toAffineMap (a • x₁ + b • x₂) = 0
      have ha : a = 1 - b := by linarith
      rw [ha, ← AffineMap.lineMap_apply_module, AffineMap.apply_lineMap]
      change AffineMap.lineMap (g j₀ x₁) (g j₀ x₂) b = 0
      rw [hx₁, hx₂, AffineMap.lineMap_same, AffineMap.const_apply]
    have hG_zero : G ⊆ {x : E | g j₀ x = 0} :=
      hGpoly.convexHull_extremePoints ▸ convexHull_min hv_zero hconv_zero
    exact (hp₀_lt j₀ hj₀J).ne (hG_zero hp₀G)
  obtain ⟨v, hvExtG, hgv_lt⟩ := hv_ex
  have hvExtC : v ∈ C.extremePoints ℝ ∧ v ∈ G := by rwa [hGC_face.1.extremePoints_eq] at hvExtG
  have hvVC : v ∈ vertexComp C G' := subset_vertexComp ⟨hvExtC.1, fun hv' ↦ hgv_lt.ne hv'.2⟩
  have hG'face_G : Convex.IsFace G G' :=
    isFace_active_affine (g j₀) fun x hx ↦ by rw [hGeq] at hx; exact hx j₀
  have hG'F : G' ∈ nonemptyFaces F := ⟨hG.1.trans (hC.of_isFace hF.1) hG'face_G, ⟨y, hyG'⟩⟩
  have hG'C : G' ⊂ C := (Set.sep_subset G _).trans_ssubset hGC
  have hlam_den : 0 < g j₀ p - g j₀ v := by linarith
  let lam : ℝ := (-g j₀ v) / (g j₀ p - g j₀ v)
  have hlam_pos : 0 < lam := div_pos (by linarith) hlam_den
  have hlam_lt1 : lam < 1 := (div_lt_one hlam_den).mpr (by linarith)
  let p' : E := lam • p + (1 - lam) • v
  let q' : E := lam • q + (1 - lam) • v
  have hp'_line : p' = AffineMap.lineMap v p lam := by rw [AffineMap.lineMap_apply_module, add_comm]
  have hp'A : p' ∈ affineSpan ℝ G :=
    hp'_line ▸ AffineMap.lineMap_mem lam (subset_affineSpan ℝ G hvExtC.2) hp
  have hgp'0 : g j₀ p' = 0 := by
    rw [hp'_line]
    change (g j₀).toAffineMap (AffineMap.lineMap v p lam) = 0
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    change (1 - lam) * g j₀ v + lam * g j₀ p = 0
    dsimp [lam]; field_simp; ring
  have hp'_affG' : p' ∈ affineSpan ℝ G' := hhyp_sub p' hp'A hgp'0
  have hq'_VC : q' ∈ vertexComp C G' :=
    (convex_vertexComp C G') (vertexComp_anti (Set.sep_subset G _) hq) hvVC
      hlam_pos.le (sub_nonneg.mpr hlam_lt1.le) (add_sub_cancel lam 1)
  have hdiff_pq : p' - q' = lam • (p - q) := by dsimp [p', q']; rw [smul_sub]; abel
  have hdist_pos : 0 < setDist (affineSpan ℝ G : Set E) (vertexComp C G) :=
    setDist_affineSpan_vertexComp_pos hC hGC_face hGC
  have hstrict :
      setDist (affineSpan ℝ G' : Set E) (vertexComp C G') <
        setDist (affineSpan ℝ G : Set E) (vertexComp C G) := by
    calc setDist (affineSpan ℝ G' : Set E) (vertexComp C G')
        ≤ ‖p' - q'‖ := setDist_le_norm_sub hp'_affG' hq'_VC
      _ = lam * ‖p - q‖ := by rw [hdiff_pq, norm_smul, Real.norm_of_nonneg hlam_pos.le]
      _ = lam * setDist (affineSpan ℝ G : Set E) (vertexComp C G) := by rw [hpq]
      _ < 1 * setDist (affineSpan ℝ G : Set E) (vertexComp C G) :=
          mul_lt_mul_of_pos_right hlam_lt1 hdist_pos
      _ = setDist (affineSpan ℝ G : Set E) (vertexComp C G) := one_mul _
  linarith [hGmin G' hG'F hG'C]

/-- If `G ∈ nonemptyFaces F` (`G ⊂ C`) minimizes `setDist (affineSpan ℝ G') (vertexComp C G')`
over `{G' ∈ nonemptyFaces F | G' ⊂ C}`, there exist `p ∈ G` and `q ∈ vertexComp C G` attaining
`‖p - q‖ = setDist (affineSpan ℝ G) (vertexComp C G)`. -/
theorem exists_mem_norm_sub_eq_setDist_affineSpan_min {C F G : Set E}
    (hC : Convex.IsPolytope C) (hF : F ∈ nonemptyFaces C)
    (hG : G ∈ nonemptyFaces F) (hGC : G ⊂ C)
    (hGmin : ∀ G' ∈ nonemptyFaces F, G' ⊂ C →
      setDist (affineSpan ℝ G : Set E) (vertexComp C G) ≤
        setDist (affineSpan ℝ G' : Set E) (vertexComp C G')) :
    ∃ p ∈ G, ∃ q ∈ vertexComp C G,
      ‖p - q‖ = setDist (affineSpan ℝ G : Set E) (vertexComp C G) := by
  have hGC_face : G ∈ nonemptyFaces C := mem_nonemptyFaces_trans hC hF hG
  obtain ⟨p, hpA, q, hqV, hpq⟩ := exists_mem_norm_sub_eq_setDist_of_isClosed_isCompact
    (AffineSubspace.isClosed_of_finiteDimensional (s := affineSpan ℝ G))
    (hG.2.mono (subset_affineSpan ℝ G)) (isCompact_vertexComp hC G)
    (vertexComp_nonempty hC hGC_face.1 hGC)
  exact ⟨p, mem_of_norm_sub_eq_setDist_affineSpan_min hC hF hG hGC hGmin hpA hqV hpq, q, hqV, hpq⟩

/-- At an affine-distance minimizer `G ∈ nonemptyFaces F` (`G ⊂ C`), `setDist G (vertexComp C G)`
coincides with `setDist (affineSpan ℝ G) (vertexComp C G)`. -/
theorem setDist_eq_setDist_affineSpan_of_min {C F G : Set E}
    (hC : Convex.IsPolytope C) (hF : F ∈ nonemptyFaces C)
    (hG : G ∈ nonemptyFaces F) (hGC : G ⊂ C)
    (hGmin : ∀ G' ∈ nonemptyFaces F, G' ⊂ C →
      setDist (affineSpan ℝ G : Set E) (vertexComp C G) ≤
        setDist (affineSpan ℝ G' : Set E) (vertexComp C G')) :
    setDist G (vertexComp C G) = setDist (affineSpan ℝ G : Set E) (vertexComp C G) := by
  obtain ⟨p, hpG, q, hqV, hpq⟩ := exists_mem_norm_sub_eq_setDist_affineSpan_min hC hF hG hGC hGmin
  exact le_antisymm (hpq ▸ setDist_le_norm_sub hpG hqV)
    (setDist_affineSpan_le_setDist hC (mem_nonemptyFaces_trans hC hF hG) hGC)

/-- **Affine-span characterization of `facialDistFrom`**: for a polytope `C` and
`F ∈ nonemptyFaces C` with `F ⊂ C ∨ C.Nontrivial`, there exists `G ∈ nonemptyFaces F` with `G ⊂ C`
such that `facialDistFrom F C = setDist G (vertexComp C G)` and
`setDist G (vertexComp C G) = setDist (affineSpan ℝ G) (vertexComp C G)`, which also equals the
infimum of `setDist (affineSpan ℝ G') (vertexComp C G')` over `{G' ∈ nonemptyFaces F | G' ⊂ C}`. -/
theorem facialDistFrom_eq_setDist_affineSpan {C F : Set E}
    (hC : Convex.IsPolytope C) (hF : F ∈ nonemptyFaces C) (h : F ⊂ C ∨ C.Nontrivial) :
    ∃ G ∈ nonemptyFaces F, G ⊂ C ∧
      facialDistFrom F C = setDist G (vertexComp C G) ∧
      setDist G (vertexComp C G) = setDist (affineSpan ℝ G : Set E) (vertexComp C G) ∧
      facialDistFrom F C =
        sInf ((fun G' : Set E ↦ setDist (affineSpan ℝ G' : Set E) (vertexComp C G')) ''
          {G' ∈ nonemptyFaces F | G' ⊂ C}) := by
  let S : Set (Set E) := {G' ∈ nonemptyFaces F | G' ⊂ C}
  let φ : Set E → ℝ := fun G' ↦ setDist (affineSpan ℝ G' : Set E) (vertexComp C G')
  have hSfin : S.Finite := finite_properNonemptyFaces hC hF
  have hSne : S.Nonempty := properNonemptyFaces_nonempty hC hF h
  have hbdd : BddBelow (φ '' S) := ⟨0, by rintro _ ⟨_, -, rfl⟩; exact setDist_nonneg _ _⟩
  obtain ⟨G, ⟨hGF, hGC⟩, hGmin_eq⟩ := (hSfin.image φ).isClosed.csInf_mem (hSne.image φ) hbdd
  have hGmin : ∀ G' ∈ nonemptyFaces F, G' ⊂ C → φ G ≤ φ G' := fun G' hG'F hG'C ↦
    hGmin_eq ▸ csInf_le hbdd ⟨G', ⟨hG'F, hG'C⟩, rfl⟩
  have heq_aff : setDist G (vertexComp C G) = φ G :=
    setDist_eq_setDist_affineSpan_of_min hC hF hGF hGC hGmin
  have hFD_le : facialDistFrom F C ≤ φ G := heq_aff ▸ facialDistFrom_le_setDist hGF hGC
  have hle_FD : φ G ≤ facialDistFrom F C :=
    (le_facialDistFrom_iff hSne).mpr fun G' hG'F hG'C ↦
      (hGmin G' hG'F hG'C).trans
        (setDist_affineSpan_le_setDist hC (mem_nonemptyFaces_trans hC hF hG'F) hG'C)
  have hFD_eq : facialDistFrom F C = setDist G (vertexComp C G) := by linarith
  exact ⟨G, hGF, hGC, hFD_eq, heq_aff, by linarith⟩

/-- `facialDistFrom F C` equals the infimum of `setDist (affineSpan ℝ G') (vertexComp C G')` over
`{G' ∈ nonemptyFaces F | G' ⊂ C}`. -/
theorem facialDistFrom_eq_sInf_setDist_affineSpan {C F : Set E}
    (hC : Convex.IsPolytope C) (hF : F ∈ nonemptyFaces C) (h : F ⊂ C ∨ C.Nontrivial) :
    facialDistFrom F C =
      sInf ((fun G' : Set E ↦ setDist (affineSpan ℝ G' : Set E) (vertexComp C G')) ''
        {G' ∈ nonemptyFaces F | G' ⊂ C}) := by
  obtain ⟨_, -, -, -, -, heq⟩ := facialDistFrom_eq_setDist_affineSpan hC hF h
  exact heq

/-- For any nontrivial polytope `C` in finite dimensions, `facialDist C` equals the infimum of
`setDist (affineSpan ℝ G') (vertexComp C G')` over `{G' ∈ nonemptyFaces C | G' ⊂ C}`. -/
theorem facialDist_eq_sInf_setDist_affineSpan {C : Set E}
    (hC : Convex.IsPolytope C) (hCn : C.Nontrivial) :
    facialDist C =
      sInf ((fun G' : Set E ↦ setDist (affineSpan ℝ G' : Set E) (vertexComp C G')) ''
        {G' ∈ nonemptyFaces C | G' ⊂ C}) :=
  facialDistFrom_eq_sInf_setDist_affineSpan hC (self_mem_nonemptyFaces hCn.nonempty) (Or.inr hCn)

end AffineSpanMin

/-! ### Benchmark evaluations on real closed intervals -/

section IntervalBenchmark

/-- Every closed interval `Set.Icc a b ⊆ ℝ` (`a ≤ b`) is a convex polytope. -/
theorem isPolytope_Icc {a b : ℝ} (hab : a ≤ b) : Convex.IsPolytope (Set.Icc a b) :=
  segment_eq_Icc hab ▸ Convex.isPolytope_segment a b

/-- The extreme points of `Set.Icc a b ⊆ ℝ` (`a ≤ b`) are its endpoints `{a, b}`. -/
theorem extremePoints_Icc {a b : ℝ} (hab : a ≤ b) :
    (Set.Icc a b).extremePoints ℝ = {a, b} := by
  refine Subset.antisymm (fun z hz ↦ ?_) ?_
  · by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    have haz : a < z := lt_of_le_of_ne hz.1.1 (Ne.symm hnot.1)
    have hzb : z < b := lt_of_le_of_ne hz.1.2 hnot.2
    have hden : 0 < b - a := by linarith
    let t : ℝ := (z - a) / (b - a)
    have ht0 : 0 < t := div_pos (by linarith) hden
    have ht1 : 0 < 1 - t := by dsimp [t]; rw [sub_pos, div_lt_one hden]; linarith
    have hopen : z ∈ openSegment ℝ a b := ⟨1 - t, t, ht1, ht0, sub_add_cancel 1 t, by
      simp only [smul_eq_mul]; dsimp [t]; field_simp; ring⟩
    exact hnot.1 (hz.2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hopen).symm
  · rintro z (rfl | rfl)
    · refine ⟨⟨le_rfl, hab⟩, fun x hx y hy ⟨u, v, hu, hv, huv, hsum⟩ ↦ ?_⟩
      simp only [smul_eq_mul] at hsum
      have h1 : 0 ≤ u * (x - z) := mul_nonneg hu.le (sub_nonneg.mpr hx.1)
      have h2 : 0 ≤ v * (y - z) := mul_nonneg hv.le (sub_nonneg.mpr hy.1)
      have h3 : u * (x - z) + v * (y - z) = 0 := by linear_combination hsum - z * huv
      rcases mul_eq_zero.mp (by linarith : u * (x - z) = 0) with hu0 | hxz <;> linarith
    · refine ⟨⟨hab, le_rfl⟩, fun x hx y hy ⟨u, v, hu, hv, huv, hsum⟩ ↦ ?_⟩
      simp only [smul_eq_mul] at hsum
      have h1 : 0 ≤ u * (z - x) := mul_nonneg hu.le (sub_nonneg.mpr hx.2)
      have h2 : 0 ≤ v * (z - y) := mul_nonneg hv.le (sub_nonneg.mpr hy.2)
      have h3 : u * (z - x) + v * (z - y) = 0 := by linear_combination z * huv - hsum
      rcases mul_eq_zero.mp (by linarith : u * (z - x) = 0) with hu0 | hxz <;> linarith

/-- The diameter of `Set.Icc a b ⊆ ℝ` (`a ≤ b`) is `b - a`. -/
theorem diam_Icc {a b : ℝ} (hab : a ≤ b) : Metric.diam (Set.Icc a b) = b - a := by
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr hab) fun x hx y hy ↦ by
      rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩) ?_
  have hdist := Metric.dist_le_diam_of_mem (Metric.isBounded_Icc a b)
    (⟨le_rfl, hab⟩ : a ∈ Set.Icc a b) (⟨hab, le_rfl⟩ : b ∈ Set.Icc a b)
  rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at hdist

private lemma pair_sdiff_left {x y : ℝ} (hne : x ≠ y) : ({x, y} : Set ℝ) \ {x} = {y} := by
  ext z; simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ False.elim (h2 h)) id,
    fun h ↦ ⟨Or.inr h, h ▸ hne.symm⟩⟩

/-- For any non-degenerate closed interval `[a, b] ⊆ ℝ` (`a < b`), its facial distance is
`b - a`. -/
theorem facialDist_Icc {a b : ℝ} (hab : a < b) : facialDist (Set.Icc a b) = b - a := by
  have hpoly : Convex.IsPolytope (Set.Icc a b) := isPolytope_Icc hab.le
  have hext : (Set.Icc a b).extremePoints ℝ = {a, b} := extremePoints_Icc hab.le
  have ha_face : ({a} : Set ℝ) ∈ nonemptyFaces (Set.Icc a b) :=
    singleton_mem_nonemptyFaces_of_mem_extremePoints hpoly (hext ▸ mem_insert a {b})
  have ha_ss : ({a} : Set ℝ) ⊂ Set.Icc a b := ssubset_iff_subset_not_subset.mpr
    ⟨singleton_subset_iff.mpr ⟨le_rfl, hab.le⟩, fun hsub ↦ hab.ne (mem_singleton_iff.mp
      (hsub ⟨hab.le, le_rfl⟩)).symm⟩
  have hval_a : setDist ({a} : Set ℝ) (vertexComp (Set.Icc a b) {a}) = b - a := by
    rw [vertexComp_def, hext, pair_sdiff_left hab.ne, convexHull_singleton, setDist_singleton,
      Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hab), neg_sub]
  have himg : ((fun G : Set ℝ ↦ setDist G (vertexComp (Set.Icc a b) G)) ''
      {G ∈ nonemptyFaces (Set.Icc a b) | G ⊂ Set.Icc a b}) = {b - a} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨{a}, ⟨ha_face, ha_ss⟩, hval_a⟩)
    rintro _ ⟨G, ⟨hGF, hGss⟩, rfl⟩
    rw [mem_singleton_iff]; dsimp only
    have hGeq : G = convexHull ℝ ({a, b} ∩ G) := by
      simpa [hext] using Convex.IsFace.eq_convexHull_extremePoints hpoly hGF.1
    by_cases haG : a ∈ G <;> by_cases hbG : b ∈ G
    · exfalso
      have hinter : ({a, b} : Set ℝ) ∩ G = {a, b} :=
        inter_eq_left.mpr (insert_subset haG (singleton_subset_iff.mpr hbG))
      rw [hinter, convexHull_pair, segment_eq_Icc hab.le] at hGeq
      exact hGss.ne hGeq
    · have hinter : ({a, b} : Set ℝ) ∩ G = {a} := by
        ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hxb ↦ False.elim (hbG (hxb ▸ h2)),
          fun hxa ↦ ⟨Or.inl hxa, hxa ▸ haG⟩⟩
      rw [hinter, convexHull_singleton] at hGeq; subst hGeq; exact hval_a
    · have hinter : ({a, b} : Set ℝ) ∩ G = {b} := by
        ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hxa ↦ False.elim (haG (hxa ▸ h2))) id,
          fun hxb ↦ ⟨Or.inr hxb, hxb ▸ hbG⟩⟩
      rw [hinter, convexHull_singleton] at hGeq; subst hGeq
      rw [vertexComp_def, hext, Set.pair_comm a b, pair_sdiff_left hab.ne', convexHull_singleton,
        setDist_singleton, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)]
    · exfalso
      have hinter : ({a, b} : Set ℝ) ∩ G = ∅ := by
        ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false,
          iff_false, not_and]; rintro (rfl | rfl) <;> assumption
      rw [hinter, convexHull_empty] at hGeq; exact hGF.2.ne_empty hGeq
  rw [facialDist_def, facialDistFrom_def, himg, csInf_singleton]

/-- Benchmark evaluation: `facialDist (Set.Icc (-1 : ℝ) 1) = 2`. -/
@[simp]
theorem facialDist_Icc_neg_one_one : facialDist (Set.Icc (-1 : ℝ) 1) = 2 := by
  rw [facialDist_Icc (by norm_num)]; norm_num

end IntervalBenchmark

end Papers.arxiv_2608_28971
