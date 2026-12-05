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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2608_28971.Preliminaries

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Linear Transformations of Polytopes and Facial Distance Bounds

Behavior of extreme points, nonempty faces, vertex-complement polytopes, set-to-set distances, and
facial distances under continuous linear maps and continuous linear equivalences between real normed
spaces, formalized under standard Lean axioms:

- **Polytope images and preimage faces**: for a convex polytope $\mathcal{C} \subseteq E$ and a
  continuous linear map $A : E \to E'$, the image $\mathcal{D} = A(\mathcal{C})$ is a convex
  polytope (`isPolytope_image`), its extreme points satisfy
  $\mathrm{vert}(\mathcal{D}) \subseteq A(\mathrm{vert}(\mathcal{C}))$
  (`extremePoints_image_subset`), and for every nonempty face $G \in \mathrm{faces}(\mathcal{D})$
  the preimage slice $F = A^{-1}(G) \cap \mathcal{C}$ belongs to $\mathrm{faces}(\mathcal{C})$ with
  $A(F) = G$ (`preimage_inter_mem_nonemptyFaces`, `image_preimage_inter_eq`).
- **Transformed face distances — unconditional lower bound and vertex-preserving equality**: for a
  proper nonempty face $G \subsetneq \mathcal{D}$ with $F = A^{-1}(G) \cap \mathcal{C}$, one has
  $F \subsetneq \mathcal{C}$ (`preimage_inter_ssubset`),
  $\mathcal{D}[G] \subseteq A(\mathcal{C}[F])$ (`vertexComp_image_subset`), compact attainment of
  $\min_{x \in F,\, y \in \mathcal{C}[F]} \|A(y - x)\|$ (`exists_mem_norm_map_sub_eq_sInf`), and
  the unconditional lower bound
  $\min_{x \in F,\, y \in \mathcal{C}[F]} \|A(y - x)\| \le \mathrm{dist}(G, \mathcal{D}[G])$
  (`sInf_norm_map_sub_le_setDist_image`). Under vertex preservation
  $A(\mathrm{vert}(\mathcal{C})) \subseteq \mathrm{vert}(\mathcal{D})$ (or the face-local inclusion
  $A(\mathrm{vert}(\mathcal{C}) \setminus F) \subseteq \mathcal{D}[G]$), equality holds:
  $\mathcal{D}[G] = A(\mathcal{C}[F])$ (`vertexComp_image_eq`) and
  $\mathrm{dist}(G, \mathcal{D}[G]) = \min_{x \in F,\, y \in \mathcal{C}[F]} \|A(y - x)\|$
  (`setDist_image_eq_sInf_norm_map_sub`, `setDist_image_eq_sInf_norm_map_sub_symm`,
  `ssubset_and_setDist_image_eq_sInf_norm_map_sub`).
- **Nonsingular operator-norm bounds**: for a continuous linear equivalence $A : E \simeq_L E'$ in
  finite dimensions, $A$ induces an extreme-point bijection (`extremePoints_equiv_image`) and a
  strict-inclusion-preserving bijection between $\mathrm{faces}(G)$ and $\mathrm{faces}(F)$
  (`nonemptyFacesEquiv`), yielding the two-sided operator-norm bounds
  $\Phi(F, \mathcal{C}) / \|A^{-1}\| \le \Phi(G, \mathcal{D}) \le \|A\| \, \Phi(F, \mathcal{C})$
  (`facialDistFrom_div_opNorm_symm_le_and_le_opNorm_mul`) and their global specialization to
  $\Phi(\mathcal{C})$ and $\Phi(\mathcal{D})$ (`facialDist_div_opNorm_symm_le_and_le_opNorm_mul`).
- **Projection counterexample without vertex preservation**: explicit triangle in
  $\mathbb{R}^2$ projected onto $\mathbb{R}^1$ where $\mathrm{dist}(G, \mathcal{D}[G]) = 1$ while
  $\min_{x \in F,\, y \in \mathcal{C}[F]} \|A(y - x)\| = 1/2$
  (`lemma_transformed_part_c_counterexample`).

## Main declarations

- `Papers.arxiv_2608_28971.isPolytope_image`,
  `Papers.arxiv_2608_28971.extremePoints_image_subset`,
  `Papers.arxiv_2608_28971.image_preimage_inter_eq`,
  `Papers.arxiv_2608_28971.preimage_inter_mem_nonemptyFaces`:
  image polytopality, extreme-point inclusion, and preimage face structure under linear maps.
- `Papers.arxiv_2608_28971.preimage_inter_ssubset`,
  `Papers.arxiv_2608_28971.vertexComp_image_subset`,
  `Papers.arxiv_2608_28971.exists_mem_norm_map_sub_eq_sInf`,
  `Papers.arxiv_2608_28971.sInf_norm_map_sub_le_setDist_image`:
  unconditional properness, vertex-complement inclusion, attainment, and lower bound.
- `Papers.arxiv_2608_28971.vertexComp_image_eq`,
  `Papers.arxiv_2608_28971.setDist_image_eq_sInf_norm_map_sub`,
  `Papers.arxiv_2608_28971.setDist_image_eq_sInf_norm_map_sub_symm`,
  `Papers.arxiv_2608_28971.le_setDist_image_iff`,
  `Papers.arxiv_2608_28971.exists_mem_norm_map_sub_eq_setDist_image`,
  `Papers.arxiv_2608_28971.ssubset_and_setDist_image_eq_sInf_norm_map_sub`:
  exact vertex-complement and distance identities under vertex preservation.
- `Papers.arxiv_2608_28971.extremePoints_equiv_image`,
  `Papers.arxiv_2608_28971.nonemptyFacesEquiv`,
  `Papers.arxiv_2608_28971.facialDistFrom_div_opNorm_symm_le_and_le_opNorm_mul`,
  `Papers.arxiv_2608_28971.facialDist_div_opNorm_symm_le_and_le_opNorm_mul`:
  nonsingular face bijection and two-sided operator-norm facial distance bounds.
- `Papers.arxiv_2608_28971.lemma_transformed_part_c_counterexample`:
  concrete Euclidean counterexample when $A$ maps an extreme point outside $F$ to a non-extreme
  point of $A(\mathcal{C})$.

## Source correspondence

`arxiv.tex` (`arXiv:2608.28971v1`), Section 5 (,
lines 374–451):
- Image polytopality (line 378): `isPolytope_image`.
- Lemma 5.1(a) (, lines 385, 396): `extremePoints_image_subset`,
  `extremePoints_image_eq_of_subset`.
- Lemma 5.1(b) (, lines 386, 397–405):
  `image_preimage_inter_eq`, `preimage_inter_mem_nonemptyFaces`,
  `preimage_inter_mem_nonemptyFaces_linearMap`.
- Lemma 5.1(c) (, , lines 387–391,
  406–409; applied in Example 6.2, line 506): `preimage_inter_ssubset`,
  `extremePoints_image_sdiff_subset`, `vertexComp_image_subset`, `setDist_image_image`,
  `setDist_image_image_symm`, `exists_mem_norm_map_sub_eq_sInf`,
  `sInf_norm_map_sub_le_setDist_image`, `sInf_norm_map_sub_symm_le_setDist_image`,
  `vertexComp_image_eq_of_subset_vertexComp`, `vertexComp_image_eq`,
  `setDist_image_eq_sInf_norm_map_sub_of_subset_vertexComp`,
  `setDist_image_eq_sInf_norm_map_sub`, `setDist_image_eq_sInf_norm_map_sub_symm`,
  `setDist_image_le_norm_map_sub`, `le_setDist_image_iff`,
  `exists_mem_norm_map_sub_eq_setDist_image`, `ssubset_and_setDist_image_eq_sInf_norm_map_sub`,
  `setDist_image_linearMap_eq_sInf_norm_map_sub`.
- Corollary 5.2 (, lines 414–450): `extremePoints_equiv_image`,
  `preimage_equiv_image_inter_eq`, `equiv_image_mem_nonemptyFaces_iff`,
  `preimage_inter_mem_nonemptyFaces_subface`, `equiv_image_mem_nonemptyFaces_subface`,
  `bijOn_preimage_inter_nonemptyFaces`, `nonemptyFacesEquiv`, `nonemptyFacesEquiv_apply_coe`,
  `nonemptyFacesEquiv_symm_apply_coe`, `ssubset_equiv_image_iff`, `equiv_image_ssubset_iff`,
  `nontrivial_equiv_image_iff`, `ssubset_or_nontrivial_equiv_image_iff`,
  `opNorm_pos_of_nontrivial`, `opNorm_symm_pos_of_nontrivial`, `opNorm_pos_and_opNorm_symm_pos`,
  `setDist_div_opNorm_symm_le_setDist_image`, `setDist_image_le_opNorm_mul_setDist`,
  `facialDistFrom_div_opNorm_symm_le`, `facialDistFrom_image_le_opNorm_mul`,
  `facialDistFrom_div_opNorm_symm_le_and_le_opNorm_mul`,
  `facialDistFrom_div_opNorm_symm_le_and_le_opNorm_mul_of_preimage`,
  `facialDist_div_opNorm_symm_le`, `facialDist_image_le_opNorm_mul`,
  `facialDist_div_opNorm_symm_le_and_le_opNorm_mul`,
  `facialDistFrom_linearEquiv_bounds`, `facialDist_linearEquiv_bounds`.

## Formalization Notes

In Lemma 5.1(c) (, Equation `(5.1)`, lines 387–391 and 406–409 of
`arXiv:2608.28971v1`), the proof writes that $z \in G$ and $w \in \mathcal{D}[G]$ hold iff
$z = Ax$ and $w = Ay$ for some $x \in F = A^{-1}(G) \cap \mathcal{C}$ and
$y \in \mathrm{conv}(\mathrm{vert}(\mathcal{C}) \setminus F)$. Because Lemma 5.1(a) gives only the
inclusion $\mathrm{vert}(\mathcal{D}) \subseteq A(\mathrm{vert}(\mathcal{C}))$, a vertex
$v \in \mathrm{vert}(\mathcal{C}) \setminus F$ always satisfies $Av \notin G$, yet $Av$ need not be
an extreme point of $\mathcal{D} = A(\mathcal{C})$ when $A$ is singular. Consequently:
- Unconditionally for every linear map $A$, $\mathcal{D}[G] \subseteq A(\mathcal{C}[F])$ and
  $\min_{x \in F,\, y \in \mathcal{C}[F]} \|A(y - x)\| \le \mathrm{dist}(G, \mathcal{D}[G])$
  (`vertexComp_image_subset`, `sInf_norm_map_sub_le_setDist_image`).
- Strict inequality can occur without an additional hypothesis: for
  $\mathcal{C} = \mathrm{conv}\{(0, 0), (1/2, 1), (1, 0)\} \subseteq \mathbb{R}^2$,
  $A(x_1, x_2) = x_1 \in \mathbb{R}^1$, $\mathcal{D} = [0, 1]$, and $G = \{0\}$, one has
  $F = \{(0, 0)\}$, $\mathcal{D}[G] = \{1\}$, $\mathrm{dist}(G, \mathcal{D}[G]) = 1$, and
  $\min_{x \in F,\, y \in \mathcal{C}[F]} \|A(y - x)\| = 1/2 < 1$
  (`lemma_transformed_part_c_counterexample`).
- Whenever $A$ preserves vertices ($A(\mathrm{vert}(\mathcal{C})) \subseteq
  \mathrm{vert}(\mathcal{D})$, or more generally
  $A(\mathrm{vert}(\mathcal{C}) \setminus F) \subseteq \mathcal{D}[G]$), equality holds in
  Equation `(5.1)` (`setDist_image_eq_sInf_norm_map_sub`). Both downstream applications in the
  paper — Corollary 5.2 ($A$ nonsingular) and Example 6.2 ($A = [I \; -I]$ mapping the standard
  simplex in $\mathbb{R}^{2n}$ onto the $\ell_1$ unit ball in $\mathbb{R}^n$, where
  $A(\mathrm{vert}(\Delta_{2n-1})) = \{\pm e_1, \dots, \pm e_n\} = \mathrm{vert}(B_1)$) — satisfy
  $A(\mathrm{vert}(\mathcal{C})) \subseteq \mathrm{vert}(\mathcal{D})$ and therefore hold without
  modification.
-/

public section

open Set

namespace Papers.arxiv_2608_28971

/-! ### Image polytopality and preimage faces under linear maps -/

section ImageAndPreimageFaces

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The image of a convex polytope `C` under a continuous linear map `A : E →L[ℝ] E'` is again a
convex polytope. -/
theorem isPolytope_image {C : Set E} (hC : Convex.IsPolytope C) (A : E →L[ℝ] E') :
    Convex.IsPolytope (A '' C) :=
  hC.image_linearMap (A : E →ₗ[ℝ] E')

/-- Under a continuous linear map `A`, the extreme points of `A '' C` are contained in the image of
the extreme points of `C`: $\mathrm{vert}(A(\mathcal{C})) \subseteq A(\mathrm{vert}(\mathcal{C}))$.
-/
theorem extremePoints_image_subset {C : Set E} (hC : Convex.IsPolytope C) (A : E →L[ℝ] E') :
    (A '' C).extremePoints ℝ ⊆ A '' C.extremePoints ℝ := by
  have hD : A '' C = convexHull ℝ (A '' C.extremePoints ℝ) := by
    conv_lhs => rw [hC.convexHull_extremePoints]
    exact (A : E →ₗ[ℝ] E').image_convexHull (C.extremePoints ℝ)
  rw [hD]
  exact extremePoints_convexHull_subset

/-- If `A` maps every extreme point of a polytope `C` to an extreme point of `A '' C`, then
`(A '' C).extremePoints ℝ = A '' C.extremePoints ℝ`. -/
theorem extremePoints_image_eq_of_subset {C : Set E} (hC : Convex.IsPolytope C)
    {A : E →L[ℝ] E'} (hvert : A '' C.extremePoints ℝ ⊆ (A '' C).extremePoints ℝ) :
    (A '' C).extremePoints ℝ = A '' C.extremePoints ℝ :=
  Subset.antisymm (extremePoints_image_subset hC A) hvert

private lemma image_preimage_inter_eq_of_subset {α β : Type*} {C : Set α} {G : Set β} {f : α → β}
    (hG : G ⊆ f '' C) : f '' (f ⁻¹' G ∩ C) = G := by
  refine Subset.antisymm ?_ fun y hyG ↦ ?_
  · rintro _ ⟨x, ⟨hxG, -⟩, rfl⟩
    exact hxG
  · obtain ⟨x, hxC, rfl⟩ := hG hyG
    exact ⟨x, ⟨hyG, hxC⟩, rfl⟩

/-- For any nonempty face `G` of `A '' C`, the image of `A ⁻¹' G ∩ C` under `A` equals `G`. -/
theorem image_preimage_inter_eq {C : Set E} {G : Set E'} {A : E →L[ℝ] E'}
    (hG : G ∈ nonemptyFaces (A '' C)) : A '' (A ⁻¹' G ∩ C) = G :=
  image_preimage_inter_eq_of_subset (subset_of_mem_nonemptyFaces hG)

/-- Pulling back a nonempty face `G` of `A '' C` along `A : E →L[ℝ] E'` and intersecting with `C`
yields a nonempty face `A ⁻¹' G ∩ C ∈ nonemptyFaces C`. -/
theorem preimage_inter_mem_nonemptyFaces {C : Set E} {G : Set E'} {A : E →L[ℝ] E'}
    (hG : G ∈ nonemptyFaces (A '' C)) : A ⁻¹' G ∩ C ∈ nonemptyFaces C := by
  rw [mem_nonemptyFaces_iff] at hG ⊢
  have hFne : (A ⁻¹' G ∩ C).Nonempty := by
    obtain ⟨y, hyG⟩ := hG.2
    obtain ⟨x, hxC, rfl⟩ := hG.1.subset hyG
    exact ⟨x, hyG, hxC⟩
  refine ⟨Convex.isFace_iff.mpr fun _ ↦ ?_, hFne⟩
  obtain ⟨l, hl⟩ := Convex.isFace_iff.mp hG.1 hG.2
  refine ⟨l.comp A, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_preimage, hl, mem_ofPred_eq, ContinuousLinearMap.comp_apply]
  refine ⟨fun ⟨⟨_, hmax⟩, hxC⟩ ↦ ⟨hxC, fun z hzC ↦ hmax (A z) ⟨z, hzC, rfl⟩⟩,
    fun ⟨hxC, hmax⟩ ↦ ⟨⟨⟨x, hxC, rfl⟩, ?_⟩, hxC⟩⟩
  rintro _ ⟨z, hzC, rfl⟩
  exact hmax z hzC

/-- Linear-map wrapper for `preimage_inter_mem_nonemptyFaces` when the domain `E` is
finite-dimensional. -/
theorem preimage_inter_mem_nonemptyFaces_linearMap [FiniteDimensional ℝ E]
    {C : Set E} {G : Set E'} {A : E →ₗ[ℝ] E'}
    (hG : G ∈ nonemptyFaces (A '' C)) : A ⁻¹' G ∩ C ∈ nonemptyFaces C :=
  preimage_inter_mem_nonemptyFaces (A := A.toContinuousLinearMap) hG

end ImageAndPreimageFaces

/-! ### Transformed face distances: unconditional lower bound and vertex-preserving equality -/

section TransformedDistance

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

private lemma clm_image_convexHull (A : E →L[ℝ] E') (s : Set E) :
    A '' convexHull ℝ s = convexHull ℝ (A '' s) :=
  (A : E →ₗ[ℝ] E').image_convexHull s

private lemma bddBelow_image_norm_map_sub (A : E →L[ℝ] E') (S T : Set E) :
    BddBelow ((fun p : E × E ↦ ‖A (p.2 - p.1)‖) '' (S ×ˢ T)) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _⟩

private lemma image_norm_map_sub_eq_symm (A : E →L[ℝ] E') (S T : Set E) :
    (fun p : E × E ↦ ‖A (p.2 - p.1)‖) '' (S ×ˢ T) =
      (fun p : E × E ↦ ‖A (p.1 - p.2)‖) '' (S ×ˢ T) := by
  congr 1
  ext p
  rw [← neg_sub p.1 p.2, map_neg, norm_neg]

/-- If `G` is a strict subset of `f '' C`, then `f ⁻¹' G ∩ C` is a strict subset of `C`. -/
theorem preimage_inter_ssubset {α β : Type*} {C : Set α} {G : Set β} {f : α → β}
    (hGD : G ⊂ f '' C) : f ⁻¹' G ∩ C ⊂ C :=
  ssubset_iff_subset_not_subset.mpr ⟨inter_subset_right, fun hsub ↦
    hGD.not_subset (by rintro _ ⟨x, hxC, rfl⟩; exact (hsub hxC).1)⟩

/-- Extreme points of `A '' C` outside `G` lie in the image of the extreme points of `C` outside
`A ⁻¹' G ∩ C`. -/
theorem extremePoints_image_sdiff_subset {C : Set E} (hC : Convex.IsPolytope C)
    (A : E →L[ℝ] E') (G : Set E') :
    (A '' C).extremePoints ℝ \ G ⊆ A '' (C.extremePoints ℝ \ (A ⁻¹' G ∩ C)) := by
  rintro w ⟨hwExt, hwG⟩
  obtain ⟨v, hvExt, rfl⟩ := extremePoints_image_subset hC A hwExt
  exact ⟨v, ⟨hvExt, fun hvF ↦ hwG hvF.1⟩, rfl⟩

/-- **Unconditional vertex-complement inclusion**: for any convex polytope `C`, continuous linear
map `A`, and subset `G ⊆ E'`, $\mathcal{D}[G] \subseteq A(\mathcal{C}[F])$ where
$\mathcal{D} = A(\mathcal{C})$ and $F = A^{-1}(G) \cap \mathcal{C}$. -/
theorem vertexComp_image_subset {C : Set E} (hC : Convex.IsPolytope C)
    (A : E →L[ℝ] E') (G : Set E') :
    vertexComp (A '' C) G ⊆ A '' vertexComp C (A ⁻¹' G ∩ C) := by
  rw [vertexComp_def, vertexComp_def, clm_image_convexHull]
  exact convexHull_mono (extremePoints_image_sdiff_subset hC A G)

/-- The set-to-set distance between linear images `A '' S` and `A '' T` equals the infimum of
`‖A (y - x)‖` over `(x, y) ∈ S ×ˢ T`. -/
theorem setDist_image_image (A : E →L[ℝ] E') (S T : Set E) :
    setDist (A '' S) (A '' T) =
      sInf ((fun p : E × E ↦ ‖A (p.2 - p.1)‖) '' (S ×ˢ T)) := by
  rw [setDist_def]
  congr 1
  ext r
  constructor
  · rintro ⟨⟨_, _⟩, ⟨⟨x, hxS, rfl⟩, ⟨y, hyT, rfl⟩⟩, rfl⟩
    refine ⟨(x, y), ⟨hxS, hyT⟩, ?_⟩
    dsimp only
    rw [← map_sub, ← neg_sub x y, map_neg, norm_neg]
  · rintro ⟨⟨x, y⟩, ⟨hxS, hyT⟩, rfl⟩
    refine ⟨(A x, A y), ⟨⟨x, hxS, rfl⟩, ⟨y, hyT, rfl⟩⟩, ?_⟩
    dsimp only
    rw [← map_sub, ← neg_sub x y, map_neg, norm_neg]

/-- Symmetric form of `setDist_image_image` using `‖A (x - y)‖` over `(x, y) ∈ S ×ˢ T`. -/
theorem setDist_image_image_symm (A : E →L[ℝ] E') (S T : Set E) :
    setDist (A '' S) (A '' T) =
      sInf ((fun p : E × E ↦ ‖A (p.1 - p.2)‖) '' (S ×ˢ T)) := by
  rw [setDist_image_image, image_norm_map_sub_eq_symm]

/-- **Attainment of the transformed-difference minimum**: for a polytope `C` and a proper nonempty
face `G` of `A '' C`, there exist `x ∈ F` and `y ∈ vertexComp C F` (`F := A ⁻¹' G ∩ C`) attaining
`‖A (y - x)‖ = sInf ((fun p ↦ ‖A (p.2 - p.1)‖) '' (F ×ˢ vertexComp C F))`. -/
theorem exists_mem_norm_map_sub_eq_sInf {C : Set E} (hC : Convex.IsPolytope C)
    {A : E →L[ℝ] E'} {G : Set E'} (hG : G ∈ nonemptyFaces (A '' C)) (hGD : G ⊂ A '' C) :
    ∃ x ∈ A ⁻¹' G ∩ C, ∃ y ∈ vertexComp C (A ⁻¹' G ∩ C),
      ‖A (y - x)‖ = sInf ((fun p : E × E ↦ ‖A (p.2 - p.1)‖) ''
        ((A ⁻¹' G ∩ C) ×ˢ vertexComp C (A ⁻¹' G ∩ C))) := by
  let F : Set E := A ⁻¹' G ∩ C
  have hF : F ∈ nonemptyFaces C := preimage_inter_mem_nonemptyFaces hG
  have hFC : F ⊂ C := preimage_inter_ssubset hGD
  have hFcomp : IsCompact F := (hC.of_isFace hF.1).isCompact
  have hVcomp : IsCompact (vertexComp C F) := isCompact_vertexComp hC F
  have hVne : (vertexComp C F).Nonempty := vertexComp_nonempty hC hF.1 hFC
  have hcont : Continuous (fun p : E × E ↦ ‖A (p.2 - p.1)‖) :=
    (A.continuous.comp (continuous_snd.sub continuous_fst)).norm
  obtain ⟨⟨x, y⟩, ⟨hxF, hyV⟩, hmin⟩ :=
    (hFcomp.prod hVcomp).exists_isMinOn (hF.2.prod hVne) hcont.continuousOn
  refine ⟨x, hxF, y, hyV, le_antisymm ?_
    (csInf_le (bddBelow_image_norm_map_sub A F (vertexComp C F)) ⟨(x, y), ⟨hxF, hyV⟩, rfl⟩)⟩
  rw [le_csInf_iff (bddBelow_image_norm_map_sub A F (vertexComp C F)) ((hF.2.prod hVne).image _)]
  rintro _ ⟨⟨x', y'⟩, ⟨hx', hy'⟩, rfl⟩
  exact hmin (a := (x', y')) ⟨hx', hy'⟩

/-- **Unconditional lower bound for transformed face distances**: for any polytope `C`, continuous
linear map `A : E →L[ℝ] E'`, and proper nonempty face `G` of `A '' C`,
$\min_{x \in F,\, y \in \mathcal{C}[F]} \|A(y - x)\| \le \mathrm{dist}(G, \mathcal{D}[G])$ where
$F = A^{-1}(G) \cap \mathcal{C}$ and $\mathcal{D} = A(\mathcal{C})$. -/
theorem sInf_norm_map_sub_le_setDist_image {C : Set E} (hC : Convex.IsPolytope C)
    {A : E →L[ℝ] E'} {G : Set E'} (hG : G ∈ nonemptyFaces (A '' C)) (hGD : G ⊂ A '' C) :
    sInf ((fun p : E × E ↦ ‖A (p.2 - p.1)‖) ''
      ((A ⁻¹' G ∩ C) ×ˢ vertexComp C (A ⁻¹' G ∩ C))) ≤
      setDist G (vertexComp (A '' C) G) := by
  rw [← setDist_image_image, image_preimage_inter_eq hG]
  exact setDist_mono Subset.rfl (vertexComp_image_subset hC A G) hG.2
    (vertexComp_nonempty (isPolytope_image hC A) hG.1 hGD)

/-- Symmetric form of `sInf_norm_map_sub_le_setDist_image` written with `‖A (x - y)‖`. -/
theorem sInf_norm_map_sub_symm_le_setDist_image {C : Set E} (hC : Convex.IsPolytope C)
    {A : E →L[ℝ] E'} {G : Set E'} (hG : G ∈ nonemptyFaces (A '' C)) (hGD : G ⊂ A '' C) :
    sInf ((fun p : E × E ↦ ‖A (p.1 - p.2)‖) ''
      ((A ⁻¹' G ∩ C) ×ˢ vertexComp C (A ⁻¹' G ∩ C))) ≤
      setDist G (vertexComp (A '' C) G) := by
  rw [← image_norm_map_sub_eq_symm]
  exact sInf_norm_map_sub_le_setDist_image hC hG hGD

/-- If `A` maps `C.extremePoints ℝ \ (A ⁻¹' G ∩ C)` into `vertexComp (A '' C) G`, then
`vertexComp (A '' C) G = A '' vertexComp C (A ⁻¹' G ∩ C)`. -/
theorem vertexComp_image_eq_of_subset_vertexComp {C : Set E} (hC : Convex.IsPolytope C)
    {A : E →L[ℝ] E'} {G : Set E'}
    (hsub : A '' (C.extremePoints ℝ \ (A ⁻¹' G ∩ C)) ⊆ vertexComp (A '' C) G) :
    vertexComp (A '' C) G = A '' vertexComp C (A ⁻¹' G ∩ C) := by
  refine Subset.antisymm (vertexComp_image_subset hC A G) ?_
  rw [vertexComp_def, clm_image_convexHull]
  exact convexHull_min hsub (convex_vertexComp (A '' C) G)

/-- Under vertex preservation `A '' C.extremePoints ℝ ⊆ (A '' C).extremePoints ℝ`, the
vertex-complement polytope satisfies $\mathcal{D}[G] = A(\mathcal{C}[F])$ for every `G : Set E'`
with $F = A^{-1}(G) \cap \mathcal{C}$. -/
theorem vertexComp_image_eq {C : Set E} (hC : Convex.IsPolytope C)
    {A : E →L[ℝ] E'} (hvert : A '' C.extremePoints ℝ ⊆ (A '' C).extremePoints ℝ) (G : Set E') :
    vertexComp (A '' C) G = A '' vertexComp C (A ⁻¹' G ∩ C) := by
  refine vertexComp_image_eq_of_subset_vertexComp hC ?_
  rintro _ ⟨v, ⟨hvExt, hvF⟩, rfl⟩
  exact subset_vertexComp ⟨hvert ⟨v, hvExt, rfl⟩,
    fun hAvG ↦ hvF ⟨hAvG, extremePoints_subset hvExt⟩⟩

/-- **Exact transformed face-distance identity (local vertex-complement hypothesis)**: if `G` is a
nonempty face of `A '' C` and `A '' (C.extremePoints ℝ \ F) ⊆ vertexComp (A '' C) G` where
`F = A ⁻¹' G ∩ C`, then
`setDist G (vertexComp (A '' C) G) = sInf ((fun p ↦ ‖A (p.2 - p.1)‖) '' (F ×ˢ vertexComp C F))`. -/
theorem setDist_image_eq_sInf_norm_map_sub_of_subset_vertexComp {C : Set E}
    (hC : Convex.IsPolytope C) {A : E →L[ℝ] E'} {G : Set E'}
    (hG : G ∈ nonemptyFaces (A '' C))
    (hsub : A '' (C.extremePoints ℝ \ (A ⁻¹' G ∩ C)) ⊆ vertexComp (A '' C) G) :
    setDist G (vertexComp (A '' C) G) =
      sInf ((fun p : E × E ↦ ‖A (p.2 - p.1)‖) ''
        ((A ⁻¹' G ∩ C) ×ˢ vertexComp C (A ⁻¹' G ∩ C))) := by
  rw [← setDist_image_image, image_preimage_inter_eq hG,
    ← vertexComp_image_eq_of_subset_vertexComp hC hsub]

/-- **Exact transformed face-distance identity under vertex preservation**: if
`A '' C.extremePoints ℝ ⊆ (A '' C).extremePoints ℝ` and `G` is a nonempty face of `A '' C`, then
`setDist G (vertexComp (A '' C) G)` equals the infimum of `‖A (y - x)‖` over `x ∈ A ⁻¹' G ∩ C` and
`y ∈ vertexComp C (A ⁻¹' G ∩ C)`. -/
theorem setDist_image_eq_sInf_norm_map_sub {C : Set E} (hC : Convex.IsPolytope C)
    {A : E →L[ℝ] E'} (hvert : A '' C.extremePoints ℝ ⊆ (A '' C).extremePoints ℝ)
    {G : Set E'} (hG : G ∈ nonemptyFaces (A '' C)) :
    setDist G (vertexComp (A '' C) G) =
      sInf ((fun p : E × E ↦ ‖A (p.2 - p.1)‖) ''
        ((A ⁻¹' G ∩ C) ×ˢ vertexComp C (A ⁻¹' G ∩ C))) := by
  rw [← setDist_image_image, image_preimage_inter_eq hG, ← vertexComp_image_eq hC hvert G]

/-- Symmetric form of `setDist_image_eq_sInf_norm_map_sub` written with `‖A (x - y)‖`. -/
theorem setDist_image_eq_sInf_norm_map_sub_symm {C : Set E} (hC : Convex.IsPolytope C)
    {A : E →L[ℝ] E'} (hvert : A '' C.extremePoints ℝ ⊆ (A '' C).extremePoints ℝ)
    {G : Set E'} (hG : G ∈ nonemptyFaces (A '' C)) :
    setDist G (vertexComp (A '' C) G) =
      sInf ((fun p : E × E ↦ ‖A (p.1 - p.2)‖) ''
        ((A ⁻¹' G ∩ C) ×ˢ vertexComp C (A ⁻¹' G ∩ C))) := by
  rw [setDist_image_eq_sInf_norm_map_sub hC hvert hG, image_norm_map_sub_eq_symm]

/-- Pointwise upper bound on `setDist G (vertexComp (A '' C) G)` under vertex preservation: for
any `x ∈ A ⁻¹' G ∩ C` and `y ∈ vertexComp C (A ⁻¹' G ∩ C)`,
`setDist G (vertexComp (A '' C) G) ≤ ‖A (y - x)‖`. -/
theorem setDist_image_le_norm_map_sub {C : Set E} (hC : Convex.IsPolytope C)
    {A : E →L[ℝ] E'} (hvert : A '' C.extremePoints ℝ ⊆ (A '' C).extremePoints ℝ)
    {G : Set E'} (hG : G ∈ nonemptyFaces (A '' C))
    {x y : E} (hx : x ∈ A ⁻¹' G ∩ C) (hy : y ∈ vertexComp C (A ⁻¹' G ∩ C)) :
    setDist G (vertexComp (A '' C) G) ≤ ‖A (y - x)‖ := by
  rw [setDist_image_eq_sInf_norm_map_sub hC hvert hG]
  exact csInf_le (bddBelow_image_norm_map_sub A _ _) ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- Greatest-lower-bound characterization of `setDist G (vertexComp (A '' C) G)` under vertex
preservation for a proper nonempty face `G ⊂ A '' C`. -/
theorem le_setDist_image_iff {C : Set E} (hC : Convex.IsPolytope C)
    {A : E →L[ℝ] E'} (hvert : A '' C.extremePoints ℝ ⊆ (A '' C).extremePoints ℝ)
    {G : Set E'} (hG : G ∈ nonemptyFaces (A '' C)) (hGD : G ⊂ A '' C) {c : ℝ} :
    c ≤ setDist G (vertexComp (A '' C) G) ↔
      ∀ x ∈ A ⁻¹' G ∩ C, ∀ y ∈ vertexComp C (A ⁻¹' G ∩ C), c ≤ ‖A (y - x)‖ := by
  let F : Set E := A ⁻¹' G ∩ C
  have hF : F ∈ nonemptyFaces C := preimage_inter_mem_nonemptyFaces hG
  have hVne : (vertexComp C F).Nonempty := vertexComp_nonempty hC hF.1 (preimage_inter_ssubset hGD)
  rw [setDist_image_eq_sInf_norm_map_sub hC hvert hG,
    le_csInf_iff (bddBelow_image_norm_map_sub A F (vertexComp C F)) ((hF.2.prod hVne).image _)]
  refine ⟨fun h x hx y hy ↦ h ‖A (y - x)‖ ⟨(x, y), ⟨hx, hy⟩, rfl⟩, ?_⟩
  rintro h _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact h x hx y hy

/-- Attainment of `setDist G (vertexComp (A '' C) G)` at a pair `(x, y) ∈ F ×ˢ vertexComp C F`
under vertex preservation for a proper nonempty face `G ⊂ A '' C`. -/
theorem exists_mem_norm_map_sub_eq_setDist_image {C : Set E} (hC : Convex.IsPolytope C)
    {A : E →L[ℝ] E'} (hvert : A '' C.extremePoints ℝ ⊆ (A '' C).extremePoints ℝ)
    {G : Set E'} (hG : G ∈ nonemptyFaces (A '' C)) (hGD : G ⊂ A '' C) :
    ∃ x ∈ A ⁻¹' G ∩ C, ∃ y ∈ vertexComp C (A ⁻¹' G ∩ C),
      ‖A (y - x)‖ = setDist G (vertexComp (A '' C) G) := by
  rw [setDist_image_eq_sInf_norm_map_sub hC hvert hG]
  exact exists_mem_norm_map_sub_eq_sInf hC hG hGD

/-- Combined properness and attained transformed-distance identity under vertex preservation for a
proper nonempty face `G ⊂ A '' C`. -/
theorem ssubset_and_setDist_image_eq_sInf_norm_map_sub {C : Set E} (hC : Convex.IsPolytope C)
    {A : E →L[ℝ] E'} (hvert : A '' C.extremePoints ℝ ⊆ (A '' C).extremePoints ℝ)
    {G : Set E'} (hG : G ∈ nonemptyFaces (A '' C)) (hGD : G ⊂ A '' C) :
    A ⁻¹' G ∩ C ⊂ C ∧
      setDist G (vertexComp (A '' C) G) =
        sInf ((fun p : E × E ↦ ‖A (p.2 - p.1)‖) ''
          ((A ⁻¹' G ∩ C) ×ˢ vertexComp C (A ⁻¹' G ∩ C))) ∧
      ∃ x ∈ A ⁻¹' G ∩ C, ∃ y ∈ vertexComp C (A ⁻¹' G ∩ C),
        ‖A (y - x)‖ = setDist G (vertexComp (A '' C) G) :=
  ⟨preimage_inter_ssubset hGD, setDist_image_eq_sInf_norm_map_sub hC hvert hG,
    exists_mem_norm_map_sub_eq_setDist_image hC hvert hG hGD⟩

/-- Linear-map wrapper for `setDist_image_eq_sInf_norm_map_sub` when `E` is finite-dimensional. -/
theorem setDist_image_linearMap_eq_sInf_norm_map_sub [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex.IsPolytope C)
    {A : E →ₗ[ℝ] E'} (hvert : A '' C.extremePoints ℝ ⊆ (A '' C).extremePoints ℝ)
    {G : Set E'} (hG : G ∈ nonemptyFaces (A '' C)) :
    setDist G (vertexComp (A '' C) G) =
      sInf ((fun p : E × E ↦ ‖A (p.2 - p.1)‖) ''
        ((A ⁻¹' G ∩ C) ×ˢ vertexComp C (A ⁻¹' G ∩ C))) :=
  setDist_image_eq_sInf_norm_map_sub hC (A := A.toContinuousLinearMap) hvert hG

end TransformedDistance

/-! ### Nonsingular linear transformations and operator-norm bounds -/

section NonsingularTransformations

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

private lemma extremePoints_equiv_image_subset_aux (A : E ≃L[ℝ] E') (C : Set E) :
    A '' C.extremePoints ℝ ⊆ (A '' C).extremePoints ℝ := by
  rintro _ ⟨v, ⟨hvC, hvExt⟩, rfl⟩
  refine ⟨⟨v, hvC, rfl⟩, ?_⟩
  rintro _ ⟨x, hxC, rfl⟩ _ ⟨y, hyC, rfl⟩ ⟨a, b, ha, hb, hab, hsum⟩
  congr 1
  refine hvExt hxC hyC ⟨a, b, ha, hb, hab, A.injective ?_⟩
  simpa [map_add, map_smul] using hsum

/-- A continuous linear equivalence `A : E ≃L[ℝ] E'` preserves extreme points exactly:
`(A '' C).extremePoints ℝ = A '' C.extremePoints ℝ`. -/
theorem extremePoints_equiv_image (A : E ≃L[ℝ] E') (C : Set E) :
    (A '' C).extremePoints ℝ = A '' C.extremePoints ℝ := by
  refine Subset.antisymm ?_ (extremePoints_equiv_image_subset_aux A C)
  intro w hw
  have hsymm : A.symm w ∈ (A.symm '' (A '' C)).extremePoints ℝ :=
    extremePoints_equiv_image_subset_aux A.symm (A '' C) ⟨w, hw, rfl⟩
  rw [image_image] at hsymm
  have hid : (fun x : E ↦ A.symm (A x)) '' C = C := by
    simp [ContinuousLinearEquiv.symm_apply_apply]
  rw [hid] at hsymm
  exact ⟨A.symm w, hsymm, A.apply_symm_apply w⟩

/-- For an injective map (such as `A : E ≃L[ℝ] E'`) and `F' ⊆ C`, `A ⁻¹' (A '' F') ∩ C = F'`. -/
theorem preimage_equiv_image_inter_eq (A : E ≃L[ℝ] E') {C F' : Set E} (hF' : F' ⊆ C) :
    A ⁻¹' (A '' F') ∩ C = F' := by
  rw [preimage_image_eq F' A.injective, inter_eq_left.mpr hF']

/-- Under `A : E ≃L[ℝ] E'`, for `F' ⊆ C`, `A '' F'` is a nonempty face of `A '' C` if and only if
`F'` is a nonempty face of `C`. -/
theorem equiv_image_mem_nonemptyFaces_iff (A : E ≃L[ℝ] E') {C F' : Set E} (hF' : F' ⊆ C) :
    A '' F' ∈ nonemptyFaces (A '' C) ↔ F' ∈ nonemptyFaces C := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpre := preimage_inter_mem_nonemptyFaces (A := (A : E →L[ℝ] E')) h
    simp only [ContinuousLinearEquiv.coe_coe] at hpre
    rwa [preimage_equiv_image_inter_eq A hF'] at hpre
  · have hCeq : A.symm '' (A '' C) = C := by
      rw [image_image]; simp [ContinuousLinearEquiv.symm_apply_apply]
    have hF'symm : F' ∈ nonemptyFaces ((A.symm : E' →L[ℝ] E) '' (A '' C)) := by
      simpa [ContinuousLinearEquiv.coe_coe, hCeq] using h
    have hpre := preimage_inter_mem_nonemptyFaces (A := (A.symm : E' →L[ℝ] E)) hF'symm
    have hinter : (A.symm : E' →L[ℝ] E) ⁻¹' F' ∩ (A '' C) = A '' F' := by
      refine Subset.antisymm ?_ ?_
      · rintro y ⟨hyF', ⟨x, _, rfl⟩⟩
        simp only [mem_preimage, ContinuousLinearEquiv.coe_coe, A.symm_apply_apply] at hyF'
        exact ⟨x, hyF', rfl⟩
      · rintro _ ⟨x, hxF', rfl⟩
        exact ⟨by simp [hxF'], ⟨x, hF' hxF', rfl⟩⟩
    rwa [hinter] at hpre

/-- If `G ∈ nonemptyFaces (A '' C)` (`A : E ≃L[ℝ] E'`) and `G' ∈ nonemptyFaces G`, then
`A ⁻¹' G' ∩ C ∈ nonemptyFaces (A ⁻¹' G ∩ C)`. -/
theorem preimage_inter_mem_nonemptyFaces_subface {A : E ≃L[ℝ] E'} {C : Set E} {G G' : Set E'}
    (hG : G ∈ nonemptyFaces (A '' C)) (hG' : G' ∈ nonemptyFaces G) :
    A ⁻¹' G' ∩ C ∈ nonemptyFaces (A ⁻¹' G ∩ C) := by
  let F : Set E := A ⁻¹' G ∩ C
  have hGF_eq : G = A '' F := (image_preimage_inter_eq (A := (A : E →L[ℝ] E')) hG).symm
  have hG'F : G' ∈ nonemptyFaces ((A : E →L[ℝ] E') '' F) := hGF_eq ▸ hG'
  have hpreF : A ⁻¹' G' ∩ F ∈ nonemptyFaces F :=
    preimage_inter_mem_nonemptyFaces (A := (A : E →L[ℝ] E')) hG'F
  have hinter_eq : A ⁻¹' G' ∩ C = A ⁻¹' G' ∩ F := by
    refine Subset.antisymm (fun x ⟨hxG', hxC⟩ ↦ ⟨hxG', hG'.1.subset hxG', hxC⟩)
      fun x ⟨hxG', hxF⟩ ↦ ⟨hxG', hxF.2⟩
  rwa [hinter_eq]

/-- If `G ∈ nonemptyFaces (A '' C)` (`A : E ≃L[ℝ] E'`) and `F' ∈ nonemptyFaces (A ⁻¹' G ∩ C)`,
then `A '' F' ∈ nonemptyFaces G`. -/
theorem equiv_image_mem_nonemptyFaces_subface {A : E ≃L[ℝ] E'} {C : Set E} {G : Set E'}
    {F' : Set E} (hG : G ∈ nonemptyFaces (A '' C)) (hF' : F' ∈ nonemptyFaces (A ⁻¹' G ∩ C)) :
    A '' F' ∈ nonemptyFaces G := by
  have hGF_eq : A '' (A ⁻¹' G ∩ C) = G := image_preimage_inter_eq (A := (A : E →L[ℝ] E')) hG
  rw [← hGF_eq]
  exact (equiv_image_mem_nonemptyFaces_iff A hF'.1.subset).mpr hF'

/-- For `A : E ≃L[ℝ] E'` and `G ∈ nonemptyFaces (A '' C)`, `G' ↦ A ⁻¹' G' ∩ C` restricts to a
bijection from `nonemptyFaces G` onto `nonemptyFaces (A ⁻¹' G ∩ C)`. -/
theorem bijOn_preimage_inter_nonemptyFaces {A : E ≃L[ℝ] E'} {C : Set E} {G : Set E'}
    (hG : G ∈ nonemptyFaces (A '' C)) :
    BijOn (fun G' : Set E' ↦ A ⁻¹' G' ∩ C) (nonemptyFaces G) (nonemptyFaces (A ⁻¹' G ∩ C)) := by
  refine ⟨fun _ hG' ↦ preimage_inter_mem_nonemptyFaces_subface hG hG', ?_, ?_⟩
  · intro G₁ hG₁ G₂ hG₂ heq
    dsimp only at heq
    have h₁ : A '' (A ⁻¹' G₁ ∩ C) = G₁ :=
      image_preimage_inter_eq_of_subset (hG₁.1.subset.trans hG.1.subset)
    have h₂ : A '' (A ⁻¹' G₂ ∩ C) = G₂ :=
      image_preimage_inter_eq_of_subset (hG₂.1.subset.trans hG.1.subset)
    rw [← h₁, ← h₂, heq]
  · intro F' hF'
    refine ⟨A '' F', equiv_image_mem_nonemptyFaces_subface hG hF', ?_⟩
    exact preimage_equiv_image_inter_eq A (hF'.1.subset.trans inter_subset_right)

/-- Explicit equivalence between `nonemptyFaces G` and `nonemptyFaces (A ⁻¹' G ∩ C)` induced by a
continuous linear equivalence `A : E ≃L[ℝ] E'`. -/
@[expose] def nonemptyFacesEquiv (A : E ≃L[ℝ] E') {C : Set E} {G : Set E'}
    (hG : G ∈ nonemptyFaces (A '' C)) :
    {G' : Set E' // G' ∈ nonemptyFaces G} ≃ {F' : Set E // F' ∈ nonemptyFaces (A ⁻¹' G ∩ C)} where
  toFun G' := ⟨A ⁻¹' G'.1 ∩ C, preimage_inter_mem_nonemptyFaces_subface hG G'.2⟩
  invFun F' := ⟨A '' F'.1, equiv_image_mem_nonemptyFaces_subface hG F'.2⟩
  left_inv G' := Subtype.ext <| Subset.antisymm
    (by rintro _ ⟨_, ⟨hxG, -⟩, rfl⟩; exact hxG)
    (fun y hyG ↦ by
      obtain ⟨x, hxC, rfl⟩ := hG.1.subset (G'.2.1.subset hyG)
      exact ⟨x, ⟨hyG, hxC⟩, rfl⟩)
  right_inv F' := Subtype.ext <|
    preimage_equiv_image_inter_eq A (F'.2.1.subset.trans inter_subset_right)

/-- Forward action of `nonemptyFacesEquiv` on underlying face sets. -/
@[simp, grind =]
theorem nonemptyFacesEquiv_apply_coe (A : E ≃L[ℝ] E') {C : Set E} {G : Set E'}
    (hG : G ∈ nonemptyFaces (A '' C)) (G' : {G' : Set E' // G' ∈ nonemptyFaces G}) :
    ((nonemptyFacesEquiv A hG G' : {F' : Set E // F' ∈ nonemptyFaces (A ⁻¹' G ∩ C)}) : Set E) =
      A ⁻¹' G'.1 ∩ C := rfl

/-- Inverse action of `nonemptyFacesEquiv` on underlying face sets. -/
@[simp, grind =]
theorem nonemptyFacesEquiv_symm_apply_coe (A : E ≃L[ℝ] E') {C : Set E} {G : Set E'}
    (hG : G ∈ nonemptyFaces (A '' C)) (F' : {F' : Set E // F' ∈ nonemptyFaces (A ⁻¹' G ∩ C)}) :
    ((nonemptyFacesEquiv A hG).symm F' : Set E') = A '' F'.1 := rfl

/-- Under `A : E ≃L[ℝ] E'`, for `G' ⊆ A '' C`, `G' ⊂ A '' C` holds if and only if
`A ⁻¹' G' ∩ C ⊂ C`. -/
theorem ssubset_equiv_image_iff (A : E ≃L[ℝ] E') {C : Set E} {G' : Set E'} (hG' : G' ⊆ A '' C) :
    G' ⊂ A '' C ↔ A ⁻¹' G' ∩ C ⊂ C := by
  refine ⟨preimage_inter_ssubset, fun hss ↦ ssubset_iff_subset_not_subset.mpr ⟨hG', fun hsub ↦ ?_⟩⟩
  refine hss.not_subset fun x hxC ↦ ⟨hsub ⟨x, hxC, rfl⟩, hxC⟩

/-- Under `A : E ≃L[ℝ] E'`, for `F' ⊆ C`, `A '' F' ⊂ A '' C` holds if and only if `F' ⊂ C`. -/
theorem equiv_image_ssubset_iff (A : E ≃L[ℝ] E') {C F' : Set E} (hF' : F' ⊆ C) :
    A '' F' ⊂ A '' C ↔ F' ⊂ C := by
  rw [ssubset_equiv_image_iff A (image_mono hF'), preimage_equiv_image_inter_eq A hF']

/-- A continuous linear equivalence preserves set nontriviality: `(A '' C).Nontrivial ↔
C.Nontrivial`. -/
theorem nontrivial_equiv_image_iff (A : E ≃L[ℝ] E') (C : Set E) :
    (A '' C).Nontrivial ↔ C.Nontrivial :=
  ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne⟩ ↦ ⟨x, hx, y, hy, fun hxy ↦ hne (congrArg A hxy)⟩,
    fun ⟨x, hx, y, hy, hne⟩ ↦ ⟨A x, ⟨x, hx, rfl⟩, A y, ⟨y, hy, rfl⟩, A.injective.ne hne⟩⟩

/-- Equivalence of the proper-or-nontrivial guard across `A : E ≃L[ℝ] E'` for `G ⊆ A '' C`. -/
theorem ssubset_or_nontrivial_equiv_image_iff (A : E ≃L[ℝ] E') {C : Set E} {G : Set E'}
    (hG : G ⊆ A '' C) :
    (G ⊂ A '' C ∨ (A '' C).Nontrivial) ↔ (A ⁻¹' G ∩ C ⊂ C ∨ C.Nontrivial) :=
  or_congr (ssubset_equiv_image_iff A hG) (nontrivial_equiv_image_iff A C)

/-- If `C` is nontrivial, the operator norm `‖(A : E →L[ℝ] E')‖` of any continuous linear
equivalence `A : E ≃L[ℝ] E'` is strictly positive. -/
theorem opNorm_pos_of_nontrivial (A : E ≃L[ℝ] E') {C : Set E} (hCn : C.Nontrivial) :
    0 < ‖(A : E →L[ℝ] E')‖ := by
  obtain ⟨x, -, y, -, hxy⟩ := hCn
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hAsub : A (x - y) ≠ 0 := fun h0 ↦ hsub (A.injective (by simpa using h0))
  have hpos : 0 < ‖(A : E →L[ℝ] E') (x - y)‖ := norm_pos_iff.mpr hAsub
  have hle : ‖(A : E →L[ℝ] E') (x - y)‖ ≤ ‖(A : E →L[ℝ] E')‖ * ‖x - y‖ :=
    (A : E →L[ℝ] E').le_opNorm (x - y)
  exact pos_of_mul_pos_left (hpos.trans_le hle) (norm_nonneg (x - y))

/-- If `C` is nontrivial, the inverse operator norm `‖(A.symm : E' →L[ℝ] E)‖` is strictly
positive. -/
theorem opNorm_symm_pos_of_nontrivial (A : E ≃L[ℝ] E') {C : Set E} (hCn : C.Nontrivial) :
    0 < ‖(A.symm : E' →L[ℝ] E)‖ :=
  opNorm_pos_of_nontrivial A.symm ((nontrivial_equiv_image_iff A C).mpr hCn)

/-- Under the standing guard `G ⊂ A '' C ∨ (A '' C).Nontrivial` for `G ∈ nonemptyFaces (A '' C)`,
both `‖(A : E →L[ℝ] E')‖` and `‖(A.symm : E' →L[ℝ] E)‖` are strictly positive. -/
theorem opNorm_pos_and_opNorm_symm_pos {A : E ≃L[ℝ] E'} {C : Set E} {G : Set E'}
    (hG : G ∈ nonemptyFaces (A '' C)) (h : G ⊂ A '' C ∨ (A '' C).Nontrivial) :
    0 < ‖(A : E →L[ℝ] E')‖ ∧ 0 < ‖(A.symm : E' →L[ℝ] E)‖ := by
  have hDn : (A '' C).Nontrivial :=
    h.elim (nontrivial_of_mem_nonemptyFaces_of_ssubset hG) id
  have hCn : C.Nontrivial := (nontrivial_equiv_image_iff A C).mp hDn
  exact ⟨opNorm_pos_of_nontrivial A hCn, opNorm_symm_pos_of_nontrivial A hCn⟩

/-- Per-face operator-norm lower bound: for a polytope `C`, `A : E ≃L[ℝ] E'`, and a proper
nonempty face `G'` of `A '' C`,
`setDist (A ⁻¹' G' ∩ C) (vertexComp C (A ⁻¹' G' ∩ C)) / ‖(A.symm : E' →L[ℝ] E)‖ ≤
setDist G' (vertexComp (A '' C) G')`. -/
theorem setDist_div_opNorm_symm_le_setDist_image {C : Set E} (hC : Convex.IsPolytope C)
    (A : E ≃L[ℝ] E') {G' : Set E'} (hG' : G' ∈ nonemptyFaces (A '' C)) (hG'D : G' ⊂ A '' C) :
    setDist (A ⁻¹' G' ∩ C) (vertexComp C (A ⁻¹' G' ∩ C)) / ‖(A.symm : E' →L[ℝ] E)‖ ≤
      setDist G' (vertexComp (A '' C) G') := by
  let F' : Set E := A ⁻¹' G' ∩ C
  have hsymm_pos : 0 < ‖(A.symm : E' →L[ℝ] E)‖ :=
    (opNorm_pos_and_opNorm_symm_pos hG' (Or.inl hG'D)).2
  have hvert : (A : E →L[ℝ] E') '' C.extremePoints ℝ ⊆ (A '' C).extremePoints ℝ :=
    (extremePoints_equiv_image A C).ge
  refine (le_setDist_image_iff hC hvert hG' hG'D).mpr fun x hx y hy ↦ ?_
  rw [div_le_iff₀ hsymm_pos]
  calc setDist F' (vertexComp C F')
      ≤ ‖x - y‖ := setDist_le_norm_sub hx hy
    _ = ‖y - x‖ := norm_sub_rev x y
    _ = ‖(A.symm : E' →L[ℝ] E) ((A : E →L[ℝ] E') (y - x))‖ := by
        simp [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply]
    _ ≤ ‖(A.symm : E' →L[ℝ] E)‖ * ‖(A : E →L[ℝ] E') (y - x)‖ :=
        (A.symm : E' →L[ℝ] E).le_opNorm _
    _ = ‖(A : E →L[ℝ] E') (y - x)‖ * ‖(A.symm : E' →L[ℝ] E)‖ := mul_comm _ _

/-- Per-face operator-norm upper bound: for a polytope `C`, `A : E ≃L[ℝ] E'`, and a proper
nonempty face `G'` of `A '' C`,
`setDist G' (vertexComp (A '' C) G') ≤
‖(A : E →L[ℝ] E')‖ * setDist (A ⁻¹' G' ∩ C) (vertexComp C (A ⁻¹' G' ∩ C))`. -/
theorem setDist_image_le_opNorm_mul_setDist {C : Set E} (hC : Convex.IsPolytope C)
    (A : E ≃L[ℝ] E') {G' : Set E'} (hG' : G' ∈ nonemptyFaces (A '' C)) (hG'D : G' ⊂ A '' C) :
    setDist G' (vertexComp (A '' C) G') ≤
      ‖(A : E →L[ℝ] E')‖ * setDist (A ⁻¹' G' ∩ C) (vertexComp C (A ⁻¹' G' ∩ C)) := by
  let F' : Set E := A ⁻¹' G' ∩ C
  have hF' : F' ∈ nonemptyFaces C := preimage_inter_mem_nonemptyFaces (A := (A : E →L[ℝ] E')) hG'
  have hF'C : F' ⊂ C := preimage_inter_ssubset hG'D
  have hvert : (A : E →L[ℝ] E') '' C.extremePoints ℝ ⊆ (A '' C).extremePoints ℝ :=
    (extremePoints_equiv_image A C).ge
  obtain ⟨x, hxF', y, hyV, hxy⟩ := exists_mem_norm_sub_eq_setDist_of_isCompact
    (hC.of_isFace hF'.1).isCompact hF'.2 (isCompact_vertexComp hC F')
    (vertexComp_nonempty hC hF'.1 hF'C)
  calc setDist G' (vertexComp (A '' C) G')
      ≤ ‖(A : E →L[ℝ] E') (y - x)‖ := setDist_image_le_norm_map_sub hC hvert hG' hxF' hyV
    _ ≤ ‖(A : E →L[ℝ] E')‖ * ‖y - x‖ := (A : E →L[ℝ] E').le_opNorm (y - x)
    _ = ‖(A : E →L[ℝ] E')‖ * ‖x - y‖ := by rw [norm_sub_rev]
    _ = ‖(A : E →L[ℝ] E')‖ * setDist F' (vertexComp C F') := by rw [hxy]

section FiniteDimensionalEquiv

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

omit [FiniteDimensional ℝ E] in
/-- **Operator-norm lower bound on `facialDistFrom`**: for a polytope `C`, `A : E ≃L[ℝ] E'`, and
`G ∈ nonemptyFaces (A '' C)` with `G ⊂ A '' C ∨ (A '' C).Nontrivial`,
$\Phi(F, \mathcal{C}) / \|A^{-1}\| \le \Phi(G, A(\mathcal{C}))$ where $F = A^{-1}(G) \cap
\mathcal{C}$. -/
theorem facialDistFrom_div_opNorm_symm_le {C : Set E} (hC : Convex.IsPolytope C)
    (A : E ≃L[ℝ] E') {G : Set E'} (hG : G ∈ nonemptyFaces (A '' C))
    (h : G ⊂ A '' C ∨ (A '' C).Nontrivial) :
    facialDistFrom (A ⁻¹' G ∩ C) C / ‖(A.symm : E' →L[ℝ] E)‖ ≤ facialDistFrom G (A '' C) := by
  have hD : Convex.IsPolytope (A '' C) := isPolytope_image hC (A : E →L[ℝ] E')
  have hsymm_nn : 0 ≤ ‖(A.symm : E' →L[ℝ] E)‖ := norm_nonneg _
  refine (le_facialDistFrom_iff_of_isPolytope hD hG h).mpr fun G' hG'G hG'D ↦ ?_
  have hG'face : G' ∈ nonemptyFaces (A '' C) := mem_nonemptyFaces_trans hD hG hG'G
  have hF'F : A ⁻¹' G' ∩ C ∈ nonemptyFaces (A ⁻¹' G ∩ C) :=
    preimage_inter_mem_nonemptyFaces_subface hG hG'G
  have hF'C : A ⁻¹' G' ∩ C ⊂ C := preimage_inter_ssubset hG'D
  calc facialDistFrom (A ⁻¹' G ∩ C) C / ‖(A.symm : E' →L[ℝ] E)‖
      ≤ setDist (A ⁻¹' G' ∩ C) (vertexComp C (A ⁻¹' G' ∩ C)) / ‖(A.symm : E' →L[ℝ] E)‖ :=
        div_le_div_of_nonneg_right (facialDistFrom_le_setDist hF'F hF'C) hsymm_nn
    _ ≤ setDist G' (vertexComp (A '' C) G') :=
        setDist_div_opNorm_symm_le_setDist_image hC A hG'face hG'D

/-- **Operator-norm upper bound on `facialDistFrom`**: for a polytope `C`, `A : E ≃L[ℝ] E'`, and
`G ∈ nonemptyFaces (A '' C)` with `G ⊂ A '' C ∨ (A '' C).Nontrivial`,
$\Phi(G, A(\mathcal{C})) \le \|A\| \, \Phi(F, \mathcal{C})$ where $F = A^{-1}(G) \cap \mathcal{C}$.
-/
theorem facialDistFrom_image_le_opNorm_mul {C : Set E} (hC : Convex.IsPolytope C)
    (A : E ≃L[ℝ] E') {G : Set E'} (hG : G ∈ nonemptyFaces (A '' C))
    (h : G ⊂ A '' C ∨ (A '' C).Nontrivial) :
    facialDistFrom G (A '' C) ≤ ‖(A : E →L[ℝ] E')‖ * facialDistFrom (A ⁻¹' G ∩ C) C := by
  let F : Set E := A ⁻¹' G ∩ C
  have hF : F ∈ nonemptyFaces C := preimage_inter_mem_nonemptyFaces (A := (A : E →L[ℝ] E')) hG
  have hF_or : F ⊂ C ∨ C.Nontrivial :=
    (ssubset_or_nontrivial_equiv_image_iff A hG.1.subset).mp h
  obtain ⟨F', hF'F, hF'C, hF'eq⟩ := exists_mem_properNonemptyFaces_eq_facialDistFrom hC hF hF_or
  have hG'G : A '' F' ∈ nonemptyFaces G := equiv_image_mem_nonemptyFaces_subface hG hF'F
  have hG'D : A '' F' ⊂ A '' C := (equiv_image_ssubset_iff A hF'C.subset).mpr hF'C
  have hD : Convex.IsPolytope (A '' C) := isPolytope_image hC (A : E →L[ℝ] E')
  have hG'face : A '' F' ∈ nonemptyFaces (A '' C) := mem_nonemptyFaces_trans hD hG hG'G
  have hpre : A ⁻¹' (A '' F') ∩ C = F' := preimage_equiv_image_inter_eq A hF'C.subset
  calc facialDistFrom G (A '' C)
      ≤ setDist (A '' F') (vertexComp (A '' C) (A '' F')) := facialDistFrom_le_setDist hG'G hG'D
    _ ≤ ‖(A : E →L[ℝ] E')‖ * setDist (A ⁻¹' (A '' F') ∩ C)
          (vertexComp C (A ⁻¹' (A '' F') ∩ C)) :=
        setDist_image_le_opNorm_mul_setDist hC A hG'face hG'D
    _ = ‖(A : E →L[ℝ] E')‖ * facialDistFrom F C := by rw [hpre, hF'eq]

/-- **Two-sided operator-norm bounds for `facialDistFrom` under a nonsingular linear map**: for a
polytope `C`, `A : E ≃L[ℝ] E'`, and `G ∈ nonemptyFaces (A '' C)` with
`G ⊂ A '' C ∨ (A '' C).Nontrivial`, setting `F := A ⁻¹' G ∩ C`,
$\Phi(F, \mathcal{C}) / \|A^{-1}\| \le \Phi(G, A(\mathcal{C})) \le \|A\| \, \Phi(F, \mathcal{C})$.
-/
theorem facialDistFrom_div_opNorm_symm_le_and_le_opNorm_mul {C : Set E}
    (hC : Convex.IsPolytope C) (A : E ≃L[ℝ] E') {G : Set E'}
    (hG : G ∈ nonemptyFaces (A '' C)) (h : G ⊂ A '' C ∨ (A '' C).Nontrivial) :
    facialDistFrom (A ⁻¹' G ∩ C) C / ‖(A.symm : E' →L[ℝ] E)‖ ≤ facialDistFrom G (A '' C) ∧
      facialDistFrom G (A '' C) ≤ ‖(A : E →L[ℝ] E')‖ * facialDistFrom (A ⁻¹' G ∩ C) C :=
  ⟨facialDistFrom_div_opNorm_symm_le hC A hG h, facialDistFrom_image_le_opNorm_mul hC A hG h⟩

/-- Variant of `facialDistFrom_div_opNorm_symm_le_and_le_opNorm_mul` phrased with the preimage
non-degeneracy guard `A ⁻¹' G ∩ C ⊂ C ∨ C.Nontrivial`. -/
theorem facialDistFrom_div_opNorm_symm_le_and_le_opNorm_mul_of_preimage {C : Set E}
    (hC : Convex.IsPolytope C) (A : E ≃L[ℝ] E') {G : Set E'}
    (hG : G ∈ nonemptyFaces (A '' C)) (h : A ⁻¹' G ∩ C ⊂ C ∨ C.Nontrivial) :
    facialDistFrom (A ⁻¹' G ∩ C) C / ‖(A.symm : E' →L[ℝ] E)‖ ≤ facialDistFrom G (A '' C) ∧
      facialDistFrom G (A '' C) ≤ ‖(A : E →L[ℝ] E')‖ * facialDistFrom (A ⁻¹' G ∩ C) C :=
  facialDistFrom_div_opNorm_symm_le_and_le_opNorm_mul hC A hG
    ((ssubset_or_nontrivial_equiv_image_iff A hG.1.subset).mpr h)

omit [FiniteDimensional ℝ E] in
/-- Global operator-norm lower bound on `facialDist`: for any nontrivial polytope `C` and
`A : E ≃L[ℝ] E'`, $\Phi(\mathcal{C}) / \|A^{-1}\| \le \Phi(A(\mathcal{C}))$. -/
theorem facialDist_div_opNorm_symm_le {C : Set E} (hC : Convex.IsPolytope C)
    (hCn : C.Nontrivial) (A : E ≃L[ℝ] E') :
    facialDist C / ‖(A.symm : E' →L[ℝ] E)‖ ≤ facialDist (A '' C) := by
  have hDn : (A '' C).Nontrivial := (nontrivial_equiv_image_iff A C).mpr hCn
  have hG : A '' C ∈ nonemptyFaces (A '' C) := self_mem_nonemptyFaces hDn.nonempty
  have hpre : A ⁻¹' (A '' C) ∩ C = C := preimage_equiv_image_inter_eq A Subset.rfl
  rw [facialDist_def, facialDist_def]
  simpa [hpre] using facialDistFrom_div_opNorm_symm_le hC A hG (Or.inr hDn)

/-- Global operator-norm upper bound on `facialDist`: for any nontrivial polytope `C` and
`A : E ≃L[ℝ] E'`, $\Phi(A(\mathcal{C})) \le \|A\| \, \Phi(\mathcal{C})$. -/
theorem facialDist_image_le_opNorm_mul {C : Set E} (hC : Convex.IsPolytope C)
    (hCn : C.Nontrivial) (A : E ≃L[ℝ] E') :
    facialDist (A '' C) ≤ ‖(A : E →L[ℝ] E')‖ * facialDist C := by
  have hDn : (A '' C).Nontrivial := (nontrivial_equiv_image_iff A C).mpr hCn
  have hG : A '' C ∈ nonemptyFaces (A '' C) := self_mem_nonemptyFaces hDn.nonempty
  have hpre : A ⁻¹' (A '' C) ∩ C = C := preimage_equiv_image_inter_eq A Subset.rfl
  rw [facialDist_def, facialDist_def]
  simpa [hpre] using facialDistFrom_image_le_opNorm_mul hC A hG (Or.inr hDn)

/-- **Two-sided operator-norm bounds for global `facialDist` under a nonsingular linear map**: for
any nontrivial polytope `C` and `A : E ≃L[ℝ] E'`,
$\Phi(\mathcal{C}) / \|A^{-1}\| \le \Phi(A(\mathcal{C})) \le \|A\| \, \Phi(\mathcal{C})$. -/
theorem facialDist_div_opNorm_symm_le_and_le_opNorm_mul {C : Set E} (hC : Convex.IsPolytope C)
    (hCn : C.Nontrivial) (A : E ≃L[ℝ] E') :
    facialDist C / ‖(A.symm : E' →L[ℝ] E)‖ ≤ facialDist (A '' C) ∧
      facialDist (A '' C) ≤ ‖(A : E →L[ℝ] E')‖ * facialDist C :=
  ⟨facialDist_div_opNorm_symm_le hC hCn A, facialDist_image_le_opNorm_mul hC hCn A⟩

/-- `LinearEquiv` convenience wrapper for `facialDistFrom_div_opNorm_symm_le_and_le_opNorm_mul` in
finite dimensions via `LinearEquiv.toContinuousLinearEquiv`. -/
theorem facialDistFrom_linearEquiv_bounds {C : Set E} (hC : Convex.IsPolytope C)
    (A : E ≃ₗ[ℝ] E') {G : Set E'} (hG : G ∈ nonemptyFaces (A '' C))
    (h : G ⊂ A '' C ∨ (A '' C).Nontrivial) :
    facialDistFrom (A ⁻¹' G ∩ C) C / ‖A.symm.toLinearMap.toContinuousLinearMap‖ ≤
        facialDistFrom G (A '' C) ∧
      facialDistFrom G (A '' C) ≤
        ‖A.toLinearMap.toContinuousLinearMap‖ * facialDistFrom (A ⁻¹' G ∩ C) C :=
  facialDistFrom_div_opNorm_symm_le_and_le_opNorm_mul hC A.toContinuousLinearEquiv hG h

/-- `LinearEquiv` convenience wrapper for `facialDist_div_opNorm_symm_le_and_le_opNorm_mul` in
finite dimensions. -/
theorem facialDist_linearEquiv_bounds {C : Set E} (hC : Convex.IsPolytope C)
    (hCn : C.Nontrivial) (A : E ≃ₗ[ℝ] E') :
    facialDist C / ‖A.symm.toLinearMap.toContinuousLinearMap‖ ≤ facialDist (A '' C) ∧
      facialDist (A '' C) ≤ ‖A.toLinearMap.toContinuousLinearMap‖ * facialDist C :=
  facialDist_div_opNorm_symm_le_and_le_opNorm_mul hC hCn A.toContinuousLinearEquiv

end FiniteDimensionalEquiv

end NonsingularTransformations

/-! ### Counterexample to equality in the general singular case -/

section Counterexample

private lemma convex_eq_or_lt_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] ℝ) (v : V) : Convex ℝ {x : V | x = v ∨ f x < f v} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  rcases hx with rfl | hfx
  · rcases hy with rfl | hfy
    · left; rw [← add_smul, hab, one_smul]
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · left; have ha1 : a = 1 := by linarith
        rw [ha1, one_smul, zero_smul, add_zero]
      · right; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have ha_eq : a * f x = (1 - b) * f x := by rw [show a = 1 - b by linarith]
        linarith [mul_lt_mul_of_pos_left hfy hb_pos]
  · rcases hy with rfl | hfy
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · left; have hb1 : b = 1 := by linarith
        rw [hb1, zero_smul, one_smul, zero_add]
      · right; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hb_eq : b * f y = (1 - a) * f y := by rw [show b = 1 - a by linarith]
        linarith [mul_lt_mul_of_pos_left hfx ha_pos]
    · right; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · have h1 : a * f x < a * f v := mul_lt_mul_of_pos_left hfx ha_pos
        have h2 : b * f y ≤ b * f v := mul_le_mul_of_nonneg_left hfy.le hb
        have h3 : a * f v + b * f v = f v := by rw [← add_mul, hab, one_mul]
        linarith

private lemma mem_extremePoints_and_active_eq_singleton {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Set V} {v : V} (hvS : v ∈ S) (f : V →ₗ[ℝ] ℝ)
    (hstrict : ∀ w ∈ S, w = v ∨ f w < f v) :
    v ∈ (convexHull ℝ S).extremePoints ℝ ∧
      {x ∈ convexHull ℝ S | f x = f v} = {v} := by
  have hsub : convexHull ℝ S ⊆ {x : V | x = v ∨ f x < f v} :=
    convexHull_min hstrict (convex_eq_or_lt_linear f v)
  have hvC : v ∈ convexHull ℝ S := subset_convexHull ℝ S hvS
  refine ⟨⟨hvC, fun x hxC y hyC ⟨a, b, ha, hb, hab, hsum⟩ ↦ ?_⟩, ?_⟩
  · rcases hsub hxC with rfl | hfx
    · rfl
    · exfalso
      have hfy_le : f y ≤ f v := (hsub hyC).elim (fun h ↦ h ▸ le_rfl) le_of_lt
      have hfv := congrArg f hsum
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hfv
      have h1 : a * f x < a * f v := mul_lt_mul_of_pos_left hfx ha
      have h2 : b * f y ≤ b * f v := mul_le_mul_of_nonneg_left hfy_le hb.le
      have h3 : a * f v + b * f v = f v := by rw [← add_mul, hab, one_mul]
      linarith
  · refine Subset.antisymm (fun x ⟨hxC, hfx⟩ ↦ ?_)
      (singleton_subset_iff.mpr ⟨hvC, rfl⟩)
    rcases hsub hxC with rfl | hlt
    · exact mem_singleton _
    · exact False.elim (hlt.ne hfx)

private lemma fin1_norm_eq (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  have hsq : ‖z‖ ^ 2 = |z 0| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg z) (abs_nonneg (z 0))).mp hsq

/-- **Counterexample without vertex preservation**: on `E = EuclideanSpace ℝ (Fin 2)` and
`E' = EuclideanSpace ℝ (Fin 1)` with Euclidean norms, let `v₀ = !₂[0, 0]`, `v₁ = !₂[1/2, 1]`,
`v₂ = !₂[1, 0]`, `C = convexHull ℝ {v₀, v₁, v₂}`, and `A x = EuclideanSpace.single 0 (x 0)`.
Then `C` is a convex polytope with extreme points `{v₀, v₁, v₂}`, `G = {0}` is a proper nonempty
face of `D = A '' C` with preimage face `F = A ⁻¹' G ∩ C = {v₀}`, yet
`setDist G (vertexComp D G) = 1` whereas
`sInf ((fun p ↦ ‖A (p.2 - p.1)‖) '' (F ×ˢ vertexComp C F)) = 1 / 2 < 1`. -/
theorem lemma_transformed_part_c_counterexample :
    let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
    let v₁ : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 1]
    let v₂ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let C : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {v₀, v₁, v₂}
    ∃ A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1),
      (∀ x, A x = EuclideanSpace.single 0 (x 0)) ∧
      let D : Set (EuclideanSpace ℝ (Fin 1)) := A '' C
      let G : Set (EuclideanSpace ℝ (Fin 1)) := {0}
      let F : Set (EuclideanSpace ℝ (Fin 2)) := A ⁻¹' G ∩ C
      Convex.IsPolytope C ∧
      C.extremePoints ℝ = {v₀, v₁, v₂} ∧
      G ∈ nonemptyFaces D ∧
      G ⊂ D ∧
      F = {v₀} ∧
      setDist G (vertexComp D G) = 1 ∧
      sInf ((fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖A (p.2 - p.1)‖) ''
        (F ×ˢ vertexComp C F)) = 1 / 2 ∧
      sInf ((fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖A (p.2 - p.1)‖) ''
        (F ×ˢ vertexComp C F)) < setDist G (vertexComp D G) ∧
      ¬ (A '' C.extremePoints ℝ ⊆ D.extremePoints ℝ) := by
  classical
  dsimp only
  let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
  let v₁ : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 1]
  let v₂ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let C : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {v₀, v₁, v₂}
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight e₁
  have hA_apply (x : EuclideanSpace ℝ (Fin 2)) : A x = EuclideanSpace.single 0 (x 0) := by
    ext i; fin_cases i
    simp [A, e₁]
  have hA_coord (x : EuclideanSpace ℝ (Fin 2)) : (A x) 0 = x 0 := by
    rw [hA_apply]; simp
  refine ⟨A, hA_apply, ?_⟩
  let D : Set (EuclideanSpace ℝ (Fin 1)) := A '' C
  let G : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let F : Set (EuclideanSpace ℝ (Fin 2)) := A ⁻¹' G ∩ C
  have hv₀0 : v₀ 0 = 0 := rfl
  have hv₀1 : v₀ 1 = 0 := rfl
  have hv₁0 : v₁ 0 = 1 / 2 := rfl
  have hv₁1 : v₁ 1 = 1 := rfl
  have hv₂0 : v₂ 0 = 1 := rfl
  have hv₂1 : v₂ 1 = 0 := rfl
  have hCpoly : Convex.IsPolytope C :=
    Convex.isPolytope_iff.mpr ⟨{v₀, v₁, v₂}, by simp [C]⟩
  have hf₀ := mem_extremePoints_and_active_eq_singleton
    (S := ({v₀, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))))
    (mem_insert v₀ _) (-EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2)) (by
      rintro w (rfl | rfl | rfl)
      · left; rfl
      · right; simp [hv₀0, hv₁0]
      · right; simp [hv₀0, hv₂0])
  have hf₁ := mem_extremePoints_and_active_eq_singleton
    (S := ({v₀, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))))
    (mem_insert_of_mem v₀ (mem_insert v₁ _)) (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)) (by
      rintro w (rfl | rfl | rfl)
      · right; simp [hv₀1, hv₁1]
      · left; rfl
      · right; simp [hv₂1, hv₁1])
  have hf₂ := mem_extremePoints_and_active_eq_singleton
    (S := ({v₀, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))))
    (mem_insert_of_mem v₀ (mem_insert_of_mem v₁ (mem_singleton v₂)))
    ((2 : ℝ) • EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2) -
      EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)) (by
      rintro w (rfl | rfl | rfl)
      · right; simp [hv₀0, hv₀1, hv₂0, hv₂1]
      · right; simp [hv₁0, hv₁1, hv₂0, hv₂1]
      · left; rfl)
  have hCext : C.extremePoints ℝ = {v₀, v₁, v₂} :=
    Subset.antisymm extremePoints_convexHull_subset (by
      rintro w (rfl | rfl | rfl)
      · exact hf₀.1
      · exact hf₁.1
      · exact hf₂.1)
  have hFeq : F = {v₀} := by
    rw [← hf₀.2]
    ext x
    simp only [F, G, C, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
      LinearMap.neg_apply, EuclideanSpace.projₗ, PiLp.projₗ_apply, hv₀0, neg_zero, neg_eq_zero]
    refine ⟨fun ⟨hAx, hxC⟩ ↦ ⟨hxC, ?_⟩, fun ⟨hxC, hx0⟩ ↦ ⟨?_, hxC⟩⟩
    · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hAx
      simpa [hA_coord] using h0
    · rw [hA_apply, hx0]; ext i; fin_cases i; simp
  have hAv₀ : A v₀ = 0 := by
    rw [hA_apply, hv₀0]; ext i; fin_cases i; simp
  have hAv₁ : A v₁ = (1 / 2 : ℝ) • e₁ := by
    rw [hA_apply, hv₁0]; ext i; fin_cases i; simp [e₁]
  have hAv₂ : A v₂ = e₁ := by
    rw [hA_apply, hv₂0]
  have hDeq : D = convexHull ℝ {0, e₁} := by
    have hDimg : D = convexHull ℝ (A '' {v₀, v₁, v₂}) :=
      (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)).image_convexHull _
    rw [hDimg]
    refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
      (convexHull_mono ?_)
    · rintro _ ⟨w, rfl | rfl | rfl, rfl⟩
      · rw [hAv₀]; exact subset_convexHull ℝ _ (mem_insert 0 _)
      · rw [hAv₁]
        have hmid : (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) + (1 / 2 : ℝ) • e₁ ∈
            convexHull ℝ ({0, e₁} : Set (EuclideanSpace ℝ (Fin 1))) :=
          (convex_convexHull ℝ _ ) (subset_convexHull ℝ _ (mem_insert 0 _))
            (subset_convexHull ℝ _ (mem_insert_of_mem 0 (mem_singleton e₁)))
            (by norm_num) (by norm_num) (by norm_num)
        simpa using hmid
      · rw [hAv₂]; exact subset_convexHull ℝ _ (mem_insert_of_mem 0 (mem_singleton e₁))
    · rintro z (rfl | rfl)
      · exact ⟨v₀, mem_insert v₀ _, hAv₀⟩
      · exact ⟨v₂, mem_insert_of_mem v₀ (mem_insert_of_mem v₁ (mem_singleton v₂)), hAv₂⟩
  have hDpoly : Convex.IsPolytope D := isPolytope_image hCpoly A
  have he₁_0 : e₁ 0 = 1 := by simp [e₁]
  have hDext0 := (mem_extremePoints_and_active_eq_singleton
    (S := ({0, e₁} : Set (EuclideanSpace ℝ (Fin 1))))
    (mem_insert 0 _) (-EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 1)) (by
      rintro w (rfl | rfl)
      · left; rfl
      · right; simp [he₁_0])).1
  have hDext1 := (mem_extremePoints_and_active_eq_singleton
    (S := ({0, e₁} : Set (EuclideanSpace ℝ (Fin 1))))
    (mem_insert_of_mem 0 (mem_singleton e₁)) (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 1)) (by
      rintro w (rfl | rfl)
      · right; simp [he₁_0]
      · left; rfl)).1
  have hDext : D.extremePoints ℝ = {0, e₁} := by
    rw [hDeq]
    exact Subset.antisymm extremePoints_convexHull_subset (by
      rintro w (rfl | rfl)
      · exact hDext0
      · exact hDext1)
  have hnot_vert : ¬ (A '' C.extremePoints ℝ ⊆ D.extremePoints ℝ) := fun hsub ↦ by
    have hmem : A v₁ ∈ D.extremePoints ℝ := hsub ⟨v₁, hf₁.1, rfl⟩
    rw [hDext, mem_insert_iff, mem_singleton_iff] at hmem
    rcases hmem with h0 | h1
    · have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h0
      norm_num [hA_coord, hv₁0] at this
    · have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h1
      norm_num [hA_coord, hv₁0, he₁_0] at this
  have hGface : G ∈ nonemptyFaces D :=
    singleton_mem_nonemptyFaces_of_mem_extremePoints hDpoly (hDext ▸ mem_insert 0 {e₁})
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h0
    norm_num [he₁_0] at this
  have hGD : G ⊂ D := ssubset_iff_subset_not_subset.mpr ⟨hGface.1.subset, fun hsub ↦
    he₁_ne (mem_singleton_iff.mp (hsub (hDeq ▸ subset_convexHull ℝ _
      (mem_insert_of_mem 0 (mem_singleton e₁)))))⟩
  have hVD : vertexComp D G = {e₁} := by
    rw [vertexComp_def, hDext]
    have hsdiff : ({0, e₁} : Set (EuclideanSpace ℝ (Fin 1))) \ {0} = {e₁} := by
      ext z
      simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ False.elim (h2 h)) id,
        fun h ↦ ⟨Or.inr h, h ▸ he₁_ne⟩⟩
    rw [hsdiff, convexHull_singleton]
  have hdistD : setDist G (vertexComp D G) = 1 := by
    rw [hVD, setDist_singleton, fin1_norm_eq]
    simp [he₁_0]
  have hv₁_ne : v₁ ≠ v₀ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    norm_num [hv₁0, hv₀0] at this
  have hv₂_ne : v₂ ≠ v₀ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    norm_num [hv₂0, hv₀0] at this
  have hVC : vertexComp C F = convexHull ℝ {v₁, v₂} := by
    rw [vertexComp_def, hCext, hFeq]
    congr 1
    ext x
    simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ False.elim (h2 h)) id, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), hv₁_ne⟩
    · exact ⟨Or.inr (Or.inr rfl), hv₂_ne⟩
  have hy_ge : ∀ y ∈ vertexComp C F, (1 / 2 : ℝ) ≤ y 0 := by
    rw [hVC]
    refine convexHull_min ?_
      ((convex_Ici (1 / 2 : ℝ)).linear_preimage (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2)))
    rintro y (rfl | rfl)
    · change (1 / 2 : ℝ) ≤ v₁ 0; norm_num [hv₁0]
    · change (1 / 2 : ℝ) ≤ v₂ 0; norm_num [hv₂0]
  have hv₀F : v₀ ∈ F := by rw [hFeq]; exact mem_singleton v₀
  have hv₁VC : v₁ ∈ vertexComp C F := by rw [hVC]; exact subset_convexHull ℝ _ (mem_insert v₁ _)
  have hval_v₁ : ‖A (v₁ - v₀)‖ = 1 / 2 := by
    rw [fin1_norm_eq, hA_coord]
    change |v₁ 0 - v₀ 0| = 1 / 2
    norm_num [hv₁0, hv₀0]
  let S_inf : Set ℝ :=
    (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖A (p.2 - p.1)‖) ''
      (F ×ˢ vertexComp C F)
  have hmin_eq : sInf S_inf = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · exact hval_v₁ ▸ csInf_le (bddBelow_image_norm_map_sub A F (vertexComp C F))
        ⟨(v₀, v₁), ⟨hv₀F, hv₁VC⟩, rfl⟩
    · rw [le_csInf_iff (bddBelow_image_norm_map_sub A F (vertexComp C F))
        ⟨‖A (v₁ - v₀)‖, (v₀, v₁), ⟨hv₀F, hv₁VC⟩, rfl⟩]
      rintro _ ⟨⟨x, y⟩, ⟨hxF, hyV⟩, rfl⟩
      have hx_eq : x = v₀ := by rwa [hFeq, mem_singleton_iff] at hxF
      subst hx_eq
      dsimp only
      rw [fin1_norm_eq, hA_coord]
      have hy0 : (1 / 2 : ℝ) ≤ y 0 := hy_ge y hyV
      change (1 / 2 : ℝ) ≤ |y 0 - v₀ 0|
      rw [hv₀0, sub_zero, abs_of_nonneg (by linarith)]
      exact hy0
  exact ⟨hCpoly, hCext, hGface, hGD, hFeq, hdistD, hmin_eq,
    by rw [hmin_eq, hdistD]; norm_num, hnot_vert⟩

end Counterexample

end Papers.arxiv_2608_28971
