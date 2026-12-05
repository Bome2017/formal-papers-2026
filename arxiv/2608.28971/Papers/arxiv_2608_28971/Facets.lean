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

public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import Papers.arxiv_2608_28971.Preliminaries

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Facet-Exposing Directions and Facial Distance Lower Bounds

Theory of face-exposing and facet-exposing directions, translation-invariant exposing gaps,
active and incident facet index sets, and dual-norm / harmonic lower bounds on the facial distance
of convex polytopes in finite-dimensional real normed and inner-product spaces:

- **Face-exposing directions and gaps**: `IsFaceExposingDir`, `IsFacetExposingDir`, and
  $\sigma(\mathbf{a}) = \min_{\mathbf{v} \in \mathrm{vert}(\mathcal{C}) \setminus F}
  \langle \mathbf{a}, \mathbf{v} \rangle - \min_{\mathbf{x} \in \mathcal{C}}
  \langle \mathbf{a}, \mathbf{x} \rangle$ (`exposingGap`), affine-span constancy, vertex-complement
  equivalence, strict positivity, and attainment of
  $\mathrm{dist}(\mathrm{aff}(F), \mathcal{C}[F])$.
- **Active and incident facet sets**: `facetsFinset`, `activeFacets` ($I(F)$), `incidentFacets`
  ($J(F)$), nonemptiness, and facet-intersection representation (`eq_biInter_activeFacets`).
- **Facet-exposing and harmonic bounds**: lower bounds on
  $\mathrm{dist}(\mathrm{aff}(F), \mathcal{C}[F])$, $\Phi(F, \mathcal{C})$, and $\Phi(\mathcal{C})$
  via $\sum_{j \in I(F)} \sigma_j^{-1} \mathbf{a}_j$, inner-product Riesz specializations, and
  harmonic bounds in terms of $\delta_j = \mathrm{dist}(\mathrm{aff}(F_j), \mathcal{C}[F_j])$.
- **Shifted-square counterexample**: explicit evaluation on $[2, 3]^2 \subseteq \mathbb{R}^2$
  illustrating why subtracting $\min_{\mathbf{x} \in \mathcal{C}} \langle \mathbf{a}, \mathbf{x}
  \rangle$ is required when $\langle \mathbf{a}, \mathbf{x} \rangle$ is nonzero on $F$.

## Main declarations

- `Papers.arxiv_2608_28971.IsFaceExposingDir`, `Papers.arxiv_2608_28971.IsFacetExposingDir`,
  `Papers.arxiv_2608_28971.exposingGap`, `Papers.arxiv_2608_28971.unshiftedExposingGap`,
  `Papers.arxiv_2608_28971.apply_eq_sInf_of_mem_affineSpan`,
  `Papers.arxiv_2608_28971.exposingGap_eq_sInf_vertexComp`,
  `Papers.arxiv_2608_28971.exposingGap_pos`,
  `Papers.arxiv_2608_28971.exposingGap_le_setDist_affineSpan`,
  `Papers.arxiv_2608_28971.exists_isFaceExposingDir_exposingGap_eq_setDist_affineSpan`.
- `Papers.arxiv_2608_28971.facetsFinset`, `Papers.arxiv_2608_28971.activeFacets`,
  `Papers.arxiv_2608_28971.incidentFacets`, `Papers.arxiv_2608_28971.activeFacets_nonempty`,
  `Papers.arxiv_2608_28971.eq_biInter_activeFacets`,
  `Papers.arxiv_2608_28971.incidentFacets_nonempty`.
- `Papers.arxiv_2608_28971.one_div_norm_sum_exposingGap_le_setDist_affineSpan`,
  `Papers.arxiv_2608_28971.sInf_one_div_norm_sum_exposingGap_le_facialDistFrom`,
  `Papers.arxiv_2608_28971.IsInnerFaceExposingDir`,
  `Papers.arxiv_2608_28971.innerExposingGap`,
  `Papers.arxiv_2608_28971.one_div_norm_sum_innerExposingGap_le_setDist_affineSpan`,
  `Papers.arxiv_2608_28971.one_div_sum_incidentFacets_le_facialDistFrom`,
  `Papers.arxiv_2608_28971.one_div_sum_facetsFinset_le_facialDist`,
  `Papers.arxiv_2608_28971.facialDist_le_sInf_facetsFinset`,
  `Papers.arxiv_2608_28971.unshiftedExposingGap_counterexample_shifted_square`.

## Source correspondence

`arxiv.tex` (`arXiv:2608.28971v1`, formalized under standard Lean
axioms), Section 4 (, lines 305–373):
- Face-exposing directions, gaps, and affine-distance attainment (lines 309–318):
  `IsFaceExposingDir`, `IsFacetExposingDir`, `exposingGap`, `exposingGap_eq_sInf_vertexComp`,
  `exposingGap_pos`, `exposingGap_le_setDist_affineSpan`,
  `exists_isFaceExposingDir_exposingGap_eq_setDist_affineSpan`.
- Active and incident facet index sets $I(F)$ and $J(F)$ (lines 322–326, 359–360):
  `facetsFinset`, `activeFacets`, `activeFacets_nonempty`, `eq_biInter_activeFacets`,
  `incidentFacets`, `incidentFacets_nonempty`, `incidentFacets_self`.
- Facet-exposing lower bound (, lines 332–342) and inner-product form:
  `norm_sum_exposingGap_pos`, `one_div_norm_sum_exposingGap_le_setDist_affineSpan`,
  `le_facialDistFrom_of_forall_le_one_div_norm_sum`,
  `sInf_one_div_norm_sum_exposingGap_le_facialDistFrom`,
  `one_div_norm_sum_activeFacets_le_setDist_affineSpan`,
  `one_div_norm_sum_innerExposingGap_le_setDist_affineSpan`,
  `sInf_one_div_norm_sum_innerExposingGap_le_facialDistFrom`.
- Harmonic facet bounds (Corollary 4.2, lines 362–372):
  `one_div_sum_incidentFacets_le_facialDistFrom`, `one_div_sum_facetsFinset_le_facialDist`,
  `facialDist_le_setDist_affineSpan_of_mem_facetsFinset`, `facialDist_le_sInf_facetsFinset`,
  `one_div_sum_incidentFacetIndices_le_facialDistFrom`,
  `one_div_sum_facet_le_facialDist_and_le_min`.

## Formalization Notes

- **Translation invariance of the exposing gap $\sigma(\mathbf{a})$** (Section 4, line 315):
  In `arXiv:2608.28971v1`, line 315 writes
  $\sigma(\mathbf{a}) := \min\{\langle \mathbf{a}, \mathbf{v} \rangle \mid \mathbf{v} \in
  \mathrm{vert}(\mathcal{C}) \setminus F\} = \min\{\langle \mathbf{a}, \mathbf{x} \rangle \mid
  \mathbf{x} \in \mathcal{C}[F]\} > 0$, implicitly assuming $\min_{\mathbf{x} \in \mathcal{C}}
  \langle \mathbf{a}, \mathbf{x} \rangle = 0$ on $F$, whereas line 344 uses the
  translation-invariant difference between $\mathcal{C}[F_j]$ and $\mathrm{aff}(F_j)$. On
  $\mathcal{C} = [2, 3]^2 \subseteq \mathbb{R}^2$
  (`unshiftedExposingGap_counterexample_shifted_square`), `unshiftedExposingGap` equals $-2 < 0$ on
  the right facet $\{x \in \mathcal{C} \mid x_0 = 3\}$ (direction $-\mathbf{e}_0$) and $3 > 1 =
  \mathrm{dist}(\mathrm{aff}(F_{\mathrm{left}}), \mathcal{C}[F_{\mathrm{left}}])$ on the left facet
  $\{x \in \mathcal{C} \mid x_0 = 2\}$ (direction $\mathbf{e}_0$). Defining `exposingGap` by
  subtracting $\inf_{\mathbf{x} \in \mathcal{C}} \langle \mathbf{a}, \mathbf{x} \rangle$ agrees
  with the unshifted formula whenever $\inf_{\mathbf{x} \in \mathcal{C}} \langle \mathbf{a},
  \mathbf{x} \rangle = 0$ (`exposingGap_eq_unshiftedExposingGap_of_sInf_eq_zero`) and holds in any
  position. (As in `Preliminaries.lean`, non-singleton nontriviality `C.Nontrivial` is made
  explicit where nonemptiness of `facetsFinset` or `incidentFacets` is used.)
-/

public section

open Set Filter Topology

namespace Papers.arxiv_2608_28971

/-! ### Face-exposing directions and the exposing gap -/

section FaceExposingDir

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous linear functional `a : StrongDual ℝ E` is a **face-exposing direction** of `F` in
`C` if `‖a‖ = 1` and `F` is the set of minimizers of `a` over `C`,
$F = \arg\min\{\langle a, x \rangle \mid x \in C\}$. -/
@[expose] def IsFaceExposingDir (C F : Set E) (a : StrongDual ℝ E) : Prop :=
  ‖a‖ = 1 ∧ F = {x ∈ C | ∀ y ∈ C, a x ≤ a y}

theorem isFaceExposingDir_def (C F : Set E) (a : StrongDual ℝ E) :
    IsFaceExposingDir C F a = (‖a‖ = 1 ∧ F = {x ∈ C | ∀ y ∈ C, a x ≤ a y}) := rfl
@[simp, grind =]
theorem isFaceExposingDir_iff {C F : Set E} {a : StrongDual ℝ E} :
    IsFaceExposingDir C F a ↔ ‖a‖ = 1 ∧ F = {x ∈ C | ∀ y ∈ C, a x ≤ a y} := Iff.rfl
theorem IsFaceExposingDir.norm_eq_one {C F : Set E} {a : StrongDual ℝ E}
    (ha : IsFaceExposingDir C F a) : ‖a‖ = 1 := ha.1
theorem IsFaceExposingDir.eq_argmin {C F : Set E} {a : StrongDual ℝ E}
    (ha : IsFaceExposingDir C F a) : F = {x ∈ C | ∀ y ∈ C, a x ≤ a y} := ha.2
theorem IsFaceExposingDir.mem_iff {C F : Set E} {a : StrongDual ℝ E}
    (ha : IsFaceExposingDir C F a) {x : E} : x ∈ F ↔ x ∈ C ∧ ∀ y ∈ C, a x ≤ a y := by
  rw [ha.2]; rfl
theorem IsFaceExposingDir.subset {C F : Set E} {a : StrongDual ℝ E}
    (ha : IsFaceExposingDir C F a) : F ⊆ C := fun _ hx ↦ (ha.mem_iff.mp hx).1

/-- Any subset `F` with a face-exposing direction in `C` is a face of `C` (`Convex.IsFace C F`). -/
theorem IsFaceExposingDir.isFace {C F : Set E} {a : StrongDual ℝ E}
    (ha : IsFaceExposingDir C F a) : Convex.IsFace C F := by
  rw [Convex.isFace_iff]; intro _
  refine ⟨-a, ?_⟩; rw [ha.2]; ext x; simp only [mem_ofPred_eq, neg_apply, neg_le_neg_iff]

/-- A functional `a : StrongDual ℝ E` is a **facet-exposing direction** of `F` in `C` if `F` is a
facet of `C` (`Convex.IsFacet C F`) and `a` is a face-exposing direction of `F` in `C`. -/
@[expose] def IsFacetExposingDir (C F : Set E) (a : StrongDual ℝ E) : Prop :=
  Convex.IsFacet C F ∧ IsFaceExposingDir C F a
theorem isFacetExposingDir_def (C F : Set E) (a : StrongDual ℝ E) :
    IsFacetExposingDir C F a = (Convex.IsFacet C F ∧ IsFaceExposingDir C F a) := rfl
@[simp, grind =]
theorem isFacetExposingDir_iff {C F : Set E} {a : StrongDual ℝ E} :
    IsFacetExposingDir C F a ↔ Convex.IsFacet C F ∧ IsFaceExposingDir C F a := Iff.rfl
theorem IsFacetExposingDir.isFacet {C F : Set E} {a : StrongDual ℝ E}
    (ha : IsFacetExposingDir C F a) : Convex.IsFacet C F := ha.1
theorem IsFacetExposingDir.isFaceExposingDir {C F : Set E} {a : StrongDual ℝ E}
    (ha : IsFacetExposingDir C F a) : IsFaceExposingDir C F a := ha.2
theorem IsFacetExposingDir.mem_nonemptyFaces {C F : Set E} {a : StrongDual ℝ E}
    (ha : IsFacetExposingDir C F a) : F ∈ nonemptyFaces C :=
  mem_nonemptyFaces_iff.mpr ⟨ha.1.isFace, ha.1.nonempty⟩
theorem IsFacetExposingDir.ssubset {C F : Set E} {a : StrongDual ℝ E}
    (ha : IsFacetExposingDir C F a) : F ⊂ C := ha.1.ssubset

/-- The translation-invariant **exposing gap**
$\sigma(a) = \inf_{v \in \mathrm{vert}(C) \setminus F} a(v) - \inf_{x \in C} a(x)$ of a functional
`a` with respect to `F` and `C`. -/
@[expose] noncomputable def exposingGap (C F : Set E) (a : StrongDual ℝ E) : ℝ :=
  sInf (a '' (C.extremePoints ℝ \ F)) - sInf (a '' C)
theorem exposingGap_def (C F : Set E) (a : StrongDual ℝ E) :
    exposingGap C F a = sInf (a '' (C.extremePoints ℝ \ F)) - sInf (a '' C) := rfl

/-- The **unshifted exposing gap expression**
$\inf_{v \in \mathrm{vert}(C) \setminus F} a(v)$, which agrees with `exposingGap` when
`sInf (a '' C) = 0`. -/
@[expose] noncomputable def unshiftedExposingGap (C F : Set E) (a : StrongDual ℝ E) : ℝ :=
  sInf (a '' (C.extremePoints ℝ \ F))
theorem unshiftedExposingGap_def (C F : Set E) (a : StrongDual ℝ E) :
    unshiftedExposingGap C F a = sInf (a '' (C.extremePoints ℝ \ F)) := rfl

/-- A face-exposing direction `a` of `F` in `C` takes the constant value `sInf (a '' C)` at every
point `x ∈ F`. -/
theorem apply_eq_sInf_of_mem_face {C F : Set E} {a : StrongDual ℝ E}
    (ha : IsFaceExposingDir C F a) {x : E} (hx : x ∈ F) :
    a x = sInf (a '' C) := by
  obtain ⟨hxC, hmin⟩ := ha.mem_iff.mp hx
  have hbdd : BddBelow (a '' C) := ⟨a x, by rintro _ ⟨y, hy, rfl⟩; exact hmin y hy⟩
  refine le_antisymm ?_ (csInf_le hbdd ⟨x, hxC, rfl⟩)
  exact le_csInf ⟨a x, x, hxC, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hmin y hy)

/-- A face-exposing direction `a` of `F` in `C` takes the constant value `sInf (a '' C)` on all of
`affineSpan ℝ F`. -/
theorem apply_eq_sInf_of_mem_affineSpan {C F : Set E} {a : StrongDual ℝ E}
    (ha : IsFaceExposingDir C F a) {x : E} (hx : x ∈ affineSpan ℝ F) :
    a x = sInf (a '' C) :=
  AffineMap.eqOn_affineSpan (f := a.toLinearMap.toAffineMap)
    (g := AffineMap.const ℝ E (sInf (a '' C)))
    (fun _ hz ↦ apply_eq_sInf_of_mem_face ha hz) hx

private lemma sInf_image_convexHull (S : Set E) (a : StrongDual ℝ E) :
    sInf (a '' convexHull ℝ S) = sInf (a '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · by_cases hbdd : BddBelow (a '' S)
    · let m : ℝ := sInf (a '' S)
      have hsub : convexHull ℝ S ⊆ {y : E | m ≤ a y} :=
        convexHull_min (fun v hv ↦ csInf_le hbdd ⟨v, hv, rfl⟩)
          ((convex_Ici m).linear_preimage a.toLinearMap)
      have hbdd' : BddBelow (a '' convexHull ℝ S) :=
        ⟨m, by rintro _ ⟨y, hy, rfl⟩; exact hsub hy⟩
      refine le_antisymm
        (csInf_le_csInf hbdd' (hSne.image a) (Set.image_mono (subset_convexHull ℝ S))) ?_
      exact le_csInf ((hSne.mono (subset_convexHull ℝ S)).image a)
        (by rintro _ ⟨y, hy, rfl⟩; exact hsub hy)
    · have hbdd' : ¬ BddBelow (a '' convexHull ℝ S) := fun h ↦
        hbdd (h.mono (Set.image_mono (subset_convexHull ℝ S)))
      rw [Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow hbdd']

/-- Equivalence of the vertex-difference and vertex-complement definitions of `exposingGap`:
`exposingGap C F a = sInf (a '' vertexComp C F) - sInf (a '' C)`. -/
theorem exposingGap_eq_sInf_vertexComp (C F : Set E) (a : StrongDual ℝ E) :
    exposingGap C F a = sInf (a '' vertexComp C F) - sInf (a '' C) := by
  rw [exposingGap_def, vertexComp_def, sInf_image_convexHull]

/-- When `sInf (a '' C) = 0`, `exposingGap C F a` coincides with `unshiftedExposingGap C F a`. -/
theorem exposingGap_eq_unshiftedExposingGap_of_sInf_eq_zero {C F : Set E} {a : StrongDual ℝ E}
    (h0 : sInf (a '' C) = 0) :
    exposingGap C F a = unshiftedExposingGap C F a := by
  rw [exposingGap_def, unshiftedExposingGap_def, h0, sub_zero]

/-- When `a x = 0` at some point `x ∈ F` exposed by `a`, `exposingGap C F a` coincides with
`unshiftedExposingGap C F a`. -/
theorem exposingGap_eq_unshifted_of_apply_eq_zero {C F : Set E} {a : StrongDual ℝ E}
    (ha : IsFaceExposingDir C F a) {x : E} (hx : x ∈ F) (hx0 : a x = 0) :
    exposingGap C F a = unshiftedExposingGap C F a :=
  exposingGap_eq_unshiftedExposingGap_of_sInf_eq_zero
    ((apply_eq_sInf_of_mem_face ha hx).symm.trans hx0)

/-- For a convex polytope `C` and a face-exposing direction `a` of `F`, every `x ∈ affineSpan ℝ F`
and `y ∈ vertexComp C F` satisfy `exposingGap C F a ≤ a (y - x)`. -/
theorem exposingGap_le_apply_sub {C F : Set E} {a : StrongDual ℝ E}
    (hC : Convex.IsPolytope C) (ha : IsFaceExposingDir C F a)
    {x y : E} (hx : x ∈ affineSpan ℝ F) (hy : y ∈ vertexComp C F) :
    exposingGap C F a ≤ a (y - x) := by
  have hbdd : BddBelow (a '' vertexComp C F) :=
    ((isCompact_vertexComp hC F).image a.continuous).bddBelow
  rw [exposingGap_eq_sInf_vertexComp, ← apply_eq_sInf_of_mem_affineSpan ha hx, map_sub]
  exact sub_le_sub_right (csInf_le hbdd ⟨y, hy, rfl⟩) (a x)

/-- Strict positivity of `exposingGap C F a` for a proper nonempty face `F` of a convex polytope
`C` with face-exposing direction `a`. -/
theorem exposingGap_pos {C F : Set E} {a : StrongDual ℝ E}
    (hC : Convex.IsPolytope C) (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C)
    (ha : IsFaceExposingDir C F a) :
    0 < exposingGap C F a := by
  rw [mem_nonemptyFaces_iff] at hF
  obtain ⟨x₀, hx₀F⟩ := hF.2
  have hsInfC : a x₀ = sInf (a '' C) := apply_eq_sInf_of_mem_face ha hx₀F
  have hx₀min : ∀ y ∈ C, a x₀ ≤ a y := (ha.mem_iff.mp hx₀F).2
  let S : Set E := C.extremePoints ℝ \ F
  have hSfin : S.Finite := hC.extremePoints_finite.subset Set.sdiff_subset
  have hSne : S.Nonempty := extremePoints_diff_nonempty hC (hF.1.convex hC.convex) hFC.2
  obtain ⟨v, ⟨hvExt, hvnotF⟩, hvEq⟩ :=
    (hSfin.image a).isClosed.csInf_mem (hSne.image a) (hSfin.image a).bddBelow
  have hvC : v ∈ C := extremePoints_subset hvExt
  have hlt : a x₀ < a v := lt_of_le_of_ne (hx₀min v hvC) fun heq ↦
    hvnotF (ha.mem_iff.mpr ⟨hvC, fun y hy ↦ heq ▸ hx₀min y hy⟩)
  rw [exposingGap_def, ← hvEq, ← hsInfC]
  linarith

/-- For any proper nonempty face `F` of a convex polytope `C` and any face-exposing direction `a`
of `F`, `exposingGap C F a ≤ setDist (affineSpan ℝ F) (vertexComp C F)`. -/
theorem exposingGap_le_setDist_affineSpan {C F : Set E} {a : StrongDual ℝ E}
    (hC : Convex.IsPolytope C) (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C)
    (ha : IsFaceExposingDir C F a) :
    exposingGap C F a ≤ setDist (affineSpan ℝ F : Set E) (vertexComp C F) := by
  have hFn := (mem_nonemptyFaces_iff.mp hF).2
  have hFf := (mem_nonemptyFaces_iff.mp hF).1
  refine (le_setDist_iff (hFn.mono (subset_affineSpan ℝ F))
    (vertexComp_nonempty hC hFf hFC)).mpr fun x hx y hy ↦ ?_
  calc exposingGap C F a
      ≤ a (y - x) := exposingGap_le_apply_sub hC ha hx hy
    _ ≤ ‖a (y - x)‖ := Real.le_norm_self _
    _ ≤ ‖a‖ * ‖y - x‖ := a.le_opNorm (y - x)
    _ = ‖x - y‖ := by rw [ha.1, one_mul, norm_sub_rev]

section FiniteDimFaceExposingDir

variable [FiniteDimensional ℝ E]

/-- **Attainment of `setDist (affineSpan ℝ F) (vertexComp C F)`**: for any proper nonempty face `F`
of a convex polytope `C` in finite dimensions, there exists a face-exposing direction
`a : StrongDual ℝ E` of `F` in `C` with
`exposingGap C F a = setDist (affineSpan ℝ F) (vertexComp C F)`. -/
theorem exists_isFaceExposingDir_exposingGap_eq_setDist_affineSpan {C F : Set E}
    (hC : Convex.IsPolytope C) (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C) :
    ∃ a : StrongDual ℝ E, IsFaceExposingDir C F a ∧
      exposingGap C F a = setDist (affineSpan ℝ F : Set E) (vertexComp C F) := by
  classical
  let δ : ℝ := setDist (affineSpan ℝ F : Set E) (vertexComp C F)
  have hδ : 0 < δ := setDist_affineSpan_vertexComp_pos hC hF hFC
  obtain ⟨a, ha_norm, -, ha_const, ha_sep⟩ :=
    exists_strongDual_norm_one_affineSpan_sep hC hF hFC
  have hFf : Convex.IsFace C F := (mem_nonemptyFaces_iff.mp hF).1
  obtain ⟨x₀, hx₀F⟩ := (mem_nonemptyFaces_iff.mp hF).2
  have hx₀A : x₀ ∈ affineSpan ℝ F := subset_affineSpan ℝ F hx₀F
  have ha_on_F : ∀ x ∈ F, a x = a x₀ := fun x hx ↦ ha_const x (subset_affineSpan ℝ F hx) x₀ hx₀A
  have ha_diff : ∀ v ∈ C.extremePoints ℝ \ F, a x₀ + δ ≤ a v := fun v hv ↦ by
    have hsep := ha_sep x₀ hx₀A v (subset_vertexComp hv)
    rw [map_sub] at hsep; linarith
  have ha_ext : ∀ w ∈ C.extremePoints ℝ, a x₀ ≤ a w := fun w hw ↦ by
    by_cases hwF : w ∈ F
    · exact (ha_on_F w hwF).symm.le
    · linarith [ha_diff w ⟨hw, hwF⟩]
  have ha_C : ∀ y ∈ C, a x₀ ≤ a y := fun y hy ↦ by
    have hconv : C ⊆ {z : E | a x₀ ≤ a z} := hC.convexHull_extremePoints ▸
      convexHull_min ha_ext ((convex_Ici (a x₀)).linear_preimage a.toLinearMap)
    exact hconv hy
  have hF_eq : F = {x ∈ C | ∀ y ∈ C, a x ≤ a y} := by
    refine Subset.antisymm
      (fun x hx ↦ ⟨hFf.subset hx, fun y hy ↦ (ha_on_F x hx).symm ▸ ha_C y hy⟩) ?_
    rintro x ⟨hxC, hxmin⟩
    have hax : a x = a x₀ := le_antisymm (hxmin x₀ (hFf.subset hx₀F)) (ha_C x hxC)
    have hxH : x ∈ convexHull ℝ (C.extremePoints ℝ) :=
      (Set.ext_iff.mp hC.convexHull_extremePoints x).mp hxC
    rw [mem_convexHull_iff_exists_fintype] at hxH
    obtain ⟨ι, _, w, z, hw_nn, hw_sum, hz_ext, rfl⟩ := hxH
    by_contra hxnotF
    have hnot_all : ¬ ∀ i : ι, w i ≠ 0 → z i ∈ F := fun hall ↦ hxnotF <| by
      let S : Finset ι := Finset.univ.filter (fun i ↦ w i ≠ 0)
      have hsumS : ∑ i ∈ S, w i = 1 := by
        rw [← hw_sum]
        exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦
          by_contra fun h0 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
      have hvalS : ∑ i ∈ S, w i • z i = ∑ i, w i • z i :=
        Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
          have hw0 : w i = 0 := by_contra fun h0 ↦
            hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
          rw [hw0, zero_smul]
      rw [← hvalS]
      exact (hFf.convex hC.convex).sum_mem (fun i _ ↦ hw_nn i) hsumS
        fun i hi ↦ hall i (Finset.mem_filter.mp hi).2
    push Not at hnot_all
    obtain ⟨i₀, hwi₀_ne, hzi₀_notF⟩ := hnot_all
    have hwi₀_pos : 0 < w i₀ := lt_of_le_of_ne (hw_nn i₀) hwi₀_ne.symm
    have hzi₀_gt : a x₀ < a (z i₀) := by linarith [ha_diff (z i₀) ⟨hz_ext i₀, hzi₀_notF⟩]
    have hsum_lt : ∑ i, w i * a x₀ < ∑ i, w i * a (z i) :=
      Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (ha_ext (z i) (hz_ext i)) (hw_nn i))
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hzi₀_gt hwi₀_pos⟩
    have hlhs : ∑ i, w i * a x₀ = a x₀ := by rw [← Finset.sum_mul, hw_sum, one_mul]
    have hrhs : ∑ i, w i * a (z i) = a (∑ i, w i • z i) := by simp [map_sum, map_smul]
    linarith
  have ha_dir : IsFaceExposingDir C F a := ⟨ha_norm, hF_eq⟩
  refine ⟨a, ha_dir, le_antisymm (exposingGap_le_setDist_affineSpan hC hF hFC ha_dir) ?_⟩
  have hSne : (C.extremePoints ℝ \ F).Nonempty :=
    extremePoints_diff_nonempty hC (hFf.convex hC.convex) hFC.2
  have hsInf_ge : a x₀ + δ ≤ sInf (a '' (C.extremePoints ℝ \ F)) :=
    le_csInf (hSne.image a) (by rintro _ ⟨v, hv, rfl⟩; exact ha_diff v hv)
  rw [exposingGap_def, ← apply_eq_sInf_of_mem_face ha_dir hx₀F]
  linarith

/-- For any facet `H` of a convex polytope `C` in finite dimensions, there exists a facet-exposing
direction `a : StrongDual ℝ E` attaining
`exposingGap C H a = setDist (affineSpan ℝ H) (vertexComp C H)`. -/
theorem exists_isFacetExposingDir_exposingGap_eq_setDist_affineSpan {C H : Set E}
    (hC : Convex.IsPolytope C) (hH : Convex.IsFacet C H) :
    ∃ a : StrongDual ℝ E, IsFacetExposingDir C H a ∧
      exposingGap C H a = setDist (affineSpan ℝ H : Set E) (vertexComp C H) := by
  obtain ⟨a, ha, heq⟩ := exists_isFaceExposingDir_exposingGap_eq_setDist_affineSpan hC
    (mem_nonemptyFaces_iff.mpr ⟨hH.isFace, hH.nonempty⟩) hH.ssubset
  exact ⟨a, ⟨hH, ha⟩, heq⟩

end FiniteDimFaceExposingDir

end FaceExposingDir

/-! ### Facet finsets, active and incident facet sets, and facet intersection -/

section IndexedFacetSets

variable {E ι : Type*} [Fintype ι]

/-- Indexed active-facet index set $I(F) = \{j \in \iota \mid F \subseteq F_j\}$ for an indexed
family `facet : ι → Set E`. -/
@[expose] noncomputable def activeFacetIndices (facet : ι → Set E) (F : Set E) : Finset ι :=
  (Set.toFinite {j : ι | F ⊆ facet j}).toFinset

theorem activeFacetIndices_def (facet : ι → Set E) (F : Set E) :
    activeFacetIndices facet F = (Set.toFinite {j : ι | F ⊆ facet j}).toFinset := rfl

@[simp, grind =]
theorem mem_activeFacetIndices_iff {facet : ι → Set E} {F : Set E} {j : ι} :
    j ∈ activeFacetIndices facet F ↔ F ⊆ facet j := by
  rw [activeFacetIndices_def, Set.Finite.mem_toFinset]; rfl

theorem activeFacetIndices_eq_filter (facet : ι → Set E) (F : Set E)
    [DecidablePred (fun j : ι ↦ F ⊆ facet j)] :
    activeFacetIndices facet F = Finset.univ.filter (fun j ↦ F ⊆ facet j) := by
  ext j; simp

/-- Indexed incident-facet index set $J(F) = \{j \in \iota \mid (F \cap F_j) \ne \emptyset\}$ for
an indexed family `facet : ι → Set E`. -/
@[expose] noncomputable def incidentFacetIndices (facet : ι → Set E) (F : Set E) : Finset ι :=
  (Set.toFinite {j : ι | (F ∩ facet j).Nonempty}).toFinset

theorem incidentFacetIndices_def (facet : ι → Set E) (F : Set E) :
    incidentFacetIndices facet F =
      (Set.toFinite {j : ι | (F ∩ facet j).Nonempty}).toFinset := rfl

@[simp, grind =]
theorem mem_incidentFacetIndices_iff {facet : ι → Set E} {F : Set E} {j : ι} :
    j ∈ incidentFacetIndices facet F ↔ (F ∩ facet j).Nonempty := by
  rw [incidentFacetIndices_def, Set.Finite.mem_toFinset]; rfl

theorem incidentFacetIndices_eq_filter (facet : ι → Set E) (F : Set E)
    [DecidablePred (fun j : ι ↦ (F ∩ facet j).Nonempty)] :
    incidentFacetIndices facet F = Finset.univ.filter (fun j ↦ (F ∩ facet j).Nonempty) := by
  ext j; simp

end IndexedFacetSets

section FacetIndexSets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite set of all facets of a convex polytope `C`. -/
@[expose] noncomputable def facetsFinset {C : Set E} (hC : Convex.IsPolytope C) : Finset (Set E) :=
  hC.finite_facets.toFinset

theorem facetsFinset_def {C : Set E} (hC : Convex.IsPolytope C) :
    facetsFinset hC = hC.finite_facets.toFinset := rfl

@[simp, grind =]
theorem mem_facetsFinset_iff {C : Set E} (hC : Convex.IsPolytope C) {H : Set E} :
    H ∈ facetsFinset hC ↔ Convex.IsFacet C H := by
  rw [facetsFinset_def, Set.Finite.mem_toFinset]; rfl

/-- The finite set $I(F)$ of **active facets** of `C` containing `F`. -/
@[expose] noncomputable def activeFacets {C : Set E} (hC : Convex.IsPolytope C) (F : Set E) :
    Finset (Set E) :=
  (hC.finite_facets.subset (t := {H : Set E | Convex.IsFacet C H ∧ F ⊆ H}) fun _ h ↦ h.1).toFinset

theorem activeFacets_def {C : Set E} (hC : Convex.IsPolytope C) (F : Set E) :
    activeFacets hC F =
      (hC.finite_facets.subset (t := {H : Set E | Convex.IsFacet C H ∧ F ⊆ H})
        fun _ h ↦ h.1).toFinset := rfl

@[simp, grind =]
theorem mem_activeFacets_iff {C : Set E} (hC : Convex.IsPolytope C) {F H : Set E} :
    H ∈ activeFacets hC F ↔ Convex.IsFacet C H ∧ F ⊆ H := by
  rw [activeFacets_def, Set.Finite.mem_toFinset]; rfl

theorem activeFacets_subset_facetsFinset {C : Set E} (hC : Convex.IsPolytope C) (F : Set E) :
    activeFacets hC F ⊆ facetsFinset hC := fun _ h ↦
  (mem_facetsFinset_iff hC).mpr ((mem_activeFacets_iff hC).mp h).1

theorem activeFacets_eq_filter {C : Set E} (hC : Convex.IsPolytope C) (F : Set E)
    [DecidablePred (fun H : Set E ↦ F ⊆ H)] :
    activeFacets hC F = (facetsFinset hC).filter (fun H ↦ F ⊆ H) := by
  ext H; simp

/-- The finite set $J(F)$ of **incident facets** of `C` that have nonempty intersection with `F`. -/
@[expose] noncomputable def incidentFacets {C : Set E} (hC : Convex.IsPolytope C) (F : Set E) :
    Finset (Set E) :=
  (hC.finite_facets.subset (t := {H : Set E | Convex.IsFacet C H ∧ (F ∩ H).Nonempty})
    fun _ h ↦ h.1).toFinset

theorem incidentFacets_def {C : Set E} (hC : Convex.IsPolytope C) (F : Set E) :
    incidentFacets hC F =
      (hC.finite_facets.subset (t := {H : Set E | Convex.IsFacet C H ∧ (F ∩ H).Nonempty})
        fun _ h ↦ h.1).toFinset := rfl

@[simp, grind =]
theorem mem_incidentFacets_iff {C : Set E} (hC : Convex.IsPolytope C) {F H : Set E} :
    H ∈ incidentFacets hC F ↔ Convex.IsFacet C H ∧ (F ∩ H).Nonempty := by
  rw [incidentFacets_def, Set.Finite.mem_toFinset]; rfl

theorem incidentFacets_subset_facetsFinset {C : Set E} (hC : Convex.IsPolytope C) (F : Set E) :
    incidentFacets hC F ⊆ facetsFinset hC := fun _ h ↦
  (mem_facetsFinset_iff hC).mpr ((mem_incidentFacets_iff hC).mp h).1

theorem incidentFacets_eq_filter {C : Set E} (hC : Convex.IsPolytope C) (F : Set E)
    [DecidablePred (fun H : Set E ↦ (F ∩ H).Nonempty)] :
    incidentFacets hC F = (facetsFinset hC).filter (fun H ↦ (F ∩ H).Nonempty) := by
  ext H; simp

/-- Every facet of `C` is incident to `C`: $J(\mathcal{C}) = \mathrm{facets}(\mathcal{C})$. -/
@[simp]
theorem incidentFacets_self {C : Set E} (hC : Convex.IsPolytope C) :
    incidentFacets hC C = facetsFinset hC := by
  ext H
  simp only [mem_incidentFacets_iff, mem_facetsFinset_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [inter_eq_right.mpr h.isFace.subset]; exact h.nonempty⟩⟩

section FiniteDimFacets

variable [FiniteDimensional ℝ E]

/-- For any proper nonempty face `F` of a convex polytope `C`, the set of active facets
`activeFacets hC F` ($I(F)$) is nonempty. -/
theorem activeFacets_nonempty {C F : Set E} (hC : Convex.IsPolytope C)
    (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C) :
    (activeFacets hC F).Nonempty := by
  have hF' := mem_nonemptyFaces_iff.mp hF
  obtain ⟨H, hH, hFH⟩ := Convex.exists_isFacet_superset hC hF'.1 hF'.2 hFC.ne
  exact ⟨H, (mem_activeFacets_iff hC).mpr ⟨hH, hFH⟩⟩

private lemma isFacet_of_irredundant_row {n : ℕ} {g : Fin n → (E →ᴬ[ℝ] ℝ)} {P : Set E}
    {J : Finset (Fin n)} {j₀ : Fin n} (hj₀ : j₀ ∈ J)
    (hPJ : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ J, g j x ≤ 0})
    (hp₀_int : ∃ p₀ ∈ P, ∀ j ∈ J, g j p₀ < 0)
    (hz_ex : ∃ z ∈ affineSpan ℝ P, (∀ j ∈ J.erase j₀, g j z ≤ 0) ∧ 0 < g j₀ z) :
    Convex.IsFacet P {x ∈ P | g j₀ x = 0} := by
  classical
  obtain ⟨p₀, hp₀P, hp₀_lt⟩ := hp₀_int; obtain ⟨z, hzA, hzerase, hgj₀z_pos⟩ := hz_ex
  have hdenom : 0 < g j₀ z - g j₀ p₀ := by linarith [hp₀_lt j₀ hj₀]
  let t : ℝ := (-g j₀ p₀) / (g j₀ z - g j₀ p₀); let y : E := AffineMap.lineMap p₀ z t
  have ht_pos : 0 < t := div_pos (by linarith [hp₀_lt j₀ hj₀]) hdenom
  have ht_lt1 : t < 1 := by dsimp [t]; rw [div_lt_one hdenom]; linarith
  have hyA : y ∈ affineSpan ℝ P := AffineMap.lineMap_mem t (subset_affineSpan ℝ P hp₀P) hzA
  have hgy (j : Fin n) : g j y = (1 - t) * g j p₀ + t * g j z := by
    change (g j).toAffineMap (AffineMap.lineMap p₀ z t) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]; rfl
  have hgy₀ : g j₀ y = 0 := by rw [hgy j₀]; dsimp [t]; field_simp; ring
  have hgy_erase : ∀ j ∈ J.erase j₀, g j y < 0 := fun j hj ↦ by
    rw [hgy j]
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht_lt1) (hp₀_lt j (Finset.mem_of_mem_erase hj)),
      mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hzerase j hj)]
  have hyP : y ∈ P := by
    rw [hPJ]; exact ⟨hyA, fun j hj ↦ if h : j = j₀ then h ▸ hgy₀.le
      else (hgy_erase j (Finset.mem_erase.mpr ⟨h, hj⟩)).le⟩
  let L : vectorSpan ℝ P →ₗ[ℝ] ℝ := (g j₀).contLinear.toLinearMap.domRestrict (vectorSpan ℝ P)
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hev := LinearMap.congr_fun h0 ⟨z - p₀,
      direction_affineSpan ℝ P ▸ AffineSubspace.vsub_mem_direction hzA (subset_affineSpan ℝ P hp₀P)⟩
    have hdiff : (g j₀).contLinear (z - p₀) = g j₀ z - g j₀ p₀ := (g j₀).contLinear_apply_vsub z p₀
    simp only [L, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
      LinearMap.zero_apply] at hev; linarith
  have hspanH :
      vectorSpan ℝ {x ∈ P | g j₀ x = 0} = (LinearMap.ker L).map (vectorSpan ℝ P).subtype := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, haH, b, hbH, rfl⟩
      refine ⟨⟨a - b, vsub_mem_vectorSpan ℝ haH.1 hbH.1⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      change (g j₀).contLinear (a - b) = 0
      rw [← vsub_eq_sub, (g j₀).contLinear_apply_vsub a b, vsub_eq_sub, haH.2, hbH.2, sub_self]
    · rintro v ⟨⟨v', hv'P⟩, hv'ker, rfl⟩
      change (g j₀).contLinear v' = 0 at hv'ker
      have hev_lt : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ∀ j ∈ J.erase j₀, g j (y + ε • v') < 0 :=
        (Filter.eventually_all_finset (J.erase j₀)).mpr fun j hj ↦
          (((g j).continuous.comp (continuous_const.add
            (continuous_id.smul continuous_const))).continuousAt (x := (0 : ℝ))).eventually_lt
            continuousAt_const (by change g j (y + (0 : ℝ) • v') < 0; rw [zero_smul, add_zero]
                                   exact hgy_erase j hj)
      obtain ⟨ε, hε_pos, hε_lt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
        (hev_lt.filter_mono nhdsWithin_le_nhds)).exists
      have hye_A : y + ε • v' ∈ affineSpan ℝ P := by
        rw [add_comm, ← vadd_eq_add]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ ε (direction_affineSpan ℝ P ▸ hv'P)) hyA
      have hye_eq : g j₀ (y + ε • v') = 0 := by
        have := (g j₀).contLinear_apply_vsub (y + ε • v') y
        simp only [vsub_eq_sub, add_sub_cancel_left, map_smul, hv'ker, smul_zero, hgy₀,
          sub_zero] at this; exact this.symm
      have hye_H : y + ε • v' ∈ {x ∈ P | g j₀ x = 0} := ⟨by
        rw [hPJ]; exact ⟨hye_A, fun j hj ↦ if h : j = j₀ then h ▸ hye_eq.le
          else (hε_lt j (Finset.mem_erase.mpr ⟨h, hj⟩)).le⟩, hye_eq⟩
      simpa [add_sub_cancel_left, inv_smul_smul₀ (mem_Ioi.mp hε_pos).ne'] using
        (vectorSpan ℝ {x ∈ P | g j₀ x = 0}).smul_mem ε⁻¹ (vsub_mem_vectorSpan ℝ hye_H ⟨hyP, hgy₀⟩)
  have hface : Convex.IsFace P {x ∈ P | g j₀ x = 0} := by
    rw [Convex.isFace_iff]; rintro ⟨x₀, hx₀P, hx₀eq⟩; refine ⟨(g j₀).contLinear, ?_⟩
    have hval (w : E) : g j₀ w = (g j₀).contLinear w + g j₀ 0 := by
      have h := (g j₀).contLinear_apply_vsub w 0; simp only [vsub_eq_sub, sub_zero] at h; linarith
    ext w; exact and_congr_right fun hwP ↦
      ⟨fun hgw u huP ↦ by
         have hu : g j₀ u ≤ 0 := by rw [hPJ] at huP; exact huP.2 j₀ hj₀
         rw [hval u] at hu; rw [hval w] at hgw; linarith,
       fun hmax ↦ by
         have hw : g j₀ w ≤ 0 := by rw [hPJ] at hwP; exact hwP.2 j₀ hj₀
         have hx₀ := hmax x₀ hx₀P; rw [hval x₀] at hx₀eq; rw [hval w] at *; linarith⟩
  rw [Convex.isFacet_iff_finrank_vectorSpan]
  refine ⟨hface, ⟨y, hyP, hgy₀⟩, ?_⟩
  rw [hspanH, Submodule.finrank_map_subtype_eq (vectorSpan ℝ P) (LinearMap.ker L)]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hL_ne

/-- Every proper nonempty face `F` of a convex polytope `C` equals the intersection of the active
facets containing it: $F = \bigcap_{H \in I(F)} H$. -/
theorem eq_biInter_activeFacets {C F : Set E} (hC : Convex.IsPolytope C)
    (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C) :
    F = ⋂ H ∈ activeFacets hC F, H := by
  classical
  refine Subset.antisymm (fun x hxF ↦ mem_iInter₂.mpr fun H hH ↦
    ((mem_activeFacets_iff hC).mp hH).2 hxF) ?_
  intro x hxInter
  obtain ⟨H₀, hH₀⟩ := activeFacets_nonempty hC hF hFC
  have hxC : x ∈ C :=
    ((mem_activeFacets_iff hC).mp hH₀).1.isFace.subset (mem_iInter₂.mp hxInter H₀ hH₀)
  by_contra hxnotF
  have hFf : Convex.IsFace C F := (mem_nonemptyFaces_iff.mp hF).1
  have hFn : F.Nonempty := (mem_nonemptyFaces_iff.mp hF).2
  have hCne : C.Nonempty := hFn.mono hFf.subset
  obtain ⟨n, g, hCeq⟩ := TauCeti.isConvexPolyhedron_iff.mp
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hCne, hC⟩).isConvexPolyhedron
  let I : Finset (Fin n) := Finset.univ.filter (fun j ↦ ∃ p ∈ C, g j p < 0)
  have hC_I : C = {y | y ∈ affineSpan ℝ C ∧ ∀ j ∈ I, g j y ≤ 0} := by
    ext y; simp only [mem_ofPred_eq]
    refine ⟨fun hyC ↦ ⟨subset_affineSpan ℝ C hyC, fun j _ ↦ by rw [hCeq] at hyC; exact hyC j⟩,
      fun ⟨hyA, hI⟩ ↦ ?_⟩
    rw [hCeq]; intro j
    exact if hj : j ∈ I then hI j hj else le_of_eq (AffineMap.eqOn_affineSpan
      (f := (g j).toAffineMap) (g := (0 : E →ᵃ[ℝ] ℝ)) (fun p hp ↦
        le_antisymm (by rw [hCeq] at hp; exact hp j) (not_lt.mp fun hlt ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, p, hp, hlt⟩))) hyA)
  let valid := I.powerset.filter (fun J ↦ C = {y | y ∈ affineSpan ℝ C ∧ ∀ j ∈ J, g j y ≤ 0})
  obtain ⟨J, hJvalid, hJmin⟩ := Finset.exists_min_image valid Finset.card
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self I, hC_I⟩⟩
  have hJI : J ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hJvalid).1
  have hCJ : C = {y | y ∈ affineSpan ℝ C ∧ ∀ j ∈ J, g j y ≤ 0} := (Finset.mem_filter.mp hJvalid).2
  obtain ⟨p₀, hp₀intC⟩ := hCne.intrinsicInterior hC.convex
  have hp₀_lt : ∀ j ∈ J, g j p₀ < 0 := fun j hj ↦
    ((TauCeti.mem_intrinsicInterior_iff_forall_lt g hCeq).mp hp₀intC).2 j
      (Finset.mem_filter.mp (hJI hj)).2
  have hfacetJ (j₀ : Fin n) (hj₀ : j₀ ∈ J) : Convex.IsFacet C {y ∈ C | g j₀ y = 0} := by
    have hz_ex : ∃ z ∈ affineSpan ℝ C, (∀ j ∈ J.erase j₀, g j z ≤ 0) ∧ 0 < g j₀ z := by
      by_contra hall; push Not at hall
      have hv : J.erase j₀ ∈ valid := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset j₀ J).trans hJI),
         Subset.antisymm (fun y hy ↦ by rw [hCJ] at hy; exact ⟨hy.1, fun j hj ↦
           hy.2 j (Finset.mem_of_mem_erase hj)⟩) fun y ⟨hyA, hyJ⟩ ↦ by
           rw [hCJ]; exact ⟨hyA, fun j hj ↦ if h : j = j₀ then h ▸ hall y hyA hyJ
             else hyJ j (Finset.mem_erase.mpr ⟨h, hj⟩)⟩⟩
      linarith [hJmin (J.erase j₀) hv, Finset.card_erase_lt_of_mem hj₀]
    exact isFacet_of_irredundant_row hj₀ hCJ ⟨p₀, intrinsicInterior_subset hp₀intC, hp₀_lt⟩ hz_ex
  obtain ⟨x₀, hx₀intF⟩ := hFn.intrinsicInterior (hFf.convex hC.convex)
  have hx₀F : x₀ ∈ F := intrinsicInterior_subset hx₀intF
  have hx₀C : x₀ ∈ C := hFf.subset hx₀F
  let J₀ : Finset (Fin n) := J.filter (fun j ↦ g j x₀ = 0)
  have hgx_zero : ∀ j ∈ J₀, g j x = 0 := fun j hj ↦ by
    obtain ⟨hjJ, hgjx₀⟩ := Finset.mem_filter.mp hj
    have hF_sub_Hj : F ⊆ {y ∈ C | g j y = 0} := fun y hy ↦ ⟨hFf.subset hy, by
      simpa using TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior (g := -(g j).toAffineMap)
        (fun z hz ↦ by
          simp only [FunLike.coe_neg, Pi.neg_apply, Left.nonneg_neg_iff]
          have hzC := hFf.subset hz; rw [hCeq] at hzC; exact hzC j)
        hx₀intF (by simp [hgjx₀]) hy⟩
    have hmem : {y ∈ C | g j y = 0} ∈ activeFacets hC F :=
      (mem_activeFacets_iff hC).mpr ⟨hfacetJ j hjJ, hF_sub_Hj⟩
    exact (mem_iInter₂.mp hxInter _ hmem).2
  have hgx₀_lt : ∀ j ∈ J \ J₀, g j x₀ < 0 := fun j hj ↦ by
    obtain ⟨hjJ, hjnot⟩ := Finset.mem_sdiff.mp hj
    have hle : g j x₀ ≤ 0 := by have h := hx₀C; rw [hCeq] at h; exact h j
    exact lt_of_le_of_ne hle fun heq ↦ hjnot (Finset.mem_filter.mpr ⟨hjJ, heq⟩)
  let d : E := x₀ - x
  have hd_dir : d ∈ (affineSpan ℝ C).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hx₀C) (subset_affineSpan ℝ C hxC)
  have hev : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ∀ j ∈ J \ J₀, g j (x₀ + ε • d) < 0 :=
    (Filter.eventually_all_finset (J \ J₀)).mpr fun j hj ↦
      (((g j).continuous.comp (continuous_const.add
        (continuous_id.smul continuous_const))).continuousAt (x := (0 : ℝ))).eventually_lt
        continuousAt_const
        (by change g j (x₀ + (0 : ℝ) • d) < 0; rw [zero_smul, add_zero]; exact hgx₀_lt j hj)
  obtain ⟨ε, hε_pos, hε_lt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    (hev.filter_mono nhdsWithin_le_nhds)).exists
  have hε : 0 < ε := mem_Ioi.mp hε_pos
  let y : E := x₀ + ε • d
  have hyC : y ∈ C := by
    rw [hCJ]
    refine ⟨by rw [show y = ε • d + x₀ by dsimp [y]; abel, ← vadd_eq_add]
               exact AffineSubspace.vadd_mem_of_mem_direction
                 (Submodule.smul_mem _ ε hd_dir) (subset_affineSpan ℝ C hx₀C), fun j hj ↦ ?_⟩
    by_cases hj₀ : j ∈ J₀
    · have hdiff := (g j).contLinear_apply_vsub (x₀ + ε • d) x₀
      have hlin : (g j).contLinear d = 0 := by
        have hd0 := (g j).contLinear_apply_vsub x₀ x
        simp only [vsub_eq_sub, (Finset.mem_filter.mp hj₀).2, hgx_zero j hj₀, sub_self] at hd0
        exact hd0
      simp only [vsub_eq_sub, add_sub_cancel_left, map_smul, hlin, smul_zero,
        (Finset.mem_filter.mp hj₀).2, sub_zero] at hdiff
      exact hdiff.symm.le
    · exact (hε_lt j (Finset.mem_sdiff.mpr ⟨hj, hj₀⟩)).le
  have hextr : IsExtreme ℝ C F := (hC.isFace_iff_convex_and_isExtreme.mp hFf).2
  have h1ne : (1 : ℝ) + ε ≠ 0 := by linarith
  have hopen : x₀ ∈ openSegment ℝ x y := by
    refine ⟨ε * (1 + ε)⁻¹, (1 + ε)⁻¹, mul_pos hε (inv_pos.mpr (by linarith)),
      inv_pos.mpr (by linarith), by field_simp; ring, ?_⟩
    dsimp [y, d]
    calc (ε * (1 + ε)⁻¹) • x + (1 + ε)⁻¹ • (x₀ + ε • (x₀ - x))
        = ((1 + ε)⁻¹ * (1 + ε)) • x₀ + (ε * (1 + ε)⁻¹ - (1 + ε)⁻¹ * ε) • x := by module
      _ = x₀ := by
        rw [inv_mul_cancel₀ h1ne, one_smul, show ε * (1 + ε)⁻¹ - (1 + ε)⁻¹ * ε = 0 by ring,
          zero_smul, add_zero]
  exact hxnotF (hextr.left_mem_of_mem_openSegment hxC hyC hx₀F hopen)

/-- For any nontrivial convex polytope `C` and any nonempty face `F` of `C`, the set of incident
facets `incidentFacets hC F` ($J(F)$) is nonempty. -/
theorem incidentFacets_nonempty {C F : Set E} (hC : Convex.IsPolytope C) (hCn : C.Nontrivial)
    (hF : F ∈ nonemptyFaces C) :
    (incidentFacets hC F).Nonempty := by
  obtain ⟨G, hGF, hGC⟩ := properNonemptyFaces_nonempty_of_nontrivial hC hCn hF
  have hGC_face : G ∈ nonemptyFaces C := mem_nonemptyFaces_trans hC hF hGF
  obtain ⟨H, hH⟩ := activeFacets_nonempty hC hGC_face hGC
  obtain ⟨hHfacet, hGH⟩ := (mem_activeFacets_iff hC).mp hH
  have hGsubF : G ⊆ F := (mem_nonemptyFaces_iff.mp hGF).1.subset
  have hGne : G.Nonempty := (mem_nonemptyFaces_iff.mp hGF).2
  exact ⟨H, (mem_incidentFacets_iff hC).mpr ⟨hHfacet, hGne.mono (subset_inter hGsubF hGH)⟩⟩

/-- Every nontrivial convex polytope in finite dimensions has at least one facet. -/
theorem facetsFinset_nonempty {C : Set E} (hC : Convex.IsPolytope C) (hCn : C.Nontrivial) :
    (facetsFinset hC).Nonempty :=
  incidentFacets_self hC ▸ incidentFacets_nonempty hC hCn (self_mem_nonemptyFaces hCn.nonempty)

end FiniteDimFacets

end FacetIndexSets

/-! ### Facet-exposing lower bounds on facial distance and harmonic facet bounds -/

section FacetBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_sep_sum_activeFacetIndices {ι : Type*} [Fintype ι] {C F : Set E}
    (hC : Convex.IsPolytope C) (facet : ι → Set E) (a : ι → StrongDual ℝ E)
    (hcover : ∀ H, Convex.IsFacet C H → ∃ j : ι, facet j = H)
    (ha : ∀ j : ι, IsFacetExposingDir C (facet j) (a j))
    (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C) :
    let b : StrongDual ℝ E :=
      ∑ j ∈ activeFacetIndices facet F, (exposingGap C (facet j) (a j))⁻¹ • a j
    0 < ‖b‖ ∧ ∀ x ∈ affineSpan ℝ F, ∀ y ∈ vertexComp C F, 1 ≤ b (y - x) := by
  intro b
  let σ : ι → ℝ := fun j ↦ exposingGap C (facet j) (a j)
  have hσ_pos (j : ι) : 0 < σ j :=
    exposingGap_pos hC (ha j).mem_nonemptyFaces (ha j).ssubset (ha j).isFaceExposingDir
  have hsep_ext (x : E) (hx : x ∈ affineSpan ℝ F) (v : E) (hv : v ∈ C.extremePoints ℝ \ F) :
      1 ≤ b (v - x) := by
    have hterm_nn (j : ι) (hj : j ∈ activeFacetIndices facet F) :
        0 ≤ (σ j)⁻¹ * a j (v - x) := by
      have hxHj : x ∈ affineSpan ℝ (facet j) :=
        affineSpan_mono ℝ (mem_activeFacetIndices_iff.mp hj) hx
      by_cases hvHj : v ∈ facet j
      · have hvA : v ∈ affineSpan ℝ (facet j) := subset_affineSpan ℝ (facet j) hvHj
        have hax := apply_eq_sInf_of_mem_affineSpan (ha j).isFaceExposingDir hxHj
        have hav := apply_eq_sInf_of_mem_affineSpan (ha j).isFaceExposingDir hvA
        rw [map_sub, hav, hax, sub_self, mul_zero]
      · have hle := exposingGap_le_apply_sub hC (ha j).isFaceExposingDir hxHj
          (subset_vertexComp ⟨hv.1, hvHj⟩)
        exact mul_nonneg (inv_nonneg.mpr (hσ_pos j).le) ((hσ_pos j).le.trans hle)
    have hv_not_inter : v ∉ ⋂ H ∈ activeFacets hC F, H := by
      rw [← eq_biInter_activeFacets hC hF hFC]; exact hv.2
    rw [mem_iInter₂] at hv_not_inter; push Not at hv_not_inter
    obtain ⟨H, hHact, hvnotH⟩ := hv_not_inter
    obtain ⟨hHfacet, hFH⟩ := (mem_activeFacets_iff hC).mp hHact
    obtain ⟨j₀, rfl⟩ := hcover H hHfacet
    have hj₀_mem : j₀ ∈ activeFacetIndices facet F := mem_activeFacetIndices_iff.mpr hFH
    have hxHj₀ : x ∈ affineSpan ℝ (facet j₀) := affineSpan_mono ℝ hFH hx
    have hj₀_ge : 1 ≤ (σ j₀)⁻¹ * a j₀ (v - x) := by
      have hle := exposingGap_le_apply_sub hC (ha j₀).isFaceExposingDir hxHj₀
        (subset_vertexComp ⟨hv.1, hvnotH⟩)
      calc (1 : ℝ) = (σ j₀)⁻¹ * σ j₀ := (inv_mul_cancel₀ (hσ_pos j₀).ne').symm
        _ ≤ (σ j₀)⁻¹ * a j₀ (v - x) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (hσ_pos j₀).le)
    have hb_apply : b (v - x) =
        ∑ j ∈ activeFacetIndices facet F, (σ j)⁻¹ * a j (v - x) := by
      simp [b, σ]
    rw [hb_apply]
    exact hj₀_ge.trans (Finset.single_le_sum (fun j hj ↦ hterm_nn j hj) hj₀_mem)
  have hsep_vc (x : E) (hx : x ∈ affineSpan ℝ F) (y : E) (hy : y ∈ vertexComp C F) :
      1 ≤ b (y - x) := by
    have hsub : vertexComp C F ⊆ {z : E | 1 + b x ≤ b z} := by
      rw [vertexComp_def]
      refine convexHull_min (fun v hv ↦ ?_) ((convex_Ici (1 + b x)).linear_preimage b.toLinearMap)
      have h := hsep_ext x hx v hv; rw [map_sub] at h
      change 1 + b x ≤ b v; linarith
    have hy' : 1 + b x ≤ b y := hsub hy
    rw [map_sub]; linarith
  obtain ⟨x₀, hx₀F⟩ := (mem_nonemptyFaces_iff.mp hF).2
  obtain ⟨y₀, hy₀V⟩ := vertexComp_nonempty hC (mem_nonemptyFaces_iff.mp hF).1 hFC
  have hb_ne : b ≠ 0 := fun hb0 ↦ by
    have h1 := hsep_vc x₀ (subset_affineSpan ℝ F hx₀F) y₀ hy₀V
    rw [hb0] at h1; simp at h1; linarith
  exact ⟨norm_pos_iff.mpr hb_ne, hsep_vc⟩

/-- Strict positivity of the norm of
`∑ j ∈ activeFacetIndices facet F, (exposingGap C (facet j) (a j))⁻¹ • a j` for any proper
nonempty face `F` of `C`. -/
theorem norm_sum_exposingGap_pos {ι : Type*} [Fintype ι] {C F : Set E}
    (hC : Convex.IsPolytope C) (facet : ι → Set E) (a : ι → StrongDual ℝ E)
    (hcover : ∀ H, Convex.IsFacet C H → ∃ j : ι, facet j = H)
    (ha : ∀ j : ι, IsFacetExposingDir C (facet j) (a j))
    (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C) :
    0 < ‖∑ j ∈ activeFacetIndices facet F, (exposingGap C (facet j) (a j))⁻¹ • a j‖ :=
  (exists_sep_sum_activeFacetIndices hC facet a hcover ha hF hFC).1

/-- **Facet-exposing affine-distance lower bound (indexed form)**: for any proper nonempty face `F`
of a convex polytope `C` whose facets are covered by `facet : ι → Set E` with facet-exposing
directions `a : ι → StrongDual ℝ E`,
`1 / ‖∑ j ∈ activeFacetIndices facet F, (exposingGap C (facet j) (a j))⁻¹ • a j‖ ≤
setDist (affineSpan ℝ F) (vertexComp C F)`. -/
theorem one_div_norm_sum_exposingGap_le_setDist_affineSpan {ι : Type*} [Fintype ι] {C F : Set E}
    (hC : Convex.IsPolytope C) (facet : ι → Set E) (a : ι → StrongDual ℝ E)
    (hcover : ∀ H, Convex.IsFacet C H → ∃ j : ι, facet j = H)
    (ha : ∀ j : ι, IsFacetExposingDir C (facet j) (a j))
    (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C) :
    1 / ‖∑ j ∈ activeFacetIndices facet F, (exposingGap C (facet j) (a j))⁻¹ • a j‖ ≤
      setDist (affineSpan ℝ F : Set E) (vertexComp C F) := by
  obtain ⟨hb_pos, hsep⟩ := exists_sep_sum_activeFacetIndices hC facet a hcover ha hF hFC
  let b : StrongDual ℝ E :=
    ∑ j ∈ activeFacetIndices facet F, (exposingGap C (facet j) (a j))⁻¹ • a j
  have hFn := (mem_nonemptyFaces_iff.mp hF).2
  have hFf := (mem_nonemptyFaces_iff.mp hF).1
  refine (le_setDist_iff (hFn.mono (subset_affineSpan ℝ F))
    (vertexComp_nonempty hC hFf hFC)).mpr fun x hx y hy ↦ ?_
  rw [div_le_iff₀ hb_pos]
  calc (1 : ℝ) ≤ b (y - x) := hsep x hx y hy
    _ ≤ ‖b (y - x)‖ := Real.le_norm_self _
    _ ≤ ‖b‖ * ‖y - x‖ := b.le_opNorm (y - x)
    _ = ‖x - y‖ * ‖b‖ := by rw [norm_sub_rev, mul_comm]

/-- **Facet-exposing facial-distance lower bound (indexed lower-bound criterion)**: if `c` bounds
`1 / ‖∑ j ∈ activeFacetIndices facet G, (exposingGap C (facet j) (a j))⁻¹ • a j‖` from below over
all proper nonempty faces `G` of `F` in `C`, then `c ≤ facialDistFrom F C`. -/
theorem le_facialDistFrom_of_forall_le_one_div_norm_sum {ι : Type*} [Fintype ι] {C F : Set E}
    (hC : Convex.IsPolytope C) (facet : ι → Set E) (a : ι → StrongDual ℝ E)
    (hcover : ∀ H, Convex.IsFacet C H → ∃ j : ι, facet j = H)
    (ha : ∀ j : ι, IsFacetExposingDir C (facet j) (a j))
    (hF : F ∈ nonemptyFaces C) (h : F ⊂ C ∨ C.Nontrivial) {c : ℝ}
    (hc : ∀ G ∈ nonemptyFaces F, G ⊂ C →
      c ≤ 1 / ‖∑ j ∈ activeFacetIndices facet G, (exposingGap C (facet j) (a j))⁻¹ • a j‖) :
    c ≤ facialDistFrom F C := by
  rw [facialDistFrom_eq_sInf_setDist_affineSpan hC hF h]
  refine le_csInf ((properNonemptyFaces_nonempty hC hF h).image _) ?_
  rintro _ ⟨G, ⟨hGF, hGC⟩, rfl⟩
  exact (hc G hGF hGC).trans (one_div_norm_sum_exposingGap_le_setDist_affineSpan hC facet a
    hcover ha (mem_nonemptyFaces_trans hC hF hGF) hGC)

/-- **Facet-exposing facial-distance lower bound (indexed `sInf` form)**: for `F ∈ nonemptyFaces C`
with `F ⊂ C ∨ C.Nontrivial`, `facialDistFrom F C` is bounded below by the infimum of
`1 / ‖∑ j ∈ activeFacetIndices facet G, (exposingGap C (facet j) (a j))⁻¹ • a j‖` over
`{G ∈ nonemptyFaces F | G ⊂ C}`. -/
theorem sInf_one_div_norm_sum_exposingGap_le_facialDistFrom {ι : Type*} [Fintype ι] {C F : Set E}
    (hC : Convex.IsPolytope C) (facet : ι → Set E) (a : ι → StrongDual ℝ E)
    (hcover : ∀ H, Convex.IsFacet C H → ∃ j : ι, facet j = H)
    (ha : ∀ j : ι, IsFacetExposingDir C (facet j) (a j))
    (hF : F ∈ nonemptyFaces C) (h : F ⊂ C ∨ C.Nontrivial) :
    sInf ((fun G : Set E ↦
      1 / ‖∑ j ∈ activeFacetIndices facet G, (exposingGap C (facet j) (a j))⁻¹ • a j‖) ''
        {G ∈ nonemptyFaces F | G ⊂ C}) ≤ facialDistFrom F C := by
  have hbdd : BddBelow ((fun G : Set E ↦
      1 / ‖∑ j ∈ activeFacetIndices facet G, (exposingGap C (facet j) (a j))⁻¹ • a j‖) ''
        {G ∈ nonemptyFaces F | G ⊂ C}) :=
    ⟨0, by rintro _ ⟨_, -, rfl⟩; positivity⟩
  exact le_facialDistFrom_of_forall_le_one_div_norm_sum hC facet a hcover ha hF h
    fun G hGF hGC ↦ csInf_le hbdd ⟨G, ⟨hGF, hGC⟩, rfl⟩

omit [FiniteDimensional ℝ E] in
private lemma sum_activeFacets_eq_subtype {C F : Set E} (hC : Convex.IsPolytope C)
    (a : Set E → StrongDual ℝ E) :
    ∑ j ∈ activeFacetIndices (fun j : {H : Set E // H ∈ facetsFinset hC} ↦ j.1) F,
      (exposingGap C j.1 (a j.1))⁻¹ • a j.1 =
      ∑ H ∈ activeFacets hC F, (exposingGap C H (a H))⁻¹ • a H := by
  classical
  exact Finset.sum_bij (fun j _ ↦ j.1)
    (fun j hj ↦ (mem_activeFacets_iff hC).mpr
      ⟨(mem_facetsFinset_iff hC).mp j.2, mem_activeFacetIndices_iff.mp hj⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun H hH ↦ ⟨⟨H, activeFacets_subset_facetsFinset hC F hH⟩,
      mem_activeFacetIndices_iff.mpr ((mem_activeFacets_iff hC).mp hH).2, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Facet-exposing lower bound over `facetsFinset hC`**: positivity of
`‖∑ H ∈ activeFacets hC F, (exposingGap C H (a H))⁻¹ • a H‖`. -/
theorem norm_sum_activeFacets_pos {C F : Set E} (hC : Convex.IsPolytope C)
    (a : Set E → StrongDual ℝ E) (ha : ∀ H ∈ facetsFinset hC, IsFaceExposingDir C H (a H))
    (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C) :
    0 < ‖∑ H ∈ activeFacets hC F, (exposingGap C H (a H))⁻¹ • a H‖ := by
  rw [← sum_activeFacets_eq_subtype hC a]
  exact norm_sum_exposingGap_pos hC (fun j : {H : Set E // H ∈ facetsFinset hC} ↦ j.1)
    (fun j ↦ a j.1) (fun H hH ↦ ⟨⟨H, (mem_facetsFinset_iff hC).mpr hH⟩, rfl⟩)
    (fun j ↦ ⟨(mem_facetsFinset_iff hC).mp j.2, ha j.1 j.2⟩) hF hFC

/-- **Facet-exposing affine-distance lower bound over `facetsFinset hC`**. -/
theorem one_div_norm_sum_activeFacets_le_setDist_affineSpan {C F : Set E}
    (hC : Convex.IsPolytope C) (a : Set E → StrongDual ℝ E)
    (ha : ∀ H ∈ facetsFinset hC, IsFaceExposingDir C H (a H))
    (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C) :
    1 / ‖∑ H ∈ activeFacets hC F, (exposingGap C H (a H))⁻¹ • a H‖ ≤
      setDist (affineSpan ℝ F : Set E) (vertexComp C F) := by
  rw [← sum_activeFacets_eq_subtype hC a]
  exact one_div_norm_sum_exposingGap_le_setDist_affineSpan hC
    (fun j : {H : Set E // H ∈ facetsFinset hC} ↦ j.1) (fun j ↦ a j.1)
    (fun H hH ↦ ⟨⟨H, (mem_facetsFinset_iff hC).mpr hH⟩, rfl⟩)
    (fun j ↦ ⟨(mem_facetsFinset_iff hC).mp j.2, ha j.1 j.2⟩) hF hFC

/-- **Facet-exposing facial-distance lower bound over `facetsFinset hC` (`sInf` form)**. -/
theorem sInf_one_div_norm_sum_activeFacets_le_facialDistFrom {C F : Set E}
    (hC : Convex.IsPolytope C) (a : Set E → StrongDual ℝ E)
    (ha : ∀ H ∈ facetsFinset hC, IsFaceExposingDir C H (a H))
    (hF : F ∈ nonemptyFaces C) (h : F ⊂ C ∨ C.Nontrivial) :
    sInf ((fun G : Set E ↦
      1 / ‖∑ H ∈ activeFacets hC G, (exposingGap C H (a H))⁻¹ • a H‖) ''
        {G ∈ nonemptyFaces F | G ⊂ C}) ≤ facialDistFrom F C := by
  rw [facialDistFrom_eq_sInf_setDist_affineSpan hC hF h]
  have hbdd : BddBelow ((fun G : Set E ↦
      1 / ‖∑ H ∈ activeFacets hC G, (exposingGap C H (a H))⁻¹ • a H‖) ''
        {G ∈ nonemptyFaces F | G ⊂ C}) := ⟨0, by rintro _ ⟨_, -, rfl⟩; positivity⟩
  refine le_csInf ((properNonemptyFaces_nonempty hC hF h).image _) ?_
  rintro _ ⟨G, ⟨hGF, hGC⟩, rfl⟩
  exact (csInf_le hbdd ⟨G, ⟨hGF, hGC⟩, rfl⟩).trans
    (one_div_norm_sum_activeFacets_le_setDist_affineSpan hC a ha
      (mem_nonemptyFaces_trans hC hF hGF) hGC)

/-! #### Harmonic facet bounds (Corollary 4.2) -/

/-- **Harmonic incident-facet lower bound**: for any nontrivial convex polytope `C` and any
`F ∈ nonemptyFaces C`, with $\delta(H) = \mathrm{dist}(\mathrm{aff}(H), \mathcal{C}[H])$,
`1 / (∑ H ∈ incidentFacets hC F, 1 / δ H) ≤ facialDistFrom F C`. -/
theorem one_div_sum_incidentFacets_le_facialDistFrom {C F : Set E}
    (hC : Convex.IsPolytope C) (hCn : C.Nontrivial) (hF : F ∈ nonemptyFaces C) :
    1 / (∑ H ∈ incidentFacets hC F,
        1 / setDist (affineSpan ℝ H : Set E) (vertexComp C H)) ≤
      facialDistFrom F C := by
  classical
  let δ : Set E → ℝ := fun H ↦ setDist (affineSpan ℝ H : Set E) (vertexComp C H)
  have hex (H : Set E) : ∃ a : StrongDual ℝ E,
      H ∈ facetsFinset hC → IsFaceExposingDir C H a ∧ exposingGap C H a = δ H := by
    by_cases hH : H ∈ facetsFinset hC
    · obtain ⟨a, ha, heq⟩ := exists_isFacetExposingDir_exposingGap_eq_setDist_affineSpan hC
        ((mem_facetsFinset_iff hC).mp hH)
      exact ⟨a, fun _ ↦ ⟨ha.isFaceExposingDir, heq⟩⟩
    · exact ⟨0, fun h ↦ False.elim (hH h)⟩
  choose a ha using hex
  have ha_dir : ∀ H ∈ facetsFinset hC, IsFaceExposingDir C H (a H) := fun H hH ↦ (ha H hH).1
  rw [facialDistFrom_eq_sInf_setDist_affineSpan hC hF (Or.inr hCn)]
  refine le_csInf ((properNonemptyFaces_nonempty_of_nontrivial hC hCn hF).image _) ?_
  rintro _ ⟨G, ⟨hGF, hGC⟩, rfl⟩
  have hGC_face : G ∈ nonemptyFaces C := mem_nonemptyFaces_trans hC hF hGF
  have hb_pos : 0 < ‖∑ H ∈ activeFacets hC G, (exposingGap C H (a H))⁻¹ • a H‖ :=
    norm_sum_activeFacets_pos hC a ha_dir hGC_face hGC
  have hb_bound : 1 / ‖∑ H ∈ activeFacets hC G, (exposingGap C H (a H))⁻¹ • a H‖ ≤
      setDist (affineSpan ℝ G : Set E) (vertexComp C G) :=
    one_div_norm_sum_activeFacets_le_setDist_affineSpan hC a ha_dir hGC_face hGC
  have hact_sub_inc : activeFacets hC G ⊆ incidentFacets hC F := fun H hH ↦ by
    obtain ⟨hHfacet, hGH⟩ := (mem_activeFacets_iff hC).mp hH
    have hGFsub : G ⊆ F := (mem_nonemptyFaces_iff.mp hGF).1.subset
    have hGne : G.Nonempty := (mem_nonemptyFaces_iff.mp hGF).2
    exact (mem_incidentFacets_iff hC).mpr ⟨hHfacet, hGne.mono (subset_inter hGFsub hGH)⟩
  have hδ_pos (H : Set E) (hH : H ∈ facetsFinset hC) : 0 < δ H := by
    have hHf := (mem_facetsFinset_iff hC).mp hH
    exact setDist_affineSpan_vertexComp_pos hC
      (mem_nonemptyFaces_iff.mpr ⟨hHf.isFace, hHf.nonempty⟩) hHf.ssubset
  have hnorm_le : ‖∑ H ∈ activeFacets hC G, (exposingGap C H (a H))⁻¹ • a H‖ ≤
      ∑ H ∈ incidentFacets hC F, 1 / δ H := by
    calc ‖∑ H ∈ activeFacets hC G, (exposingGap C H (a H))⁻¹ • a H‖
        ≤ ∑ H ∈ activeFacets hC G, ‖(exposingGap C H (a H))⁻¹ • a H‖ := norm_sum_le _ _
      _ = ∑ H ∈ activeFacets hC G, 1 / δ H := by
          refine Finset.sum_congr rfl fun H hH ↦ ?_
          have hHf : H ∈ facetsFinset hC := activeFacets_subset_facetsFinset hC G hH
          rw [(ha H hHf).2, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδ_pos H hHf).le),
            (ha H hHf).1.norm_eq_one, mul_one, one_div]
      _ ≤ ∑ H ∈ incidentFacets hC F, 1 / δ H :=
          Finset.sum_le_sum_of_subset_of_nonneg hact_sub_inc fun H hH _ ↦
            one_div_nonneg.mpr (hδ_pos H (incidentFacets_subset_facetsFinset hC F hH)).le
  exact (one_div_le_one_div_of_le hb_pos hnorm_le).trans hb_bound

/-- **Harmonic facet lower bound on `facialDist C`**: for any nontrivial convex polytope `C`,
`1 / (∑ H ∈ facetsFinset hC, 1 / δ H) ≤ facialDist C`. -/
theorem one_div_sum_facetsFinset_le_facialDist {C : Set E}
    (hC : Convex.IsPolytope C) (hCn : C.Nontrivial) :
    1 / (∑ H ∈ facetsFinset hC,
        1 / setDist (affineSpan ℝ H : Set E) (vertexComp C H)) ≤
      facialDist C := by
  rw [facialDist_def, ← incidentFacets_self hC]
  exact one_div_sum_incidentFacets_le_facialDistFrom hC hCn (self_mem_nonemptyFaces hCn.nonempty)

/-- **Facet upper bound on `facialDist C`**: for every facet `H ∈ facetsFinset hC` of a convex
polytope `C`, `facialDist C ≤ setDist (affineSpan ℝ H) (vertexComp C H)`. -/
theorem facialDist_le_setDist_affineSpan_of_mem_facetsFinset {C H : Set E}
    (hC : Convex.IsPolytope C) (hH : H ∈ facetsFinset hC) :
    facialDist C ≤ setDist (affineSpan ℝ H : Set E) (vertexComp C H) := by
  have hHf : Convex.IsFacet C H := (mem_facetsFinset_iff hC).mp hH
  have hHne : H ∈ nonemptyFaces C := mem_nonemptyFaces_iff.mpr ⟨hHf.isFace, hHf.nonempty⟩
  have hCn : C.Nontrivial := nontrivial_of_mem_nonemptyFaces_of_ssubset hHne hHf.ssubset
  rw [facialDist_eq_sInf_setDist_affineSpan hC hCn]
  exact csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact setDist_nonneg _ _⟩
    ⟨H, ⟨hHne, hHf.ssubset⟩, rfl⟩

/-- **Minimum-over-facets upper bound on `facialDist C`**: for any nontrivial convex polytope `C`,
`facialDist C ≤ sInf ((fun H ↦ setDist (affineSpan ℝ H) (vertexComp C H)) '' facetsFinset hC)`. -/
theorem facialDist_le_sInf_facetsFinset {C : Set E}
    (hC : Convex.IsPolytope C) (hCn : C.Nontrivial) :
    facialDist C ≤
      sInf ((fun H : Set E ↦ setDist (affineSpan ℝ H : Set E) (vertexComp C H)) ''
        (facetsFinset hC : Set (Set E))) := by
  refine le_csInf (((facetsFinset_nonempty hC hCn).to_set).image _) ?_
  rintro _ ⟨H, hH, rfl⟩
  exact facialDist_le_setDist_affineSpan_of_mem_facetsFinset hC hH

/-- **Indexed harmonic incident-facet lower bound**: if `facet : ι → Set E` bijects `ι` onto the
facets of `C`, then
`1 / (∑ j ∈ incidentFacetIndices facet F, 1 / δ (facet j)) ≤ facialDistFrom F C`. -/
theorem one_div_sum_incidentFacetIndices_le_facialDistFrom {ι : Type*} [Fintype ι] {C F : Set E}
    (hC : Convex.IsPolytope C) (hCn : C.Nontrivial) (facet : ι → Set E)
    (hfacets : ∀ H, Convex.IsFacet C H ↔ ∃ j : ι, facet j = H)
    (hinj : Function.Injective facet) (hF : F ∈ nonemptyFaces C) :
    1 / (∑ j ∈ incidentFacetIndices facet F,
        1 / setDist (affineSpan ℝ (facet j) : Set E) (vertexComp C (facet j))) ≤
      facialDistFrom F C := by
  have hsum : ∑ j ∈ incidentFacetIndices facet F,
      1 / setDist (affineSpan ℝ (facet j) : Set E) (vertexComp C (facet j)) =
      ∑ H ∈ incidentFacets hC F,
        1 / setDist (affineSpan ℝ H : Set E) (vertexComp C H) := by
    refine Finset.sum_bij (fun j _ ↦ facet j)
      (fun j hj ↦ (mem_incidentFacets_iff hC).mpr
        ⟨(hfacets (facet j)).mpr ⟨j, rfl⟩, mem_incidentFacetIndices_iff.mp hj⟩)
      (fun _ _ _ _ h ↦ hinj h)
      (fun H hH ↦ by
        obtain ⟨hHf, hFH⟩ := (mem_incidentFacets_iff hC).mp hH
        obtain ⟨j, rfl⟩ := (hfacets H).mp hHf
        exact ⟨j, mem_incidentFacetIndices_iff.mpr hFH, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]
  exact one_div_sum_incidentFacets_le_facialDistFrom hC hCn hF

/-- **Indexed harmonic facet bounds on `facialDist C`** (`j : ι`, e.g. `ι = Fin m`). -/
theorem one_div_sum_facet_le_facialDist_and_le_min {ι : Type*} [Fintype ι] {C : Set E}
    (hC : Convex.IsPolytope C) (hCn : C.Nontrivial) (facet : ι → Set E)
    (hfacets : ∀ H, Convex.IsFacet C H ↔ ∃ j : ι, facet j = H)
    (hinj : Function.Injective facet) :
    1 / (∑ j : ι, 1 / setDist (affineSpan ℝ (facet j) : Set E) (vertexComp C (facet j))) ≤
        facialDist C ∧
      ∀ j : ι, facialDist C ≤
        setDist (affineSpan ℝ (facet j) : Set E) (vertexComp C (facet j)) := by
  refine ⟨?_, fun j ↦ facialDist_le_setDist_affineSpan_of_mem_facetsFinset hC
    ((mem_facetsFinset_iff hC).mpr ((hfacets (facet j)).mpr ⟨j, rfl⟩))⟩
  have huniv : incidentFacetIndices facet C = Finset.univ := by
    ext j; simp only [mem_incidentFacetIndices_iff, Finset.mem_univ, iff_true]
    have hfj : Convex.IsFacet C (facet j) := (hfacets (facet j)).mpr ⟨j, rfl⟩
    rw [inter_eq_right.mpr hfj.isFace.subset]; exact hfj.nonempty
  rw [facialDist_def, ← huniv]
  exact one_div_sum_incidentFacetIndices_le_facialDistFrom hC hCn facet hfacets hinj
    (self_mem_nonemptyFaces hCn.nonempty)

end FacetBounds

/-! ### Inner-product / Euclidean specialization -/

section InnerFacetBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector `u : E` in a real inner-product space is an **inner face-exposing direction** of `F`
in `C` if `‖u‖ = 1` and $F = \arg\min\{\langle u, x \rangle \mid x \in C\}$. -/
@[expose] def IsInnerFaceExposingDir (C F : Set E) (u : E) : Prop :=
  ‖u‖ = 1 ∧ F = {x ∈ C | ∀ y ∈ C, inner ℝ u x ≤ inner ℝ u y}

theorem isInnerFaceExposingDir_def (C F : Set E) (u : E) :
    IsInnerFaceExposingDir C F u =
      (‖u‖ = 1 ∧ F = {x ∈ C | ∀ y ∈ C, inner ℝ u x ≤ inner ℝ u y}) := rfl

@[simp, grind =]
theorem isInnerFaceExposingDir_iff {C F : Set E} {u : E} :
    IsInnerFaceExposingDir C F u ↔
      ‖u‖ = 1 ∧ F = {x ∈ C | ∀ y ∈ C, inner ℝ u x ≤ inner ℝ u y} := Iff.rfl

/-- A vector `u : E` is an **inner facet-exposing direction** of `F` in `C` if `Convex.IsFacet C F`
and `IsInnerFaceExposingDir C F u`. -/
@[expose] def IsInnerFacetExposingDir (C F : Set E) (u : E) : Prop :=
  Convex.IsFacet C F ∧ IsInnerFaceExposingDir C F u

theorem isInnerFacetExposingDir_def (C F : Set E) (u : E) :
    IsInnerFacetExposingDir C F u = (Convex.IsFacet C F ∧ IsInnerFaceExposingDir C F u) := rfl

@[simp, grind =]
theorem isInnerFacetExposingDir_iff {C F : Set E} {u : E} :
    IsInnerFacetExposingDir C F u ↔ Convex.IsFacet C F ∧ IsInnerFaceExposingDir C F u := Iff.rfl

/-- The translation-invariant **inner exposing gap**
$\sigma(u) = \inf_{v \in \mathrm{vert}(C) \setminus F} \langle u, v \rangle -
\inf_{x \in C} \langle u, x \rangle$. -/
@[expose] noncomputable def innerExposingGap (C F : Set E) (u : E) : ℝ :=
  sInf ((fun v ↦ inner ℝ u v) '' (C.extremePoints ℝ \ F)) - sInf ((fun x ↦ inner ℝ u x) '' C)

theorem innerExposingGap_def (C F : Set E) (u : E) :
    innerExposingGap C F u =
      sInf ((fun v ↦ inner ℝ u v) '' (C.extremePoints ℝ \ F)) -
        sInf ((fun x ↦ inner ℝ u x) '' C) := rfl

section CompleteInner

variable [FiniteDimensional ℝ E]

/-- Riesz bridge between `IsFaceExposingDir` and `IsInnerFaceExposingDir` via
`InnerProductSpace.toDual ℝ E`. -/
theorem isFaceExposingDir_toDual_iff {C F : Set E} {u : E} :
    IsFaceExposingDir C F (InnerProductSpace.toDual ℝ E u) ↔ IsInnerFaceExposingDir C F u := by
  simp [isFaceExposingDir_iff, isInnerFaceExposingDir_iff]

/-- Riesz bridge between `IsFacetExposingDir` and `IsInnerFacetExposingDir` via
`InnerProductSpace.toDual ℝ E`. -/
theorem isFacetExposingDir_toDual_iff {C F : Set E} {u : E} :
    IsFacetExposingDir C F (InnerProductSpace.toDual ℝ E u) ↔ IsInnerFacetExposingDir C F u := by
  simp [isFacetExposingDir_iff, isInnerFacetExposingDir_iff]

/-- Riesz bridge between `exposingGap` and `innerExposingGap` via `InnerProductSpace.toDual ℝ E`. -/
@[simp]
theorem exposingGap_toDual (C F : Set E) (u : E) :
    exposingGap C F (InnerProductSpace.toDual ℝ E u) = innerExposingGap C F u := rfl

/-- When `inner ℝ u x = 0` at some point `x ∈ F` exposed by `u`, `innerExposingGap C F u` reduces
to `sInf ((fun v ↦ inner ℝ u v) '' (C.extremePoints ℝ \ F))`. -/
theorem innerExposingGap_eq_sInf_of_inner_eq_zero {C F : Set E} {u : E}
    (hu : IsInnerFaceExposingDir C F u) {x : E} (hx : x ∈ F) (hx0 : inner ℝ u x = 0) :
    innerExposingGap C F u = sInf ((fun v ↦ inner ℝ u v) '' (C.extremePoints ℝ \ F)) := by
  rw [← exposingGap_toDual]
  exact exposingGap_eq_unshifted_of_apply_eq_zero (isFaceExposingDir_toDual_iff.mpr hu) hx hx0

theorem innerExposingGap_pos {C F : Set E} {u : E}
    (hC : Convex.IsPolytope C) (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C)
    (hu : IsInnerFaceExposingDir C F u) :
    0 < innerExposingGap C F u :=
  exposingGap_toDual C F u ▸ exposingGap_pos hC hF hFC (isFaceExposingDir_toDual_iff.mpr hu)

theorem innerExposingGap_le_setDist_affineSpan {C F : Set E} {u : E}
    (hC : Convex.IsPolytope C) (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C)
    (hu : IsInnerFaceExposingDir C F u) :
    innerExposingGap C F u ≤ setDist (affineSpan ℝ F : Set E) (vertexComp C F) :=
  exposingGap_toDual C F u ▸
    exposingGap_le_setDist_affineSpan hC hF hFC (isFaceExposingDir_toDual_iff.mpr hu)

/-- In a finite-dimensional real inner-product space, every proper nonempty face `F` of a convex
polytope `C` admits a unit vector `u` with `IsInnerFaceExposingDir C F u` and
`innerExposingGap C F u = setDist (affineSpan ℝ F) (vertexComp C F)`. -/
theorem exists_isInnerFaceExposingDir_innerExposingGap_eq_setDist_affineSpan {C F : Set E}
    (hC : Convex.IsPolytope C) (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C) :
    ∃ u : E, IsInnerFaceExposingDir C F u ∧
      innerExposingGap C F u = setDist (affineSpan ℝ F : Set E) (vertexComp C F) := by
  obtain ⟨a, ha, heq⟩ := exists_isFaceExposingDir_exposingGap_eq_setDist_affineSpan hC hF hFC
  refine ⟨(InnerProductSpace.toDual ℝ E).symm a, ?_, ?_⟩
  · rwa [← isFaceExposingDir_toDual_iff, LinearIsometryEquiv.apply_symm_apply]
  · rwa [← exposingGap_toDual, LinearIsometryEquiv.apply_symm_apply]

private lemma norm_toDual_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → E) :
    ‖∑ j ∈ s, c j • InnerProductSpace.toDual ℝ E (u j)‖ = ‖∑ j ∈ s, c j • u j‖ := by
  have hlin : ∑ j ∈ s, c j • InnerProductSpace.toDual ℝ E (u j) =
      InnerProductSpace.toDual ℝ E (∑ j ∈ s, c j • u j) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ (map_smul _ (c j) (u j)).symm
  rw [hlin, LinearIsometryEquiv.norm_map]

/-- Positivity of
`‖∑ j ∈ activeFacetIndices facet F, (innerExposingGap C (facet j) (u j))⁻¹ • u j‖` in an
inner-product space. -/
theorem norm_sum_innerExposingGap_pos {ι : Type*} [Fintype ι] {C F : Set E}
    (hC : Convex.IsPolytope C) (facet : ι → Set E) (u : ι → E)
    (hcover : ∀ H, Convex.IsFacet C H → ∃ j : ι, facet j = H)
    (hu : ∀ j : ι, IsInnerFacetExposingDir C (facet j) (u j))
    (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C) :
    0 < ‖∑ j ∈ activeFacetIndices facet F, (innerExposingGap C (facet j) (u j))⁻¹ • u j‖ := by
  rw [← norm_toDual_sum]
  exact norm_sum_exposingGap_pos hC facet (fun j ↦ InnerProductSpace.toDual ℝ E (u j)) hcover
    (fun j ↦ isFacetExposingDir_toDual_iff.mpr (hu j)) hF hFC

/-- **Inner-product facet-exposing affine-distance lower bound**: for any proper nonempty face `F`
of a convex polytope `C` in a finite-dimensional real inner-product space,
`1 / ‖∑ j ∈ activeFacetIndices facet F, (innerExposingGap C (facet j) (u j))⁻¹ • u j‖ ≤
setDist (affineSpan ℝ F) (vertexComp C F)`. -/
theorem one_div_norm_sum_innerExposingGap_le_setDist_affineSpan {ι : Type*} [Fintype ι]
    {C F : Set E} (hC : Convex.IsPolytope C) (facet : ι → Set E) (u : ι → E)
    (hcover : ∀ H, Convex.IsFacet C H → ∃ j : ι, facet j = H)
    (hu : ∀ j : ι, IsInnerFacetExposingDir C (facet j) (u j))
    (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C) :
    1 / ‖∑ j ∈ activeFacetIndices facet F, (innerExposingGap C (facet j) (u j))⁻¹ • u j‖ ≤
      setDist (affineSpan ℝ F : Set E) (vertexComp C F) := by
  rw [← norm_toDual_sum]
  exact one_div_norm_sum_exposingGap_le_setDist_affineSpan hC facet
    (fun j ↦ InnerProductSpace.toDual ℝ E (u j)) hcover
    (fun j ↦ isFacetExposingDir_toDual_iff.mpr (hu j)) hF hFC

/-- **Inner-product facet-exposing lower bound on `facialDistFrom F C` (criterion form)**. -/
theorem le_facialDistFrom_of_forall_le_one_div_norm_sum_inner {ι : Type*} [Fintype ι]
    {C F : Set E} (hC : Convex.IsPolytope C) (facet : ι → Set E) (u : ι → E)
    (hcover : ∀ H, Convex.IsFacet C H → ∃ j : ι, facet j = H)
    (hu : ∀ j : ι, IsInnerFacetExposingDir C (facet j) (u j))
    (hF : F ∈ nonemptyFaces C) (h : F ⊂ C ∨ C.Nontrivial) {c : ℝ}
    (hc : ∀ G ∈ nonemptyFaces F, G ⊂ C →
      c ≤ 1 / ‖∑ j ∈ activeFacetIndices facet G,
        (innerExposingGap C (facet j) (u j))⁻¹ • u j‖) :
    c ≤ facialDistFrom F C :=
  le_facialDistFrom_of_forall_le_one_div_norm_sum hC facet
    (fun j ↦ InnerProductSpace.toDual ℝ E (u j)) hcover
    (fun j ↦ isFacetExposingDir_toDual_iff.mpr (hu j)) hF h fun G hGF hGC ↦ by
    simp only [exposingGap_toDual]
    rw [norm_toDual_sum]
    exact hc G hGF hGC

/-- **Inner-product facet-exposing lower bound on `facialDist C` (criterion form)**. -/
theorem le_facialDist_of_forall_le_one_div_norm_sum_inner {ι : Type*} [Fintype ι] {C : Set E}
    (hC : Convex.IsPolytope C) (hCn : C.Nontrivial) (facet : ι → Set E) (u : ι → E)
    (hcover : ∀ H, Convex.IsFacet C H → ∃ j : ι, facet j = H)
    (hu : ∀ j : ι, IsInnerFacetExposingDir C (facet j) (u j)) {c : ℝ}
    (hc : ∀ G ∈ nonemptyFaces C, G ⊂ C →
      c ≤ 1 / ‖∑ j ∈ activeFacetIndices facet G,
        (innerExposingGap C (facet j) (u j))⁻¹ • u j‖) :
    c ≤ facialDist C :=
  facialDist_def C ▸ le_facialDistFrom_of_forall_le_one_div_norm_sum_inner hC facet u hcover hu
    (self_mem_nonemptyFaces hCn.nonempty) (Or.inr hCn) hc

/-- **Inner-product facet-exposing lower bound on `facialDistFrom F C` (`sInf` form)**. -/
theorem sInf_one_div_norm_sum_innerExposingGap_le_facialDistFrom {ι : Type*} [Fintype ι]
    {C F : Set E} (hC : Convex.IsPolytope C) (facet : ι → Set E) (u : ι → E)
    (hcover : ∀ H, Convex.IsFacet C H → ∃ j : ι, facet j = H)
    (hu : ∀ j : ι, IsInnerFacetExposingDir C (facet j) (u j))
    (hF : F ∈ nonemptyFaces C) (h : F ⊂ C ∨ C.Nontrivial) :
    sInf ((fun G : Set E ↦
      1 / ‖∑ j ∈ activeFacetIndices facet G, (innerExposingGap C (facet j) (u j))⁻¹ • u j‖) ''
        {G ∈ nonemptyFaces F | G ⊂ C}) ≤ facialDistFrom F C := by
  have heq : (fun G : Set E ↦
      1 / ‖∑ j ∈ activeFacetIndices facet G, (innerExposingGap C (facet j) (u j))⁻¹ • u j‖) =
      (fun G : Set E ↦ 1 / ‖∑ j ∈ activeFacetIndices facet G,
        (exposingGap C (facet j) (InnerProductSpace.toDual ℝ E (u j)))⁻¹ •
          InnerProductSpace.toDual ℝ E (u j)‖) := by
    ext G; simp [norm_toDual_sum]
  rw [heq]
  exact sInf_one_div_norm_sum_exposingGap_le_facialDistFrom hC facet
    (fun j ↦ InnerProductSpace.toDual ℝ E (u j)) hcover
    (fun j ↦ isFacetExposingDir_toDual_iff.mpr (hu j)) hF h

end CompleteInner

end InnerFacetBounds

/-! ### Shifted-square counterexample to the unshifted exposing gap expression -/

section ShiftedSquareCounterexample

private abbrev mkE2 (x₀ x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm ![x₀, x₁]

private lemma mem_shiftedSquare_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm ''
        Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (2 : ℝ) 3) ↔
      x 0 ∈ Set.Icc (2 : ℝ) 3 ∧ x 1 ∈ Set.Icc (2 : ℝ) 3 := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨hf 0 (mem_univ 0), hf 1 (mem_univ 1)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ) x, ?_, LinearEquiv.symm_apply_apply _ x⟩
    intro i _; fin_cases i <;> assumption

private lemma isFacet_shiftedSquare_side {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hspanC : Module.finrank ℝ (vectorSpan ℝ C) = 2) {c : ℝ}
    {v₀ v₁ : EuclideanSpace ℝ (Fin 2)} (hv₀ : v₀ ∈ C) (hv₁ : v₁ ∈ C)
    (hv₀0 : v₀ 0 = c) (hv₁0 : v₁ 0 = c)
    (hdiff : v₁ - v₀ = EuclideanSpace.single 1 (1 : ℝ))
    {u : EuclideanSpace ℝ (Fin 2)} (hdir : IsInnerFaceExposingDir C {x ∈ C | x 0 = c} u) :
    Convex.IsFacet C {x ∈ C | x 0 = c} := by
  have he₁_ne : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h; simp at this
  rw [Convex.isFacet_iff_finrank_vectorSpan, hspanC]
  have hv₀F : v₀ ∈ {x ∈ C | x 0 = c} := ⟨hv₀, hv₀0⟩
  have hv₁F : v₁ ∈ {x ∈ C | x 0 = c} := ⟨hv₁, hv₁0⟩
  have hspanF : vectorSpan ℝ {x ∈ C | x 0 = c} =
      Submodule.span ℝ {EuclideanSpace.single 1 (1 : ℝ)} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (singleton_subset_iff.mpr
      (hdiff ▸ vsub_mem_vectorSpan ℝ hv₁F hv₀F)))
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hxF, y, hyF, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨x 1 - y 1, by
      ext i; fin_cases i <;> simp [hxF.2, hyF.2]⟩
  rw [hspanF, finrank_span_singleton he₁_ne]
  exact ⟨(isFaceExposingDir_toDual_iff.mpr hdir).isFace, ⟨v₀, hv₀F⟩, rfl⟩

private abbrev shiftedSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm '' Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (2 : ℝ) 3)

private lemma isPolytope_and_extremePoints_shiftedSquare :
    Convex.IsPolytope shiftedSquare ∧ shiftedSquare.Nontrivial ∧
      shiftedSquare.extremePoints ℝ = {mkE2 2 2, mkE2 2 3, mkE2 3 2, mkE2 3 3} ∧
      Module.finrank ℝ (vectorSpan ℝ shiftedSquare) = 2 := by
  classical
  let v₀₀ := mkE2 2 2; let v₀₁ := mkE2 2 3; let v₁₀ := mkE2 3 2; let v₁₁ := mkE2 3 3
  let V : Finset (EuclideanSpace ℝ (Fin 2)) := {v₀₀, v₀₁, v₁₀, v₁₁}
  have hv₀₀C : v₀₀ ∈ shiftedSquare :=
    (mem_shiftedSquare_iff v₀₀).mpr ⟨by norm_num [v₀₀], by norm_num [v₀₀]⟩
  have hv₀₁C : v₀₁ ∈ shiftedSquare :=
    (mem_shiftedSquare_iff v₀₁).mpr ⟨by norm_num [v₀₁], by norm_num [v₀₁]⟩
  have hv₁₀C : v₁₀ ∈ shiftedSquare :=
    (mem_shiftedSquare_iff v₁₀).mpr ⟨by norm_num [v₁₀], by norm_num [v₁₀]⟩
  have hv₁₁C : v₁₁ ∈ shiftedSquare :=
    (mem_shiftedSquare_iff v₁₁).mpr ⟨by norm_num [v₁₁], by norm_num [v₁₁]⟩
  have hCconv : Convex ℝ shiftedSquare := (convex_pi fun _ _ ↦ convex_Icc (2 : ℝ) 3).linear_image
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap
  have hC_hull : convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) = shiftedSquare := by
    refine Subset.antisymm (convexHull_min (fun z hz ↦ by
      simp only [V, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption) hCconv) fun x hx ↦ ?_
    obtain ⟨⟨hx0lo, hx0hi⟩, ⟨hx1lo, hx1hi⟩⟩ := (mem_shiftedSquare_iff x).mp hx
    let s : ℝ := x 0 - 2; let t : ℝ := x 1 - 2
    have hs0 : 0 ≤ s := by linarith
    have hs1 : 0 ≤ 1 - s := by dsimp [s]; linarith
    have ht0 : 0 ≤ t := by linarith
    have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
    let w : Fin 4 → ℝ := ![(1 - s) * (1 - t), (1 - s) * t, s * (1 - t), s * t]
    let p : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![v₀₀, v₀₁, v₁₀, v₁₁]
    have hmemV (k : Fin 4) : p k ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (by fin_cases k <;> simp [p, V])
    have hw_nn (k : Fin 4) : 0 ≤ w k := by
      fin_cases k <;> dsimp [w] <;> positivity
    have hw_sum : ∑ k : Fin 4, w k = 1 := by
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, w]
      ring
    have hx_sum : ∑ k : Fin 4, w k • p k = x := by
      have hm0 (a b : ℝ) : (mkE2 a b) 0 = a := by simp [mkE2]
      have hm1 (a b : ℝ) : (mkE2 a b) 1 = b := by simp [mkE2]
      ext i
      simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, w, p, v₀₀, v₀₁, v₁₀, v₁₁, s, t]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, hm0]; ring
      · simp only [Fin.mk_one, Fin.isValue, hm1]; ring
    rw [← hx_sum]
    exact (convex_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))).sum_mem
      (t := Finset.univ) (w := w) (z := p) (fun k _ ↦ hw_nn k) hw_sum (fun k _ ↦ hmemV k)
  have hextC : shiftedSquare.extremePoints ℝ = {v₀₀, v₀₁, v₁₀, v₁₁} := by
    refine Subset.antisymm ?_ ?_
    · have hsub : (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ ⊆
          (V : Set (EuclideanSpace ℝ (Fin 2))) := extremePoints_convexHull_subset
      rwa [hC_hull, Finset.coe_insert, Finset.coe_insert, Finset.coe_insert,
        Finset.coe_singleton] at hsub
    · intro v hv
      have hv_in : v ∈ shiftedSquare ∧ (v 0 = 2 ∨ v 0 = 3) ∧ (v 1 = 2 ∨ v 1 = 3) := by
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨hv₀₀C, Or.inl rfl, Or.inl rfl⟩
        · exact ⟨hv₀₁C, Or.inl rfl, Or.inr rfl⟩
        · exact ⟨hv₁₀C, Or.inr rfl, Or.inl rfl⟩
        · exact ⟨hv₁₁C, Or.inr rfl, Or.inr rfl⟩
      refine ⟨hv_in.1, fun x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
      ext i
      have hxI := (mem_shiftedSquare_iff x).mp hx; have hyI := (mem_shiftedSquare_iff y).mp hy
      have hextI := extremePoints_Icc (by norm_num : (2 : ℝ) ≤ 3)
      have hopen (j : Fin 2) : v j ∈ openSegment ℝ (x j) (y j) := ⟨a, b, ha, hb, hab, by
        simpa [smul_eq_mul] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j) hcomb⟩
      fin_cases i
      · exact ((Set.ext_iff.mp hextI (v 0)).mpr hv_in.2.1).2 hxI.1 hyI.1 (hopen 0)
      · exact ((Set.ext_iff.mp hextI (v 1)).mpr hv_in.2.2).2 hxI.2 hyI.2 (hopen 1)
  have hspanC : Module.finrank ℝ (vectorSpan ℝ shiftedSquare) = 2 := by
    have htop : vectorSpan ℝ shiftedSquare = ⊤ := top_unique fun w _ ↦ by
      have he₀V : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ∈
          vectorSpan ℝ shiftedSquare :=
        (show v₁₀ - v₀₀ = EuclideanSpace.single 0 1 by ext i; fin_cases i <;> norm_num [v₁₀, v₀₀]) ▸
          vsub_mem_vectorSpan ℝ hv₁₀C hv₀₀C
      have he₁V : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ∈
          vectorSpan ℝ shiftedSquare :=
        (show v₀₁ - v₀₀ = EuclideanSpace.single 1 1 by ext i; fin_cases i <;> norm_num [v₀₁, v₀₀]) ▸
          vsub_mem_vectorSpan ℝ hv₀₁C hv₀₀C
      rw [show w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 by
        ext i; fin_cases i <;> simp]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ he₀V) (Submodule.smul_mem _ _ he₁V)
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  exact ⟨⟨V, hC_hull⟩, ⟨v₀₀, hv₀₀C, v₁₀, hv₁₀C, fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    norm_num [v₀₀, v₁₀] at h0⟩, hextC, hspanC⟩

/-- **Concrete evaluation on the shifted square $[2, 3]^2 \subseteq \mathbb{R}^2$**:
for `C = [2, 3]^2 ⊆ EuclideanSpace ℝ (Fin 2)`, `Convex.IsPolytope C` and `C.Nontrivial`; on the
right facet `F_right = {x ∈ C | x 0 = 3}` exposed by `u_right = -EuclideanSpace.single 0 1`, the
unshifted minimum over `C.extremePoints ℝ \ F_right` equals `-2 < 0`; and on the left facet
`F_left = {x ∈ C | x 0 = 2}` exposed by `u_left = EuclideanSpace.single 0 1`, the unshifted
minimum equals `3 > 1 = setDist (affineSpan ℝ F_left) (vertexComp C F_left)`. -/
theorem unshiftedExposingGap_counterexample_shifted_square :
    let C : Set (EuclideanSpace ℝ (Fin 2)) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm ''
        Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (2 : ℝ) 3)
    let F_right : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ C | x 0 = 3}
    let u_right : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 0 1
    let F_left : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ C | x 0 = 2}
    let u_left : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    Convex.IsPolytope C ∧ C.Nontrivial ∧
      IsInnerFaceExposingDir C F_right u_right ∧ Convex.IsFacet C F_right ∧
      sInf ((fun v ↦ inner ℝ u_right v) '' (C.extremePoints ℝ \ F_right)) = -2 ∧
      IsInnerFaceExposingDir C F_left u_left ∧ Convex.IsFacet C F_left ∧
      sInf ((fun v ↦ inner ℝ u_left v) '' (C.extremePoints ℝ \ F_left)) = 3 ∧
      setDist (affineSpan ℝ F_left : Set (EuclideanSpace ℝ (Fin 2)))
        (vertexComp C F_left) = 1 := by
  intro C F_right u_right F_left u_left
  obtain ⟨hCpoly, hCn, hextC, hspanC⟩ := isPolytope_and_extremePoints_shiftedSquare
  let v₀₀ := mkE2 2 2; let v₀₁ := mkE2 2 3; let v₁₀ := mkE2 3 2; let v₁₁ := mkE2 3 3
  have hv₀₀C : v₀₀ ∈ C := (mem_shiftedSquare_iff v₀₀).mpr ⟨by norm_num [v₀₀], by norm_num [v₀₀]⟩
  have hv₀₁C : v₀₁ ∈ C := (mem_shiftedSquare_iff v₀₁).mpr ⟨by norm_num [v₀₁], by norm_num [v₀₁]⟩
  have hv₁₀C : v₁₀ ∈ C := (mem_shiftedSquare_iff v₁₀).mpr ⟨by norm_num [v₁₀], by norm_num [v₁₀]⟩
  have hv₁₁C : v₁₁ ∈ C := (mem_shiftedSquare_iff v₁₁).mpr ⟨by norm_num [v₁₁], by norm_num [v₁₁]⟩
  have hu_right_inner (z : EuclideanSpace ℝ (Fin 2)) : inner ℝ u_right z = -z 0 := by
    simp [u_right, inner_neg_left, EuclideanSpace.inner_single_left]
  have hu_left_inner (z : EuclideanSpace ℝ (Fin 2)) : inner ℝ u_left z = z 0 := by
    simp [u_left, EuclideanSpace.inner_single_left]
  have hdir_right : IsInnerFaceExposingDir C F_right u_right := by
    refine ⟨by simp [u_right], ?_⟩
    ext x; simp only [F_right, mem_ofPred_eq, hu_right_inner, neg_le_neg_iff]
    exact and_congr_right fun hxC ↦ ⟨fun hx0 y hyC ↦ hx0 ▸ ((mem_shiftedSquare_iff y).mp hyC).1.2,
      fun hmax ↦ le_antisymm (((mem_shiftedSquare_iff x).mp hxC).1.2)
        (by simpa [v₁₀] using hmax v₁₀ hv₁₀C)⟩
  have hdir_left : IsInnerFaceExposingDir C F_left u_left := by
    refine ⟨by simp [u_left], ?_⟩
    ext x; simp only [F_left, mem_ofPred_eq, hu_left_inner]
    exact and_congr_right fun hxC ↦ ⟨fun hx0 y hyC ↦ hx0 ▸ ((mem_shiftedSquare_iff y).mp hyC).1.1,
      fun hmin ↦ le_antisymm (by simpa [v₀₀] using hmin v₀₀ hv₀₀C)
        (((mem_shiftedSquare_iff x).mp hxC).1.1)⟩
  have hfacet_right : Convex.IsFacet C F_right :=
    isFacet_shiftedSquare_side hspanC hv₁₀C hv₁₁C (by simp [v₁₀]) (by simp [v₁₁])
      (by ext i; fin_cases i <;> norm_num [v₁₁, v₁₀]) hdir_right
  have hfacet_left : Convex.IsFacet C F_left :=
    isFacet_shiftedSquare_side hspanC hv₀₀C hv₀₁C (by simp [v₀₀]) (by simp [v₀₁])
      (by ext i; fin_cases i <;> norm_num [v₀₁, v₀₀]) hdir_left
  have hsInf_right : sInf ((fun v ↦ inner ℝ u_right v) '' (C.extremePoints ℝ \ F_right)) = -2 := by
    have himg : (fun v ↦ inner ℝ u_right v) '' (C.extremePoints ℝ \ F_right) = {-2} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨v₀₀, ⟨by rw [hextC]; simp [v₀₀],
        fun h ↦ by have := h.2; norm_num [v₀₀] at this⟩, by simp [hu_right_inner, v₀₀]⟩)
      rintro _ ⟨v, ⟨hvE, hvnotF⟩, rfl⟩
      rw [hextC] at hvE; simp only [mem_singleton_iff, hu_right_inner]
      rcases hvE with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact False.elim (hvnotF ⟨hv₁₀C, by simp⟩)
      · exact False.elim (hvnotF ⟨hv₁₁C, by simp⟩)
    rw [himg, csInf_singleton]
  have hsInf_left : sInf ((fun v ↦ inner ℝ u_left v) '' (C.extremePoints ℝ \ F_left)) = 3 := by
    have himg : (fun v ↦ inner ℝ u_left v) '' (C.extremePoints ℝ \ F_left) = {3} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨v₁₀, ⟨by rw [hextC]; simp [v₁₀],
        fun h ↦ by have := h.2; norm_num [v₁₀] at this⟩, by simp [hu_left_inner, v₁₀]⟩)
      rintro _ ⟨v, ⟨hvE, hvnotF⟩, rfl⟩
      rw [hextC] at hvE; simp only [mem_singleton_iff, hu_left_inner]
      rcases hvE with rfl | rfl | rfl | rfl
      · exact False.elim (hvnotF ⟨hv₀₀C, by simp⟩)
      · exact False.elim (hvnotF ⟨hv₀₁C, by simp⟩)
      · norm_num
      · norm_num
    rw [himg, csInf_singleton]
  have hdist_left :
      setDist (affineSpan ℝ F_left : Set (EuclideanSpace ℝ (Fin 2))) (vertexComp C F_left) = 1 := by
    have hv₀₀F : v₀₀ ∈ F_left := ⟨hv₀₀C, by simp [v₀₀]⟩
    have hv₁₀VC : v₁₀ ∈ vertexComp C F_left := subset_vertexComp ⟨by rw [hextC]; simp [v₁₀],
      fun h ↦ by have := h.2; norm_num [v₁₀] at this⟩
    have hle1 : setDist (affineSpan ℝ F_left : Set _) (vertexComp C F_left) ≤ 1 := by
      have hdiff : v₀₀ - v₁₀ = -u_left := by ext i; fin_cases i <;> norm_num [v₀₀, v₁₀, u_left]
      calc setDist (affineSpan ℝ F_left : Set _) (vertexComp C F_left)
          ≤ ‖v₀₀ - v₁₀‖ := setDist_le_norm_sub (subset_affineSpan ℝ F_left hv₀₀F) hv₁₀VC
        _ = 1 := by rw [hdiff, norm_neg, hdir_left.1]
    have hgap_left : innerExposingGap C F_left u_left = 1 := by
      have h := apply_eq_sInf_of_mem_face (isFaceExposingDir_toDual_iff.mpr hdir_left) hv₀₀F
      have hsInfC : sInf ((fun x ↦ inner ℝ u_left x) '' C) = 2 := by
        change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) u_left) v₀₀ =
          sInf ((fun x ↦ inner ℝ u_left x) '' C) at h
        rw [← h, InnerProductSpace.toDual_apply_apply, hu_left_inner]; simp [v₀₀]
      rw [innerExposingGap_def, hsInf_left, hsInfC]; norm_num
    exact le_antisymm hle1 (hgap_left ▸ innerExposingGap_le_setDist_affineSpan hCpoly
      (mem_nonemptyFaces_iff.mpr ⟨hfacet_left.isFace, hfacet_left.nonempty⟩)
      hfacet_left.ssubset hdir_left)
  exact ⟨hCpoly, hCn, hdir_right, hfacet_right, hsInf_right,
    hdir_left, hfacet_left, hsInf_left, hdist_left⟩

end ShiftedSquareCounterexample

end Papers.arxiv_2608_28971
