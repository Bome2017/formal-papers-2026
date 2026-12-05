module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Tinarrage, "Sharp approximate
   Carathéodory theorem and application to iterated Delaunay refinement", arXiv:2606.25854 (v1),
   https://arxiv.org/abs/2606.25854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Geometry.Euclidean.Circumcenter

/-!
# Definitions for Spherical Delaunay Refinements and Simplex Covering

Core geometric carriers, refinement schemes, covering constants, spherical Delaunay complexes,
cylinder sets, and asymptotic mesh-size quantities for `arXiv:2606.25854v1` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2606_25854.SpherePt`, `Papers.arxiv_2606_25854.radialProj`,
  `Papers.arxiv_2606_25854.sphericalCoveringRadius`,
  `Papers.arxiv_2606_25854.IsAdmissible`,
  `Papers.arxiv_2606_25854.InSphericalGeneralPosition`:
  unit sphere $S^d \subset \mathbb{R}^{d+1}$, radial projection, spherical covering radius,
  admissibility ($0 \in \mathrm{int}(\mathrm{conv}(X))$), and spherical general position.
- `Papers.arxiv_2606_25854.IsSphericalDelaunayFacet`,
  `Papers.arxiv_2606_25854.sphericalDelaunay`,
  `Papers.arxiv_2606_25854.sphericalCircumradius`,
  `Papers.arxiv_2606_25854.simplexSphericalCircumradius`,
  `Papers.arxiv_2606_25854.maxCircumradius`,
  `Papers.arxiv_2606_25854.maxDiameter`:
  spherical Delaunay facets and complexes, spherical circumradius, maximal circumradius, and
  maximal geodesic simplex diameter.
- `Papers.arxiv_2606_25854.RefinementScheme`,
  `Papers.arxiv_2606_25854.RefinementScheme.Valid`,
  `Papers.arxiv_2606_25854.euclideanSteinerPoints`,
  `Papers.arxiv_2606_25854.facetEuclideanSteinerSet`,
  `Papers.arxiv_2606_25854.sphericalSteinerPoints`,
  `Papers.arxiv_2606_25854.delaunayRefine`,
  `Papers.arxiv_2606_25854.iteratedDelaunayRefine`,
  `Papers.arxiv_2606_25854.coveringAlpha`,
  `Papers.arxiv_2606_25854.centroidAlpha`,
  `Papers.arxiv_2606_25854.caratheodoryBound`,
  `Papers.arxiv_2606_25854.centralBound`:
  the four Steiner refinement families (minicenter, centroid, barycentric, and $k$-edgewise) and
  their sharp Euclidean covering constants.
- `Papers.arxiv_2606_25854.cylinderRadius`,
  `Papers.arxiv_2606_25854.orthCylinder`:
  $\delta$-cylinders over convex hulls for the Bárány–Füredi cylinder covering corollary.
- `Papers.arxiv_2606_25854.SphericalTriangulation`,
  `Papers.arxiv_2606_25854.normalizedCoveringRadius`,
  `Papers.arxiv_2606_25854.normalizedMaxCircumradius`,
  `Papers.arxiv_2606_25854.normalizedMaxDiameter`,
  `Papers.arxiv_2606_25854.asymptoticCoveringRadius`,
  `Papers.arxiv_2606_25854.asymptoticMaxCircumradius`,
  `Papers.arxiv_2606_25854.asymptoticMaxDiameter`:
  embedded triangulations of $S^d$ and asymptotic normalized mesh-size constants.

## Source correspondence

- `delaunay_refinement.tex` (`arXiv:2606.25854v1`):
  - `\label{subsec:delaunay_triangulations}`: `SpherePt`, `radialProj`, `IsAdmissible`,
    `InSphericalGeneralPosition`, `IsSphericalDelaunayFacet`, `sphericalDelaunay`.
  - `\label{subsec:global_delaunay_refinements}`: `RefinementScheme`, `euclideanSteinerPoints`,
    `facetEuclideanSteinerSet`, `sphericalSteinerPoints`, `delaunayRefine`,
    `iteratedDelaunayRefine`.
  - `\label{subsec:shrinking_property}`,
    `\label{table:constant_alpha}`: `sphericalCoveringRadius`, `maxCircumradius`, `maxDiameter`,
    `coveringAlpha`, `centroidAlpha`, `contractionFactor`.
  - `\label{sec:sharp_bounds_kfold}`, `\label{eq:barany_furedi}`:
    `caratheodoryBound`, `centralBound`, `kfoldCoords`, `distinctBarycenterCoords`,
    `cylinderRadius`, `orthCylinder`.
  - `\label{subsec:normalized_mesh_size}`: `SphericalTriangulation`, `normalizedCoveringRadius`,
    `normalizedMaxCircumradius`, `normalizedMaxDiameter`, `asymptoticCoveringRadius`,
    `asymptoticMaxCircumradius`, `asymptoticMaxDiameter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25854

open Set Finset Filter Topology
open scoped RealInnerProductSpace

/-- Ambient Euclidean space $\mathbb{R}^d$ modeled as `EuclideanSpace ℝ (Fin d)`. -/
abbrev EucSpace (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The unit sphere $S^d \subset \mathbb{R}^{d+1}$. -/
abbrev SpherePt (d : ℕ) : Type := Metric.sphere (0 : EucSpace (d + 1)) 1

/-- Radial projection $x \mapsto x / \lVert x \rVert$ on $\mathbb{R}^{d+1}$. -/
noncomputable def radialProj {d : ℕ} (x : EucSpace (d + 1)) : EucSpace (d + 1) :=
  ‖x‖⁻¹ • x

theorem radialProj_def {d : ℕ} :
    (radialProj (d := d)) = fun x ↦ ‖x‖⁻¹ • x := by
  rfl

@[simp]
theorem radialProj_apply {d : ℕ} (x : EucSpace (d + 1)) :
    radialProj x = ‖x‖⁻¹ • x := by
  rfl

/-- Radial projection onto `SpherePt d` for nonzero vectors
$x \in \mathbb{R}^{d+1} \setminus \{0\}$. -/
noncomputable def radialProjSphere {d : ℕ} (x : EucSpace (d + 1)) (hx : x ≠ 0) : SpherePt d :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

@[simp]
theorem coe_radialProjSphere {d : ℕ} (x : EucSpace (d + 1)) (hx : x ≠ 0) :
    (radialProjSphere x hx : EucSpace (d + 1)) = radialProj x := by
  rfl

/-- Spherical covering radius $\mathrm{cov\,rad}(X) = \sup_{y \in S^d} \inf_{x \in X} d(x, y)$
of a finite subset $X \subset S^d$ (defaulting to $\pi$ if $X$ is empty). -/
noncomputable def sphericalCoveringRadius {d : ℕ} (X : Finset (SpherePt d)) : ℝ :=
  if X.Nonempty then
    sSup (Set.range fun y : SpherePt d ↦
      sInf ((fun x : SpherePt d ↦ TauCeti.sphereDist x y) '' (X : Set (SpherePt d))))
  else
    Real.pi

theorem sphericalCoveringRadius_def {d : ℕ} (X : Finset (SpherePt d)) :
    sphericalCoveringRadius X =
      if X.Nonempty then
        sSup (Set.range fun y : SpherePt d ↦
          sInf ((fun x : SpherePt d ↦ TauCeti.sphereDist x y) '' (X : Set (SpherePt d))))
      else
        Real.pi := by
  rfl

@[simp]
theorem sphericalCoveringRadius_of_nonempty {d : ℕ} {X : Finset (SpherePt d)} (hX : X.Nonempty) :
    sphericalCoveringRadius X =
      sSup (Set.range fun y : SpherePt d ↦
        sInf ((fun x : SpherePt d ↦ TauCeti.sphereDist x y) '' (X : Set (SpherePt d)))) := by
  rw [sphericalCoveringRadius_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hX).elim

/-- A finite subset $X \subset S^d$ is admissible if the origin lies in the interior of the
Euclidean convex hull of $X$ in $\mathbb{R}^{d+1}$. -/
def IsAdmissible {d : ℕ} (X : Finset (SpherePt d)) : Prop :=
  (0 : EucSpace (d + 1)) ∈
    interior (convexHull ℝ (Subtype.val '' (X : Set (SpherePt d))))

theorem isAdmissible_def {d : ℕ} (X : Finset (SpherePt d)) :
    IsAdmissible X =
      ((0 : EucSpace (d + 1)) ∈
        interior (convexHull ℝ (Subtype.val '' (X : Set (SpherePt d))))) := by
  rfl

@[simp]
theorem isAdmissible_iff {d : ℕ} {X : Finset (SpherePt d)} :
    IsAdmissible X ↔
      (0 : EucSpace (d + 1)) ∈
        interior (convexHull ℝ (Subtype.val '' (X : Set (SpherePt d)))) := by
  rfl

/-- A point set $X \subset S^d$ is in spherical general position if no $d + 2$ points of $X$
lie on a common geodesic sphere on $S^d$. -/
def InSphericalGeneralPosition {d : ℕ} (X : Set (SpherePt d)) : Prop :=
  ∀ (u : SpherePt d) (r : ℝ),
    0 < r → r < Real.pi →
      ∀ S : Finset (SpherePt d),
        (S : Set (SpherePt d)) ⊆ X →
        (∀ x ∈ S, TauCeti.sphereDist u x = r) → S.card ≤ d + 1

theorem inSphericalGeneralPosition_def {d : ℕ} (X : Set (SpherePt d)) :
    InSphericalGeneralPosition X =
      ∀ (u : SpherePt d) (r : ℝ),
        0 < r → r < Real.pi →
          ∀ S : Finset (SpherePt d),
            (S : Set (SpherePt d)) ⊆ X →
            (∀ x ∈ S, TauCeti.sphereDist u x = r) → S.card ≤ d + 1 := by
  rfl

@[simp]
theorem inSphericalGeneralPosition_iff {d : ℕ} {X : Set (SpherePt d)} :
    InSphericalGeneralPosition X ↔
      ∀ (u : SpherePt d) (r : ℝ),
        0 < r → r < Real.pi →
          ∀ S : Finset (SpherePt d),
            (S : Set (SpherePt d)) ⊆ X →
            (∀ x ∈ S, TauCeti.sphereDist u x = r) → S.card ≤ d + 1 := by
  rfl

/-- Intrinsic spherical circumradius of a subset $\sigma \subset S^d$, defined as the infimum of
geodesic radii $r \ge 0$ of spherical circles passing through all points of $\sigma$. -/
noncomputable def sphericalCircumradius {d : ℕ} (σ : Finset (SpherePt d)) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ u : SpherePt d, ∀ v ∈ σ, TauCeti.sphereDist u v = r}

theorem sphericalCircumradius_def {d : ℕ} (σ : Finset (SpherePt d)) :
    sphericalCircumradius σ =
      sInf {r : ℝ | 0 ≤ r ∧ ∃ u : SpherePt d, ∀ v ∈ σ, TauCeti.sphereDist u v = r} := by
  rfl

/-- Spherical circumradius of an affine simplex $s$ in $\mathbb{R}^{d+1}$ whose vertices lie on
$S^d$, given by $\arcsin(\mathrm{circumradius}(s))$. -/
noncomputable def simplexSphericalCircumradius {d m : ℕ}
    (s : Affine.Simplex ℝ (EucSpace (d + 1)) m) : ℝ :=
  Real.arcsin s.circumradius

theorem simplexSphericalCircumradius_def {d m : ℕ}
    (s : Affine.Simplex ℝ (EucSpace (d + 1)) m) :
    simplexSphericalCircumradius s = Real.arcsin s.circumradius := by
  rfl

@[simp]
theorem simplexSphericalCircumradius_apply {d m : ℕ}
    (s : Affine.Simplex ℝ (EucSpace (d + 1)) m) :
    simplexSphericalCircumradius s = Real.arcsin s.circumradius := by
  rfl

/-- A $(d+1)$-element subset $\sigma \subseteq X \subset S^d$ is a spherical Delaunay facet of $X$
if its vertices are affinely independent in $\mathbb{R}^{d+1}$ and admit a circumscribing open
geodesic ball on $S^d$ containing no points of $X$. -/
def IsSphericalDelaunayFacet {d : ℕ} (X σ : Finset (SpherePt d)) : Prop :=
  σ ⊆ X ∧ σ.card = d + 1 ∧
    AffineIndependent ℝ (fun v : σ ↦ (v.1 : EucSpace (d + 1))) ∧
    ∃ (u : SpherePt d) (r : ℝ),
      0 ≤ r ∧ (∀ v ∈ σ, TauCeti.sphereDist u v = r) ∧
      Disjoint (X : Set (SpherePt d)) (TauCeti.sphereBallVolume u r)

theorem isSphericalDelaunayFacet_def {d : ℕ} (X σ : Finset (SpherePt d)) :
    IsSphericalDelaunayFacet X σ =
      (σ ⊆ X ∧ σ.card = d + 1 ∧
        AffineIndependent ℝ (fun v : σ ↦ (v.1 : EucSpace (d + 1))) ∧
        ∃ (u : SpherePt d) (r : ℝ),
          0 ≤ r ∧ (∀ v ∈ σ, TauCeti.sphereDist u v = r) ∧
          Disjoint (X : Set (SpherePt d)) (TauCeti.sphereBallVolume u r)) := by
  rfl

@[simp]
theorem isSphericalDelaunayFacet_iff {d : ℕ} {X σ : Finset (SpherePt d)} :
    IsSphericalDelaunayFacet X σ ↔
      σ ⊆ X ∧ σ.card = d + 1 ∧
        AffineIndependent ℝ (fun v : σ ↦ (v.1 : EucSpace (d + 1))) ∧
        ∃ (u : SpherePt d) (r : ℝ),
          0 ≤ r ∧ (∀ v ∈ σ, TauCeti.sphereDist u v = r) ∧
          Disjoint (X : Set (SpherePt d)) (TauCeti.sphereBallVolume u r) := by
  rfl

/-- The spherical Delaunay complex $\mathrm{Del}(X)$ as a `PreAbstractSimplicialComplex` on
`SpherePt d`, whose faces are the nonempty subsets of spherical Delaunay facets of $X$. -/
def sphericalDelaunay {d : ℕ} (X : Finset (SpherePt d)) :
    PreAbstractSimplicialComplex (SpherePt d) where
  faces := {τ : Finset (SpherePt d) |
    τ.Nonempty ∧ ∃ σ : Finset (SpherePt d), IsSphericalDelaunayFacet X σ ∧ τ ⊆ σ}
  isRelLowerSet_faces := by
    rintro τ ⟨hne, σ, hσ, hτσ⟩
    exact ⟨hne, fun ρ hρτ hρne ↦ ⟨hρne, σ, hσ, hρτ.trans hτσ⟩⟩

theorem sphericalDelaunay_faces {d : ℕ} (X : Finset (SpherePt d)) :
    (sphericalDelaunay X).faces =
      {τ : Finset (SpherePt d) |
        τ.Nonempty ∧ ∃ σ : Finset (SpherePt d), IsSphericalDelaunayFacet X σ ∧ τ ⊆ σ} := by
  rfl

@[simp]
theorem mem_sphericalDelaunay_iff {d : ℕ} {X τ : Finset (SpherePt d)} :
    τ ∈ sphericalDelaunay X ↔
      τ.Nonempty ∧ ∃ σ : Finset (SpherePt d), IsSphericalDelaunayFacet X σ ∧ τ ⊆ σ := by
  rfl

/-- Maximal spherical circumradius $\mathrm{max\,circ}(\mathrm{Del}(X))$ over all spherical
Delaunay facets of $X$. -/
noncomputable def maxCircumradius {d : ℕ} (X : Finset (SpherePt d)) : ℝ :=
  sSup (sphericalCircumradius '' {σ : Finset (SpherePt d) | IsSphericalDelaunayFacet X σ})

theorem maxCircumradius_def {d : ℕ} (X : Finset (SpherePt d)) :
    maxCircumradius X =
      sSup (sphericalCircumradius ''
        {σ : Finset (SpherePt d) | IsSphericalDelaunayFacet X σ}) := by
  rfl

/-- Geodesic spherical diameter of a finite set of points on $S^d$. -/
noncomputable def sphericalSetDiam {d : ℕ} (τ : Finset (SpherePt d)) : ℝ :=
  if τ.Nonempty then
    sSup ((fun p : SpherePt d × SpherePt d ↦ TauCeti.sphereDist p.1 p.2) ''
      ((τ : Set (SpherePt d)) ×ˢ (τ : Set (SpherePt d))))
  else 0

theorem sphericalSetDiam_def {d : ℕ} (τ : Finset (SpherePt d)) :
    sphericalSetDiam τ =
      if τ.Nonempty then
        sSup ((fun p : SpherePt d × SpherePt d ↦ TauCeti.sphereDist p.1 p.2) ''
          ((τ : Set (SpherePt d)) ×ˢ (τ : Set (SpherePt d))))
      else 0 := by
  rfl

@[simp]
theorem sphericalSetDiam_of_nonempty {d : ℕ} {τ : Finset (SpherePt d)} (hτ : τ.Nonempty) :
    sphericalSetDiam τ =
      sSup ((fun p : SpherePt d × SpherePt d ↦ TauCeti.sphereDist p.1 p.2) ''
        ((τ : Set (SpherePt d)) ×ˢ (τ : Set (SpherePt d)))) := by
  rw [sphericalSetDiam_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hτ).elim

/-- Maximal geodesic simplex diameter $\mathrm{max\,diam}(K)$ of a `PreAbstractSimplicialComplex`
on `SpherePt d`. -/
noncomputable def maxDiameter {d : ℕ} (K : PreAbstractSimplicialComplex (SpherePt d)) : ℝ :=
  sSup (sphericalSetDiam '' K.faces)

theorem maxDiameter_def {d : ℕ} (K : PreAbstractSimplicialComplex (SpherePt d)) :
    maxDiameter K = sSup (sphericalSetDiam '' K.faces) := by
  rfl

/-- The four Steiner-point refinement families studied in the paper. -/
inductive RefinementScheme : Type
  | minicenter : RefinementScheme
  | centroid : RefinementScheme
  | barycentric : RefinementScheme
  | edgewise (k : ℕ) : RefinementScheme
  deriving DecidableEq, Repr

/-- Validity of a refinement scheme parameter ($k \ge 2$ for $k$-edgewise refinement). -/
def RefinementScheme.Valid : RefinementScheme → Prop
  | .minicenter => True
  | .centroid => True
  | .barycentric => True
  | .edgewise k => 2 ≤ k

@[simp]
theorem RefinementScheme.valid_minicenter : RefinementScheme.Valid .minicenter := by
  trivial

@[simp]
theorem RefinementScheme.valid_centroid : RefinementScheme.Valid .centroid := by
  trivial

@[simp]
theorem RefinementScheme.valid_barycentric : RefinementScheme.Valid .barycentric := by
  trivial

@[simp]
theorem RefinementScheme.valid_edgewise_iff {k : ℕ} :
    RefinementScheme.Valid (.edgewise k) ↔ 2 ≤ k := by
  rfl

/-- Minicenter (center of the minimum enclosing ball) of a nonempty vertex tuple
$v : \mathrm{Fin}(m + 1) \to E$ in a complete `CAT(0)` metric space (including every Hilbert
space). -/
noncomputable def tupleMinicenter {E : Type*} [MetricSpace E] [CompleteSpace E]
    [TauCeti.IsCATZeroSpace E] {m : ℕ} (v : Fin (m + 1) → E) : E :=
  Metric.circumcenter (Set.range_nonempty v) ((Set.finite_range v).isCompact.isBounded)

theorem tupleMinicenter_def {E : Type*} [MetricSpace E] [CompleteSpace E]
    [TauCeti.IsCATZeroSpace E] {m : ℕ} (v : Fin (m + 1) → E) :
    tupleMinicenter v =
      Metric.circumcenter (Set.range_nonempty v) ((Set.finite_range v).isCompact.isBounded) := by
  rfl

/-- Centroid $\frac{1}{m + 1}\sum_{i=0}^m v_i$ of a vertex tuple $v : \mathrm{Fin}(m + 1) \to E$. -/
noncomputable def tupleCentroid {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (v : Fin (m + 1) → E) : E :=
  ((m + 1 : ℝ))⁻¹ • ∑ i : Fin (m + 1), v i

theorem tupleCentroid_def {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (v : Fin (m + 1) → E) :
    tupleCentroid v = ((m + 1 : ℝ))⁻¹ • ∑ i : Fin (m + 1), v i := by
  rfl

@[simp]
theorem tupleCentroid_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (v : Fin (m + 1) → E) :
    tupleCentroid v = ((m + 1 : ℝ))⁻¹ • ∑ i : Fin (m + 1), v i := by
  rfl

/-- Euclidean Steiner points $Y_{\mathrm{Euc}} \subset E$ associated with a $(d+1)$-tuple of
vertices $v : \mathrm{Fin}(d + 1) \to E$ under a chosen `RefinementScheme`. -/
noncomputable def euclideanSteinerPoints {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ}
    (scheme : RefinementScheme) (v : Fin (d + 1) → E) : Set E :=
  match scheme with
  | .minicenter => {tupleMinicenter v}
  | .centroid => {tupleCentroid v}
  | .barycentric =>
      {x : E | ∃ R : Finset (Fin (d + 1)), 2 ≤ R.card ∧
        x = (R.card : ℝ)⁻¹ • ∑ i ∈ R, v i}
  | .edgewise k =>
      {x : E | ∃ u : Fin k → Fin (d + 1),
        x = (k : ℝ)⁻¹ • ∑ ℓ : Fin k, v (u ℓ)} \ Set.range v

theorem euclideanSteinerPoints_minicenter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ} (v : Fin (d + 1) → E) :
    euclideanSteinerPoints .minicenter v = {tupleMinicenter v} := by
  rfl

theorem euclideanSteinerPoints_centroid {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ} (v : Fin (d + 1) → E) :
    euclideanSteinerPoints .centroid v = {tupleCentroid v} := by
  rfl

theorem euclideanSteinerPoints_barycentric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ} (v : Fin (d + 1) → E) :
    euclideanSteinerPoints .barycentric v =
      {x : E | ∃ R : Finset (Fin (d + 1)), 2 ≤ R.card ∧
        x = (R.card : ℝ)⁻¹ • ∑ i ∈ R, v i} := by
  rfl

theorem euclideanSteinerPoints_edgewise {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ} (k : ℕ) (v : Fin (d + 1) → E) :
    euclideanSteinerPoints (.edgewise k) v =
      {x : E | ∃ u : Fin k → Fin (d + 1),
        x = (k : ℝ)⁻¹ • ∑ ℓ : Fin k, v (u ℓ)} \ Set.range v := by
  rfl

/-- Euclidean Steiner points associated with a finite subset $\sigma \subset S^d$ in
$\mathbb{R}^{d+1}$ (prior to radial projection). -/
noncomputable def facetEuclideanSteinerSet {d : ℕ} (scheme : RefinementScheme)
    (σ : Finset (SpherePt d)) : Set (EucSpace (d + 1)) :=
  match scheme with
  | .minicenter =>
      if hne : σ.Nonempty then
        {Metric.circumcenter (hne.to_set.image Subtype.val)
          ((σ.finite_toSet.image Subtype.val).isCompact.isBounded)}
      else ∅
  | .centroid =>
      if σ.Nonempty then
        {(σ.card : ℝ)⁻¹ • ∑ v ∈ σ, (v : EucSpace (d + 1))}
      else ∅
  | .barycentric =>
      {x : EucSpace (d + 1) | ∃ τ : Finset (SpherePt d), τ ⊆ σ ∧ 2 ≤ τ.card ∧
        x = (τ.card : ℝ)⁻¹ • ∑ v ∈ τ, (v : EucSpace (d + 1))}
  | .edgewise k =>
      {x : EucSpace (d + 1) | ∃ u : Fin k → SpherePt d, (∀ ℓ, u ℓ ∈ σ) ∧
        x = (k : ℝ)⁻¹ • ∑ ℓ : Fin k, (u ℓ : EucSpace (d + 1))} \
        (Subtype.val '' (σ : Set (SpherePt d)))

theorem facetEuclideanSteinerSet_def {d : ℕ} (scheme : RefinementScheme)
    (σ : Finset (SpherePt d)) :
    facetEuclideanSteinerSet scheme σ =
      match scheme with
      | .minicenter =>
          if hne : σ.Nonempty then
            {Metric.circumcenter (hne.to_set.image Subtype.val)
              ((σ.finite_toSet.image Subtype.val).isCompact.isBounded)}
          else ∅
      | .centroid =>
          if σ.Nonempty then
            {(σ.card : ℝ)⁻¹ • ∑ v ∈ σ, (v : EucSpace (d + 1))}
          else ∅
      | .barycentric =>
          {x : EucSpace (d + 1) | ∃ τ : Finset (SpherePt d), τ ⊆ σ ∧ 2 ≤ τ.card ∧
            x = (τ.card : ℝ)⁻¹ • ∑ v ∈ τ, (v : EucSpace (d + 1))}
      | .edgewise k =>
          {x : EucSpace (d + 1) | ∃ u : Fin k → SpherePt d, (∀ ℓ, u ℓ ∈ σ) ∧
            x = (k : ℝ)⁻¹ • ∑ ℓ : Fin k, (u ℓ : EucSpace (d + 1))} \
            (Subtype.val '' (σ : Set (SpherePt d))) := by
  rfl

private theorem finite_facetEuclideanSteinerSet {d : ℕ} (scheme : RefinementScheme)
    (σ : Finset (SpherePt d)) :
    (facetEuclideanSteinerSet scheme σ).Finite := by
  cases scheme with
  | minicenter =>
    simp only [facetEuclideanSteinerSet]
    split_ifs
    · exact Set.finite_singleton _
    · exact Set.finite_empty
  | centroid =>
    simp only [facetEuclideanSteinerSet]
    split_ifs
    · exact Set.finite_singleton _
    · exact Set.finite_empty
  | barycentric =>
    let f : Finset (SpherePt d) → EucSpace (d + 1) :=
      fun τ ↦ (τ.card : ℝ)⁻¹ • ∑ v ∈ τ, (v : EucSpace (d + 1))
    refine ((σ.powerset.finite_toSet).image f).subset ?_
    rintro x ⟨τ, hτσ, _, rfl⟩
    exact ⟨τ, Finset.mem_powerset.mpr hτσ, rfl⟩
  | edgewise k =>
    let g : (Fin k → σ) → EucSpace (d + 1) :=
      fun u ↦ (k : ℝ)⁻¹ • ∑ ℓ : Fin k, ((u ℓ).1 : EucSpace (d + 1))
    refine (Set.finite_univ.image g).subset ?_
    rintro x ⟨⟨u, huσ, rfl⟩, _⟩
    exact ⟨fun ℓ ↦ ⟨u ℓ, huσ ℓ⟩, Set.mem_univ _, rfl⟩

private def rawSphericalSteinerSet {d : ℕ} (scheme : RefinementScheme)
    (X : Finset (SpherePt d)) : Set (SpherePt d) :=
  {p : SpherePt d | ∃ σ : Finset (SpherePt d), IsSphericalDelaunayFacet X σ ∧
    ∃ x ∈ facetEuclideanSteinerSet scheme σ, ∃ hx : x ≠ 0, p = radialProjSphere x hx}

private theorem finite_rawSphericalSteinerSet {d : ℕ} (scheme : RefinementScheme)
    (X : Finset (SpherePt d)) :
    (rawSphericalSteinerSet scheme X).Finite := by
  have hfacets : {σ : Finset (SpherePt d) | IsSphericalDelaunayFacet X σ}.Finite :=
    (X.powerset.finite_toSet).subset fun σ hσ ↦ Finset.mem_powerset.mpr hσ.1
  let projPt : EucSpace (d + 1) → Set (SpherePt d) :=
    fun x ↦ if hx : x ≠ 0 then {radialProjSphere x hx} else ∅
  have hprojFin : ∀ x : EucSpace (d + 1), (projPt x).Finite := by
    intro x
    by_cases hx : x = 0 <;> simp [projPt, hx]
  let facetPts : Finset (SpherePt d) → Set (SpherePt d) :=
    fun σ ↦ ⋃ x ∈ facetEuclideanSteinerSet scheme σ, projPt x
  refine (hfacets.biUnion fun σ _ ↦
    (finite_facetEuclideanSteinerSet scheme σ).biUnion fun x _ ↦ hprojFin x).subset ?_
  rintro p ⟨σ, hσ, x, hxmem, hx0, rfl⟩
  exact Set.mem_biUnion hσ (Set.mem_biUnion hxmem (by simp [projPt, hx0]))

/-- Spherical Steiner points $Y \subset S^d$ associated with $\mathrm{Del}(X)$, obtained by
radially projecting all nonzero Euclidean Steiner points of all spherical Delaunay facets of $X$
(and excluding $X$ in the $k$-edgewise case, matching Section 2.2). -/
noncomputable def sphericalSteinerPoints {d : ℕ} (scheme : RefinementScheme)
    (X : Finset (SpherePt d)) : Finset (SpherePt d) := by
  classical
  exact match scheme with
  | .edgewise _ => (finite_rawSphericalSteinerSet scheme X).toFinset \ X
  | _ => (finite_rawSphericalSteinerSet scheme X).toFinset

theorem mem_sphericalSteinerPoints_iff {d : ℕ} {scheme : RefinementScheme}
    {X : Finset (SpherePt d)} {p : SpherePt d} :
    p ∈ sphericalSteinerPoints scheme X ↔
      (∃ σ : Finset (SpherePt d), IsSphericalDelaunayFacet X σ ∧
        ∃ x ∈ facetEuclideanSteinerSet scheme σ, ∃ hx : x ≠ 0, p = radialProjSphere x hx) ∧
      (∀ k, scheme = .edgewise k → p ∉ X) := by
  classical
  cases scheme with
  | edgewise k =>
    change p ∈ (finite_rawSphericalSteinerSet (.edgewise k) X).toFinset \ X ↔ _
    rw [Finset.mem_sdiff, Set.Finite.mem_toFinset]
    simp only [rawSphericalSteinerSet, Set.mem_ofPred_eq, RefinementScheme.edgewise.injEq]
    exact ⟨fun ⟨h, hpX⟩ ↦ ⟨h, fun _ _ ↦ hpX⟩, fun ⟨h, hpX⟩ ↦ ⟨h, hpX k rfl⟩⟩
  | minicenter =>
    change p ∈ (finite_rawSphericalSteinerSet .minicenter X).toFinset ↔ _
    rw [Set.Finite.mem_toFinset]
    simp [rawSphericalSteinerSet]
  | centroid =>
    change p ∈ (finite_rawSphericalSteinerSet .centroid X).toFinset ↔ _
    rw [Set.Finite.mem_toFinset]
    simp [rawSphericalSteinerSet]
  | barycentric =>
    change p ∈ (finite_rawSphericalSteinerSet .barycentric X).toFinset ↔ _
    rw [Set.Finite.mem_toFinset]
    simp [rawSphericalSteinerSet]

/-- One step of global spherical Delaunay refinement $X \mapsto X \cup Y$. -/
noncomputable def delaunayRefine {d : ℕ} (scheme : RefinementScheme)
    (X : Finset (SpherePt d)) : Finset (SpherePt d) :=
  X ∪ sphericalSteinerPoints scheme X

theorem delaunayRefine_def {d : ℕ} (scheme : RefinementScheme) (X : Finset (SpherePt d)) :
    delaunayRefine scheme X = X ∪ sphericalSteinerPoints scheme X := by
  rfl

@[simp]
theorem subset_delaunayRefine {d : ℕ} (scheme : RefinementScheme) (X : Finset (SpherePt d)) :
    X ⊆ delaunayRefine scheme X := by
  exact Finset.subset_union_left

/-- The $n$-th iterate $X_n$ of global spherical Delaunay refinement starting from $X_0$. -/
noncomputable def iteratedDelaunayRefine {d : ℕ} (scheme : RefinementScheme)
    (X₀ : Finset (SpherePt d)) : ℕ → Finset (SpherePt d)
  | 0 => X₀
  | n + 1 => delaunayRefine scheme (iteratedDelaunayRefine scheme X₀ n)

@[simp]
theorem iteratedDelaunayRefine_zero {d : ℕ} (scheme : RefinementScheme)
    (X₀ : Finset (SpherePt d)) :
    iteratedDelaunayRefine scheme X₀ 0 = X₀ := by
  rfl

@[simp]
theorem iteratedDelaunayRefine_succ {d : ℕ} (scheme : RefinementScheme)
    (X₀ : Finset (SpherePt d)) (n : ℕ) :
    iteratedDelaunayRefine scheme X₀ (n + 1) =
      delaunayRefine scheme (iteratedDelaunayRefine scheme X₀ n) := by
  rfl

/-- Optimal covering constant $\alpha_d$ for centroid refinement:
$2/3$ if $d = 2$, and $(d^2 - 1)/(d^2 + 1)$ if $d \ge 3$. -/
noncomputable def centroidAlpha (d : ℕ) : ℝ :=
  if d = 2 then (2 : ℝ) / 3 else ((d : ℝ) ^ 2 - 1) / ((d : ℝ) ^ 2 + 1)

theorem centroidAlpha_def (d : ℕ) :
    centroidAlpha d =
      if d = 2 then (2 : ℝ) / 3 else ((d : ℝ) ^ 2 - 1) / ((d : ℝ) ^ 2 + 1) := by
  rfl

@[simp]
theorem centroidAlpha_two : centroidAlpha 2 = 2 / 3 := by
  rfl

theorem centroidAlpha_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    centroidAlpha d = ((d : ℝ) ^ 2 - 1) / ((d : ℝ) ^ 2 + 1) := by
  rw [centroidAlpha_def]
  exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- Sharp dimension-dependent approximate Carathéodory constant
$R_{d,k} = \sqrt{\frac{s(d + 1 - s)}{d k^2}}$ where $s = \min\{k, \lfloor(d + 1)/2\rfloor\}$. -/
noncomputable def caratheodoryBound (d k : ℕ) : ℝ :=
  let s : ℕ := min k ((d + 1) / 2)
  Real.sqrt (((s : ℝ) * ((d + 1 - s : ℕ) : ℝ)) / ((d : ℝ) * ((k : ℝ) ^ 2)))

theorem caratheodoryBound_def (d k : ℕ) :
    caratheodoryBound d k =
      let s : ℕ := min k ((d + 1) / 2)
      Real.sqrt (((s : ℝ) * ((d + 1 - s : ℕ) : ℝ)) / ((d : ℝ) * ((k : ℝ) ^ 2))) := by
  rfl

/-- Sharp central-point without-replacement approximation constant
$S_{d,r} = \sqrt{\frac{d + 1 - r}{r d}}$. -/
noncomputable def centralBound (d r : ℕ) : ℝ :=
  Real.sqrt (((d + 1 - r : ℕ) : ℝ) / ((r : ℝ) * (d : ℝ)))

theorem centralBound_def (d r : ℕ) :
    centralBound d r = Real.sqrt (((d + 1 - r : ℕ) : ℝ) / ((r : ℝ) * (d : ℝ))) := by
  rfl

/-- Optimal Euclidean simplex covering constant $\alpha$ from Table 1 (`table:constant_alpha`)
for each refinement scheme in dimension $d$. -/
noncomputable def coveringAlpha (scheme : RefinementScheme) (d : ℕ) : ℝ :=
  match scheme with
  | .minicenter => 1 / Real.sqrt 2
  | .centroid => centroidAlpha d
  | .barycentric => 1 / 2
  | .edgewise k => caratheodoryBound d k

@[simp]
theorem coveringAlpha_minicenter (d : ℕ) :
    coveringAlpha .minicenter d = 1 / Real.sqrt 2 := by
  rfl

@[simp]
theorem coveringAlpha_centroid (d : ℕ) :
    coveringAlpha .centroid d = centroidAlpha d := by
  rfl

@[simp]
theorem coveringAlpha_barycentric (d : ℕ) :
    coveringAlpha .barycentric d = 1 / 2 := by
  rfl

@[simp]
theorem coveringAlpha_edgewise (k d : ℕ) :
    coveringAlpha (.edgewise k) d = caratheodoryBound d k := by
  rfl

/-- Spherical contraction factor $\tilde{\alpha} = \alpha / \cos(\mathrm{cov\,rad}(X))$. -/
noncomputable def contractionFactor {d : ℕ} (scheme : RefinementScheme)
    (X : Finset (SpherePt d)) : ℝ :=
  coveringAlpha scheme d / Real.cos (sphericalCoveringRadius X)

theorem contractionFactor_def {d : ℕ} (scheme : RefinementScheme) (X : Finset (SpherePt d)) :
    contractionFactor scheme X =
      coveringAlpha scheme d / Real.cos (sphericalCoveringRadius X) := by
  rfl

/-- Barycentric coordinates of $k$-fold barycenters with repetitions allowed (`eq:lambda_d_k`):
$A_{d,k} = \{\alpha \in \mathbb{R}^{d+1} \mid \exists n_i \in \mathbb{N},\; \sum n_i = k,\;
\alpha_i = n_i / k\}$. -/
def kfoldCoords (d k : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {α | ∃ n : Fin (d + 1) → ℕ, (∑ i, n i = k) ∧ ∀ i, α i = (n i : ℝ) / (k : ℝ)}

theorem kfoldCoords_def (d k : ℕ) :
    kfoldCoords d k =
      {α | ∃ n : Fin (d + 1) → ℕ, (∑ i, n i = k) ∧ ∀ i, α i = (n i : ℝ) / (k : ℝ)} := by
  rfl

@[simp]
theorem mem_kfoldCoords_iff {d k : ℕ} {α : Fin (d + 1) → ℝ} :
    α ∈ kfoldCoords d k ↔
      ∃ n : Fin (d + 1) → ℕ, (∑ i, n i = k) ∧ ∀ i, α i = (n i : ℝ) / (k : ℝ) := by
  rfl

/-- Barycentric coordinates of $r$-fold barycenters without repetitions:
$A^*_{d,r} = \{\alpha \in \mathbb{R}^{d+1} \mid \exists R \subseteq \{0,\dots,d\},\; |R| = r,\;
\alpha_i = \mathbf{1}_{i \in R} / r\}$. -/
noncomputable def distinctBarycenterCoords (d r : ℕ) : Finset (Fin (d + 1) → ℝ) := by
  classical
  exact ((Finset.univ : Finset (Fin (d + 1))).powersetCard r).image
    (fun R i ↦ if i ∈ R then (1 : ℝ) / (r : ℝ) else 0)

theorem mem_distinctBarycenterCoords_iff {d r : ℕ} {α : Fin (d + 1) → ℝ} :
    α ∈ distinctBarycenterCoords d r ↔
      ∃ R : Finset (Fin (d + 1)), R.card = r ∧
        α = fun i ↦ if i ∈ R then (1 : ℝ) / (r : ℝ) else 0 := by
  classical
  change α ∈ ((Finset.univ : Finset (Fin (d + 1))).powersetCard r).image
    (fun R i ↦ if i ∈ R then (1 : ℝ) / (r : ℝ) else 0) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨R, hR, rfl⟩
    exact ⟨R, (Finset.mem_powersetCard.mp hR).2, rfl⟩
  · rintro ⟨R, hR, rfl⟩
    exact ⟨R, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R, hR⟩, rfl⟩

/-- Bárány–Füredi cylinder radius $\zeta_{d,k} = \sqrt{\frac{d - k + 1}{d k}}$. -/
noncomputable def cylinderRadius (d k : ℕ) : ℝ :=
  Real.sqrt (((d + 1 - k : ℕ) : ℝ) / ((d : ℝ) * (k : ℝ)))

theorem cylinderRadius_def (d k : ℕ) :
    cylinderRadius d k = Real.sqrt (((d + 1 - k : ℕ) : ℝ) / ((d : ℝ) * (k : ℝ))) := by
  rfl

/-- The $\delta$-cylinder $\mathrm{conv}(\tau)^\delta$ over the convex hull of a set
$T \subset E$: points $y \in E$ admitting an orthogonal projection $q \in \mathrm{aff}(T)$
($y - q \perp \mathrm{dir}(\mathrm{aff}(T))$) such that $q \in \mathrm{conv}(T)$ and
$\lVert y - q \rVert \le \delta$. -/
def orthCylinder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Set E) (δ : ℝ) : Set E :=
  {y : E | ∃ q ∈ convexHull ℝ T,
    (∀ u ∈ T, ∀ w ∈ T, ⟪y - q, u - w⟫ = 0) ∧ ‖y - q‖ ≤ δ}

theorem orthCylinder_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Set E) (δ : ℝ) :
    orthCylinder T δ =
      {y : E | ∃ q ∈ convexHull ℝ T,
        (∀ u ∈ T, ∀ w ∈ T, ⟪y - q, u - w⟫ = 0) ∧ ‖y - q‖ ≤ δ} := by
  rfl

@[simp]
theorem mem_orthCylinder_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Set E} {δ : ℝ} {y : E} :
    y ∈ orthCylinder T δ ↔
      ∃ q ∈ convexHull ℝ T,
        (∀ u ∈ T, ∀ w ∈ T, ⟪y - q, u - w⟫ = 0) ∧ ‖y - q‖ ≤ δ := by
  rfl

/-- An embedded geometric triangulation $K$ of the unit sphere $S^d \subset \mathbb{R}^{d+1}$:
a finite `Geometry.SimplicialComplex` in $\mathbb{R}^{d+1}$ whose vertices lie on $S^d$, whose
maximal faces all have cardinality $d + 1$, whose underlying space avoids the origin, and for
which radial projection $x \mapsto x / \lVert x \rVert$ restricts to a bijection onto $S^d$. -/
structure SphericalTriangulation (d : ℕ) where
  /-- Underlying embedded Euclidean geometric simplicial complex in $\mathbb{R}^{d+1}$. -/
  complex : Geometry.SimplicialComplex ℝ (EucSpace (d + 1))
  /-- Finiteness of the set of faces. -/
  finite_faces : complex.faces.Finite
  /-- Every vertex lies on the unit sphere $S^d$. -/
  vertices_subset_sphere : complex.vertices ⊆ (Metric.sphere 0 1 : Set (EucSpace (d + 1)))
  /-- Every face is contained in a facet of cardinality $d + 1$. -/
  pure_facets : ∀ τ ∈ complex.faces, ∃ σ ∈ complex.facets, τ ⊆ σ ∧ σ.card = d + 1
  /-- The geometric realization avoids the origin so radial projection is everywhere defined. -/
  zero_notMem_space : (0 : EucSpace (d + 1)) ∉ complex.space
  /-- Radial projection restricts to a bijection (hence homeomorphism, by compactness) from
  `complex.space` onto $S^d$. -/
  bijOn_radialProj : Set.BijOn radialProj complex.space (Metric.sphere 0 1)

/-- Finite vertex set $V(K) \subset S^d$ of an embedded spherical triangulation $K$. -/
noncomputable def SphericalTriangulation.vertexFinset {d : ℕ}
    (T : SphericalTriangulation d) : Finset (SpherePt d) := by
  classical
  have hfin : {p : SpherePt d | (p : EucSpace (d + 1)) ∈ T.complex.vertices}.Finite := by
    have hv : T.complex.vertices.Finite := by
      rw [Geometry.SimplicialComplex.vertices_eq]
      exact T.finite_faces.biUnion fun s _ ↦ s.finite_toSet
    exact hv.preimage Subtype.val_injective.injOn
  exact hfin.toFinset

@[simp]
theorem SphericalTriangulation.mem_vertexFinset_iff {d : ℕ} (T : SphericalTriangulation d)
    (p : SpherePt d) :
    p ∈ T.vertexFinset ↔ (p : EucSpace (d + 1)) ∈ T.complex.vertices := by
  classical
  simp [SphericalTriangulation.vertexFinset]

/-- Maximal spherical circumradius $\mathrm{max\,circ}(K)$ of the facets of an embedded
triangulation $K$ of $S^d$. -/
noncomputable def triangulationMaxCircumradius {d : ℕ} (T : SphericalTriangulation d) : ℝ :=
  sSup {r : ℝ | ∃ σ ∈ T.complex.facets,
    r = sInf {θ : ℝ | 0 ≤ θ ∧ ∃ u : SpherePt d,
      ∀ v ∈ σ, Real.arccos ⟪(u : EucSpace (d + 1)), v⟫ = θ}}

theorem triangulationMaxCircumradius_def {d : ℕ} (T : SphericalTriangulation d) :
    triangulationMaxCircumradius T =
      sSup {r : ℝ | ∃ σ ∈ T.complex.facets,
        r = sInf {θ : ℝ | 0 ≤ θ ∧ ∃ u : SpherePt d,
          ∀ v ∈ σ, Real.arccos ⟪(u : EucSpace (d + 1)), v⟫ = θ}} := by
  rfl

/-- Maximal spherical geodesic diameter $\mathrm{max\,diam}(K)$ of the simplices of an embedded
triangulation $K$ of $S^d$. -/
noncomputable def triangulationMaxDiameter {d : ℕ} (T : SphericalTriangulation d) : ℝ :=
  sSup {r : ℝ | ∃ τ ∈ T.complex.faces,
    r = sSup ((fun p : EucSpace (d + 1) × EucSpace (d + 1) ↦ Real.arccos ⟪p.1, p.2⟫) ''
      ((τ : Set (EucSpace (d + 1))) ×ˢ (τ : Set (EucSpace (d + 1)))))}

theorem triangulationMaxDiameter_def {d : ℕ} (T : SphericalTriangulation d) :
    triangulationMaxDiameter T =
      sSup {r : ℝ | ∃ τ ∈ T.complex.faces,
        r = sSup ((fun p : EucSpace (d + 1) × EucSpace (d + 1) ↦ Real.arccos ⟪p.1, p.2⟫) ''
          ((τ : Set (EucSpace (d + 1))) ×ˢ (τ : Set (EucSpace (d + 1)))))} := by
  rfl

/-- Normalized covering radius
$\overline{\mathrm{cov\,rad}}(X) = |X|^{1/d}\,\mathrm{cov\,rad}(X)$. -/
noncomputable def normalizedCoveringRadius {d : ℕ} (X : Finset (SpherePt d)) : ℝ :=
  (X.card : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * sphericalCoveringRadius X

theorem normalizedCoveringRadius_def {d : ℕ} (X : Finset (SpherePt d)) :
    normalizedCoveringRadius X =
      (X.card : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * sphericalCoveringRadius X := by
  rfl

/-- Normalized maximal circumradius $\overline{\mathrm{max\,circ}}(K) =
|V(K)|^{1/d}\,\mathrm{max\,circ}(K)$. -/
noncomputable def normalizedMaxCircumradius {d : ℕ} (T : SphericalTriangulation d) : ℝ :=
  (T.vertexFinset.card : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * triangulationMaxCircumradius T

theorem normalizedMaxCircumradius_def {d : ℕ} (T : SphericalTriangulation d) :
    normalizedMaxCircumradius T =
      (T.vertexFinset.card : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * triangulationMaxCircumradius T := by
  rfl

/-- Normalized maximal diameter $\overline{\mathrm{max\,diam}}(K) =
|V(K)|^{1/d}\,\mathrm{max\,diam}(K)$. -/
noncomputable def normalizedMaxDiameter {d : ℕ} (T : SphericalTriangulation d) : ℝ :=
  (T.vertexFinset.card : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * triangulationMaxDiameter T

theorem normalizedMaxDiameter_def {d : ℕ} (T : SphericalTriangulation d) :
    normalizedMaxDiameter T =
      (T.vertexFinset.card : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * triangulationMaxDiameter T := by
  rfl

/-- Asymptotic optimal normalized covering radius
$\overline{R}_d = \liminf_{n \to \infty} \inf_{X \subset S^d,\; |X| = n}
\overline{\mathrm{cov\,rad}}(X)$. -/
noncomputable def asymptoticCoveringRadius (d : ℕ) : ℝ :=
  Filter.liminf (fun n : ℕ ↦
    sInf (normalizedCoveringRadius '' {X : Finset (SpherePt d) | X.card = n})) atTop

theorem asymptoticCoveringRadius_def (d : ℕ) :
    asymptoticCoveringRadius d =
      Filter.liminf (fun n : ℕ ↦
        sInf (normalizedCoveringRadius '' {X : Finset (SpherePt d) | X.card = n})) atTop := by
  rfl

/-- Asymptotic optimal normalized maximal circumradius
$\overline{C}_d = \liminf_{n \to \infty} \inf_{K,\; |V(K)| = n}
\overline{\mathrm{max\,circ}}(K)$. -/
noncomputable def asymptoticMaxCircumradius (d : ℕ) : ℝ :=
  Filter.liminf (fun n : ℕ ↦
    sInf (normalizedMaxCircumradius ''
      {T : SphericalTriangulation d | T.vertexFinset.card = n})) atTop

theorem asymptoticMaxCircumradius_def (d : ℕ) :
    asymptoticMaxCircumradius d =
      Filter.liminf (fun n : ℕ ↦
        sInf (normalizedMaxCircumradius ''
          {T : SphericalTriangulation d | T.vertexFinset.card = n})) atTop := by
  rfl

/-- Asymptotic optimal normalized maximal diameter
$\overline{D}_d = \liminf_{n \to \infty} \inf_{K,\; |V(K)| = n}
\overline{\mathrm{max\,diam}}(K)$. -/
noncomputable def asymptoticMaxDiameter (d : ℕ) : ℝ :=
  Filter.liminf (fun n : ℕ ↦
    sInf (normalizedMaxDiameter ''
      {T : SphericalTriangulation d | T.vertexFinset.card = n})) atTop

theorem asymptoticMaxDiameter_def (d : ℕ) :
    asymptoticMaxDiameter d =
      Filter.liminf (fun n : ℕ ↦
        sInf (normalizedMaxDiameter ''
          {T : SphericalTriangulation d | T.vertexFinset.card = n})) atTop := by
  rfl

end Papers.arxiv_2606_25854
