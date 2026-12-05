module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam N. Elmachtoub, Tianyi Lin, Wenxuan
   Liu, "Preventing Model Extraction in Contextual Linear Optimization", arXiv:2610.29918 (v1),
   https://arxiv.org/abs/2610.29918. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Contextual Linear Optimization Model and Polytope Primitives

Core mathematical objects for contextual linear optimization and model extraction: half-space
polytope presentations `LinearPolytope`, irredundant compact full-dimensional polytope predicates
`IsIrredundantCompactPolytope`, optimal solution sets `optSet` ($W^\star(c)$) and values `optVal`
($z^\star(c)$), tie-broken optimal vertex selectors `IsOptimalVertexSelector`, inward facet normals
`inwardNormal`, vertex normal cones `normalConeVertex` ($\mathrm{cone}(w)$), active facet and
incident vertex index sets, neighboring vertices $N_V(w)$, angular distance to cones, extended
angular prediction loss `predLoss` ($L_{\mathrm{pred}}$), and equivalence with $n$-class
classification over the probability simplex.

## Main declarations

- `LinearPolytope`, `LinearPolytope.rowVec`, `LinearPolytope.carrier`, `LinearPolytope.facet`,
  `LinearPolytope.inwardNormal`
- `IsIrredundantCompactPolytope`, `IsIrredundantCompactPolytope.isCompactPolyhedron`,
  `IsIrredundantCompactPolytope.isPolytope`, `IsIrredundantCompactPolytope.vertices`
- `optSet`, `optVal`, `IsOptimalVertexSelector`, `normalConeVertex`, `activeFacets`,
  `facetVertices`, `maxActiveCount`, `neighborVertices`, `angularDistToCone`
- `extAngle`, `predLoss`, `empPredLoss`, `simplexSet`,
  `isOptimalVertexSelector_simplexSet_iff_labelSel`,
  `exists_labelSel_of_isOptimalVertexSelector_simplexSet`, `prop_generalize_classification`

## Source correspondence

- `sec/model.tex` (`\label{eq:contextOpt}`, `\label{def:prediction}`,
  `\label{prop:generalize-classification}`): `arXiv:2610.29918v1`.
- `sec/intro.tex` (Notation paragraph).

## Formalization notes

None.
-/

public section

open Set Filter Topology
open scoped InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2610_29918

/-! ### Half-space polytope representation -/

/-- A linear half-space presentation $\{w \in \mathbb{R}^n : A w \le b\}$ with `m` constraints
represented by matrix `A : Matrix (Fin m) (Fin n) ℝ` and right-hand side `b : Fin m → ℝ`. -/
@[ext]
structure LinearPolytope (n m : ℕ) where
  /-- Constraint matrix whose rows are outward constraint normals $a_i^\top$. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Upper-bound right-hand side vector $b$. -/
  b : Fin m → ℝ

namespace LinearPolytope

section Basic

variable {n m : ℕ} (P : LinearPolytope n m)

/-- The `i`-th row of `P.A` viewed as a vector in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def rowVec (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (P.A i)

theorem rowVec_def (i : Fin m) : P.rowVec i = WithLp.toLp 2 (P.A i) := (rfl)

@[simp, grind =]
theorem rowVec_apply (i : Fin m) (j : Fin n) : P.rowVec i j = P.A i j := (rfl)

/-- The feasible polytope $S = \{w \in \mathbb{R}^n : A w \le b\}$. -/
noncomputable def carrier : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∀ i : Fin m, ⟪P.rowVec i, w⟫_ℝ ≤ P.b i}

theorem carrier_def : P.carrier = {w | ∀ i : Fin m, ⟪P.rowVec i, w⟫_ℝ ≤ P.b i} := (rfl)

@[simp, grind =]
theorem mem_carrier_iff {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ P.carrier ↔ ∀ i : Fin m, ⟪P.rowVec i, w⟫_ℝ ≤ P.b i := by
  rw [carrier_def]; rfl

theorem mem_carrier_iff_mulVec {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ P.carrier ↔ ∀ i : Fin m, (P.A *ᵥ w.ofLp) i ≤ P.b i := by
  rw [mem_carrier_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [rowVec_def, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Matrix.mulVec, dotProduct, mul_comm]

/-- The `i`-th facet slice $\{w \in S : a_i^\top w = b_i\}$. -/
noncomputable def facet (i : Fin m) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w ∈ P.carrier | ⟪P.rowVec i, w⟫_ℝ = P.b i}

theorem facet_def (i : Fin m) :
    P.facet i = {w ∈ P.carrier | ⟪P.rowVec i, w⟫_ℝ = P.b i} := (rfl)

@[simp, grind =]
theorem mem_facet_iff {i : Fin m} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ P.facet i ↔ w ∈ P.carrier ∧ ⟪P.rowVec i, w⟫_ℝ = P.b i := by
  rw [facet_def]; rfl

theorem facet_subset_carrier (i : Fin m) : P.facet i ⊆ P.carrier := by
  intro _ hw
  rw [mem_facet_iff] at hw
  exact hw.1

/-- The inward unit normal $r_i = -a_i / \|a_i\|$ associated with facet `i`. -/
noncomputable def inwardNormal (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  -(‖P.rowVec i‖)⁻¹ • P.rowVec i

theorem inwardNormal_def (i : Fin m) :
    P.inwardNormal i = -(‖P.rowVec i‖)⁻¹ • P.rowVec i := (rfl)

@[simp]
theorem norm_inwardNormal {i : Fin m} (hi : P.rowVec i ≠ 0) : ‖P.inwardNormal i‖ = 1 := by
  rw [inwardNormal_def, neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]

theorem inwardNormal_ne_zero {i : Fin m} (hi : P.rowVec i ≠ 0) : P.inwardNormal i ≠ 0 := by
  intro h0
  have hn := norm_inwardNormal P hi
  simp [h0] at hn

theorem inner_inwardNormal_eq {i : Fin m} (w : EuclideanSpace ℝ (Fin n)) :
    ⟪P.inwardNormal i, w⟫_ℝ = -(‖P.rowVec i‖)⁻¹ * ⟪P.rowVec i, w⟫_ℝ := by
  rw [inwardNormal_def, inner_smul_left, starRingEnd_apply, star_trivial]

/-- The carrier of `LinearPolytope` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_carrier : TauCeti.IsConvexPolyhedron P.carrier := by
  let g : Fin m → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := fun i ↦
    (innerSL ℝ (P.rowVec i)).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ (P.b i)
  have hcar : P.carrier = {w | ∀ i, g i w ≤ 0} := by
    ext w
    rw [mem_carrier_iff]
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun i ↦ ?_
    change ⟪P.rowVec i, w⟫_ℝ ≤ P.b i ↔ ⟪P.rowVec i, w⟫_ℝ - P.b i ≤ 0
    exact sub_nonpos.symm
  rw [hcar, TauCeti.isConvexPolyhedron_iff]
  exact ⟨m, g, rfl⟩

theorem isClosed_carrier : IsClosed P.carrier := P.isConvexPolyhedron_carrier.isClosed

theorem convex_carrier : Convex ℝ P.carrier := P.isConvexPolyhedron_carrier.convex

theorem carrier_eq_iInter_supportingHalfspace :
    P.carrier = ⋂ i : Fin m, (innerSL ℝ (P.rowVec i)).supportingHalfspace (P.b i) := by
  ext w
  rw [mem_carrier_iff]
  simp only [Set.mem_iInter, ContinuousLinearMap.mem_supportingHalfspace_iff, innerSL_apply_apply]

end Basic

end LinearPolytope

/-! ### Compact full-dimensional irredundant H-polytopes -/

/-- Standing polytope hypothesis matching `sec/model.tex`: the half-space presentation defines a
compact, full-dimensional polytope whose inequalities are nonzero and define distinct facets. -/
structure IsIrredundantCompactPolytope {n m : ℕ} (P : LinearPolytope n m) : Prop where
  /-- Every row of `A` is nonzero. -/
  row_ne_zero : ∀ i : Fin m, P.rowVec i ≠ 0
  /-- The feasible set `P.carrier` is compact. -/
  isCompact : IsCompact P.carrier
  /-- The feasible set `P.carrier` is full-dimensional (has nonempty interior). -/
  interior_nonempty : (interior P.carrier).Nonempty
  /-- Each constraint `a_iᵀ w ≤ b_i` defines a facet of `P.carrier`. -/
  isFacet_facet : ∀ i : Fin m, Convex.IsFacet P.carrier (P.facet i)
  /-- Distinct rows define distinct facets. -/
  facet_inj : Function.Injective P.facet

namespace IsIrredundantCompactPolytope

variable {n m : ℕ} {P : LinearPolytope n m}

theorem carrier_nonempty (hP : IsIrredundantCompactPolytope P) : P.carrier.Nonempty :=
  hP.interior_nonempty.mono interior_subset

theorem isCompactPolyhedron (hP : IsIrredundantCompactPolytope P) :
    Convex.IsCompactPolyhedron P.carrier :=
  Convex.isCompactPolyhedron_iff.mpr
    ⟨hP.carrier_nonempty, hP.isCompact, P.isConvexPolyhedron_carrier⟩

theorem isPolytope (hP : IsIrredundantCompactPolytope P) : Convex.IsPolytope P.carrier :=
  (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hP.isCompactPolyhedron).2

/-- The finite vertex set $V = \mathrm{extremePoints}(S)$ of an irredundant compact polytope. -/
noncomputable def vertices (hP : IsIrredundantCompactPolytope P) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  hP.isPolytope.extremePoints_finite.toFinset

theorem vertices_def (hP : IsIrredundantCompactPolytope P) :
    hP.vertices = hP.isPolytope.extremePoints_finite.toFinset := (rfl)

@[simp, grind =]
theorem mem_vertices_iff (hP : IsIrredundantCompactPolytope P)
    {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ hP.vertices ↔ w ∈ P.carrier.extremePoints ℝ := by
  rw [vertices_def]
  simp

theorem vertices_subset_carrier (hP : IsIrredundantCompactPolytope P) :
    (hP.vertices : Set (EuclideanSpace ℝ (Fin n))) ⊆ P.carrier := by
  intro w hw
  exact ((hP.mem_vertices_iff).mp hw).1

theorem carrier_eq_convexHull_vertices (hP : IsIrredundantCompactPolytope P) :
    P.carrier = convexHull ℝ (hP.vertices : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [hP.isPolytope.convexHull_extremePoints]
  congr 1
  ext w
  symm
  rw [Finset.mem_coe, hP.mem_vertices_iff]

theorem vertices_nonempty (hP : IsIrredundantCompactPolytope P) : hP.vertices.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hconv := hP.carrier_eq_convexHull_vertices
  rw [h, Finset.coe_empty, convexHull_empty] at hconv
  exact absurd hconv (Set.Nonempty.ne_empty hP.carrier_nonempty)

end IsIrredundantCompactPolytope

/-! ### Optimal solution set, optimal value, and tie-broken vertex selector -/

section Optimization

variable {n : ℕ}

/-- The optimal solution set $W^\star(c) = \mathrm{argmin}_{w \in S} c^\top w$, expressed via
`Convex.supportFaceSet S (-c)`. -/
noncomputable def optSet (S : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Convex.supportFaceSet S (-c)

theorem optSet_def (S : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) :
    optSet S c = Convex.supportFaceSet S (-c) := (rfl)

@[simp, grind =]
theorem mem_optSet_iff {S : Set (EuclideanSpace ℝ (Fin n))} {c w : EuclideanSpace ℝ (Fin n)} :
    w ∈ optSet S c ↔ w ∈ S ∧ ∀ y ∈ S, ⟪c, w⟫_ℝ ≤ ⟪c, y⟫_ℝ := by
  rw [optSet_def, Convex.mem_supportFaceSet_iff]
  simp only [inner_neg_right, real_inner_comm]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ neg_le_neg_iff

theorem optSet_subset {S : Set (EuclideanSpace ℝ (Fin n))} (c : EuclideanSpace ℝ (Fin n)) :
    optSet S c ⊆ S := by
  rw [optSet_def]; exact Convex.supportFaceSet_subset S (-c)

@[simp]
theorem optSet_zero (S : Set (EuclideanSpace ℝ (Fin n))) : optSet S 0 = S := by
  rw [optSet_def]; simp

theorem optSet_smul_pos (S : Set (EuclideanSpace ℝ (Fin n))) {γ : ℝ} (hγ : 0 < γ)
    (c : EuclideanSpace ℝ (Fin n)) : optSet S (γ • c) = optSet S c := by
  ext w
  simp only [mem_optSet_iff, inner_smul_left, starRingEnd_apply, star_trivial]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ mul_le_mul_iff_right₀ hγ

theorem convex_optSet {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S)
    (c : EuclideanSpace ℝ (Fin n)) : Convex ℝ (optSet S c) := by
  rw [optSet_def]; exact Convex.convex_supportFaceSet hS (-c)

theorem isCompact_optSet {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (c : EuclideanSpace ℝ (Fin n)) : IsCompact (optSet S c) := by
  rw [optSet_def]; exact Convex.isCompact_supportFaceSet hS (-c)

theorem optSet_nonempty {S : Set (EuclideanSpace ℝ (Fin n))} (hSne : S.Nonempty)
    (hS : IsCompact S) (c : EuclideanSpace ℝ (Fin n)) : (optSet S c).Nonempty := by
  rw [optSet_def]; exact Convex.supportFaceSet_nonempty hS hSne (-c)

/-- The optimal objective value $z^\star(c) = \inf_{w \in S} c^\top w$. -/
noncomputable def optVal (S : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun w ↦ ⟪c, w⟫_ℝ) '' S)

theorem optVal_def (S : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) :
    optVal S c = sInf ((fun w ↦ ⟪c, w⟫_ℝ) '' S) := (rfl)

theorem optVal_le_of_mem {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (c : EuclideanSpace ℝ (Fin n)) {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ S) :
    optVal S c ≤ ⟪c, w⟫_ℝ := by
  rw [optVal_def]
  have hbdd : BddBelow ((fun y ↦ ⟪c, y⟫_ℝ) '' S) :=
    (hS.image (continuous_const.inner continuous_id)).bddBelow
  exact csInf_le hbdd ⟨w, hw, rfl⟩

theorem mem_optSet_iff_optVal {S : Set (EuclideanSpace ℝ (Fin n))} (hSne : S.Nonempty)
    (hS : IsCompact S) {c w : EuclideanSpace ℝ (Fin n)} :
    w ∈ optSet S c ↔ w ∈ S ∧ ⟪c, w⟫_ℝ = optVal S c := by
  rw [mem_optSet_iff, optVal_def]
  have hbdd : BddBelow ((fun y ↦ ⟪c, y⟫_ℝ) '' S) :=
    (hS.image (continuous_const.inner continuous_id)).bddBelow
  constructor
  · rintro ⟨hwS, hmin⟩
    refine ⟨hwS, le_antisymm ?_ (csInf_le hbdd ⟨w, hwS, rfl⟩)⟩
    exact le_csInf (hSne.image _) (by rintro _ ⟨y, hyS, rfl⟩; exact hmin y hyS)
  · rintro ⟨hwS, heq⟩
    exact ⟨hwS, fun y hyS ↦ heq ▸ csInf_le hbdd ⟨y, hyS, rfl⟩⟩

/-- A fixed tie-breaking optimal vertex selector $w^\star : \mathbb{R}^n \to V$ returning an
extreme point of `S` in $W^\star(c)$ for every cost `c`. -/
def IsOptimalVertexSelector (S : Set (EuclideanSpace ℝ (Fin n)))
    (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ c : EuclideanSpace ℝ (Fin n), wStar c ∈ optSet S c ∧ wStar c ∈ S.extremePoints ℝ

theorem isOptimalVertexSelector_def (S : Set (EuclideanSpace ℝ (Fin n)))
    (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsOptimalVertexSelector S wStar =
      ∀ c : EuclideanSpace ℝ (Fin n), wStar c ∈ optSet S c ∧ wStar c ∈ S.extremePoints ℝ := (rfl)

@[simp, grind =]
theorem isOptimalVertexSelector_iff {S : Set (EuclideanSpace ℝ (Fin n))}
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsOptimalVertexSelector S wStar ↔
      ∀ c : EuclideanSpace ℝ (Fin n), wStar c ∈ optSet S c ∧ wStar c ∈ S.extremePoints ℝ := by
  rw [isOptimalVertexSelector_def]

theorem exists_isOptimalVertexSelector {S : Set (EuclideanSpace ℝ (Fin n))}
    (hSne : S.Nonempty) (hS : Convex.IsPolytope S) :
    ∃ wStar, IsOptimalVertexSelector S wStar := by
  classical
  have hcomp : IsCompact S := hS.isCompact
  have hex : ∀ c : EuclideanSpace ℝ (Fin n),
      ∃ w, w ∈ optSet S c ∧ w ∈ S.extremePoints ℝ := fun c ↦ by
    have hopt_ne := optSet_nonempty hSne hcomp c
    have hopt_comp := isCompact_optSet hcomp c
    obtain ⟨w, hw⟩ := hopt_comp.extremePoints_nonempty hopt_ne
    have hface : Convex.IsFace S (optSet S c) := by
      rw [optSet_def]; exact Convex.isFace_supportFaceSet S (-c)
    exact ⟨w, hw.1, hface.isExtreme.extremePoints_subset_extremePoints hw⟩
  choose wStar hwStar using hex
  exact ⟨wStar, (isOptimalVertexSelector_iff).mpr hwStar⟩

end Optimization

/-! ### Normal cones, incidence index sets, and angular distance -/

section Incidence

variable {n m : ℕ}

/-- The normal cone $\mathrm{cone}(w) = \{c \in \mathbb{R}^n : w \in W^\star(c)\}$ at `w`, equal to
`- Convex.normalCone S {w}`. -/
noncomputable def normalConeVertex (S : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  -Convex.normalCone S {w}

theorem normalConeVertex_def (S : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n)) :
    normalConeVertex S w = -Convex.normalCone S {w} := (rfl)

@[simp, grind =]
theorem mem_normalConeVertex_iff {S : Set (EuclideanSpace ℝ (Fin n))}
    {w c : EuclideanSpace ℝ (Fin n)} :
    c ∈ normalConeVertex S w ↔ w ∈ optSet S c := by
  rw [normalConeVertex_def, optSet_def]
  simp [Set.mem_neg, Convex.mem_normalCone_iff]

theorem normalConeVertex_isClosed (S : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n)) : IsClosed (normalConeVertex S w) := by
  by_cases hw : w ∈ S
  · have heq : normalConeVertex S w =
        ⋂ y ∈ S, {c : EuclideanSpace ℝ (Fin n) | ⟪c, w⟫_ℝ ≤ ⟪c, y⟫_ℝ} := by
      ext c
      simp [mem_normalConeVertex_iff, mem_optSet_iff, hw]
    rw [heq]
    exact isClosed_biInter fun y _ ↦
      isClosed_le (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  · have heq : normalConeVertex S w = ∅ := by
      ext c
      simp [mem_normalConeVertex_iff, mem_optSet_iff, hw]
    rw [heq]
    exact isClosed_empty

theorem normalConeVertex_convex (S : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n)) : Convex ℝ (normalConeVertex S w) := by
  intro c₁ hc₁ c₂ hc₂ a b ha hb _
  rw [mem_normalConeVertex_iff, mem_optSet_iff] at hc₁ hc₂ ⊢
  refine ⟨hc₁.1, fun y hy ↦ ?_⟩
  simp only [inner_add_left, real_inner_smul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left (hc₁.2 y hy) ha)
    (mul_le_mul_of_nonneg_left (hc₂.2 y hy) hb)

theorem smul_mem_normalConeVertex {S : Set (EuclideanSpace ℝ (Fin n))}
    {w c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r) (hc : c ∈ normalConeVertex S w) :
    r • c ∈ normalConeVertex S w := by
  rw [mem_normalConeVertex_iff, mem_optSet_iff] at hc ⊢
  refine ⟨hc.1, fun y hy ↦ ?_⟩
  rw [real_inner_smul_left, real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (hc.2 y hy) hr

/-- Active facet index set $I_w = \{i \in \{1, \dots, m\} : a_i^\top w = b_i\}$ at a point `w`. -/
noncomputable def activeFacets (P : LinearPolytope n m) (w : EuclideanSpace ℝ (Fin n)) :
    Finset (Fin m) :=
  (Set.toFinite {i : Fin m | ⟪P.rowVec i, w⟫_ℝ = P.b i}).toFinset

theorem activeFacets_def (P : LinearPolytope n m) (w : EuclideanSpace ℝ (Fin n)) :
    activeFacets P w = (Set.toFinite {i : Fin m | ⟪P.rowVec i, w⟫_ℝ = P.b i}).toFinset := (rfl)

@[simp, grind =]
theorem mem_activeFacets_iff {P : LinearPolytope n m} {w : EuclideanSpace ℝ (Fin n)} {i : Fin m} :
    i ∈ activeFacets P w ↔ ⟪P.rowVec i, w⟫_ℝ = P.b i := by
  rw [activeFacets_def, Set.Finite.mem_toFinset]
  rfl

/-- Vertex index set $\mathcal{C}_i = \{w \in V : i \in I_w\}$ of facet `i`. -/
noncomputable def facetVertices {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (i : Fin m) : Finset (EuclideanSpace ℝ (Fin n)) :=
  (hP.vertices.finite_toSet.subset
    (Set.sep_subset (hP.vertices : Set (EuclideanSpace ℝ (Fin n)))
      (fun w ↦ i ∈ activeFacets P w))).toFinset

theorem facetVertices_def {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (i : Fin m) :
    facetVertices hP i =
      (hP.vertices.finite_toSet.subset
        (Set.sep_subset (hP.vertices : Set (EuclideanSpace ℝ (Fin n)))
          (fun w ↦ i ∈ activeFacets P w))).toFinset := (rfl)

@[simp, grind =]
theorem mem_facetVertices_iff {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    {i : Fin m} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ facetVertices hP i ↔ w ∈ hP.vertices ∧ i ∈ activeFacets P w := by
  rw [facetVertices_def, Set.Finite.mem_toFinset]
  rfl

/-- Maximum number of active facets at any vertex: $K = \max_{w \in V} |I_w|$. -/
noncomputable def maxActiveCount {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P) :
    ℕ :=
  hP.vertices.sup (fun w ↦ (activeFacets P w).card)

theorem maxActiveCount_def {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P) :
    maxActiveCount hP = hP.vertices.sup (fun w ↦ (activeFacets P w).card) := (rfl)

theorem card_activeFacets_le_maxActiveCount {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    (activeFacets P w).card ≤ maxActiveCount hP := by
  rw [maxActiveCount_def]
  exact Finset.le_sup (f := fun v ↦ (activeFacets P v).card) hw

/-- Neighboring vertices $N_V(w) = \{v \in V : \dim(\mathrm{cone}(v) \cap \mathrm{cone}(w)) = n-1\}$
whose normal cones share a facet with $\mathrm{cone}(w)$. -/
noncomputable def neighborVertices {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (w : EuclideanSpace ℝ (Fin n)) : Finset (EuclideanSpace ℝ (Fin n)) :=
  (hP.vertices.finite_toSet.subset
    (Set.sep_subset (hP.vertices : Set (EuclideanSpace ℝ (Fin n))) (fun v ↦
      Module.finrank ℝ
        (vectorSpan ℝ (normalConeVertex P.carrier v ∩ normalConeVertex P.carrier w)) + 1 =
        n))).toFinset

theorem neighborVertices_def {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (w : EuclideanSpace ℝ (Fin n)) :
    neighborVertices hP w =
      (hP.vertices.finite_toSet.subset
        (Set.sep_subset (hP.vertices : Set (EuclideanSpace ℝ (Fin n))) (fun v ↦
          Module.finrank ℝ
            (vectorSpan ℝ (normalConeVertex P.carrier v ∩ normalConeVertex P.carrier w)) + 1 =
            n))).toFinset := (rfl)

@[simp, grind =]
theorem mem_neighborVertices_iff {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    {w v : EuclideanSpace ℝ (Fin n)} :
    v ∈ neighborVertices hP w ↔
      v ∈ hP.vertices ∧ Module.finrank ℝ
        (vectorSpan ℝ (normalConeVertex P.carrier v ∩ normalConeVertex P.carrier w)) + 1 = n := by
  rw [neighborVertices_def, Set.Finite.mem_toFinset]
  rfl

/-- Angular distance $\angle(c, K) = \inf_{u \in K \setminus \{0\}} \angle(c, u)$ from a vector
`c` to a nonempty pointed cone `K`. -/
noncomputable def angularDistToCone (c : EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {θ : ℝ | ∃ u ∈ K, u ≠ 0 ∧ θ = InnerProductGeometry.angle c u}

theorem angularDistToCone_def (c : EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    angularDistToCone c K =
      sInf {θ : ℝ | ∃ u ∈ K, u ≠ 0 ∧ θ = InnerProductGeometry.angle c u} := (rfl)

theorem angularDistToCone_nonneg (c : EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) : 0 ≤ angularDistToCone c K := by
  rw [angularDistToCone_def]
  apply Real.sInf_nonneg
  rintro _ ⟨_, _, _, rfl⟩
  exact InnerProductGeometry.angle_nonneg _ _

theorem angularDistToCone_le_angle {c u : EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))} (huK : u ∈ K) (hu0 : u ≠ 0) :
    angularDistToCone c K ≤ InnerProductGeometry.angle c u := by
  rw [angularDistToCone_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact InnerProductGeometry.angle_nonneg _ _⟩
    ⟨u, huK, hu0, rfl⟩

end Incidence

/-! ### Extended angular prediction loss and classification generalization -/

section PredictionLoss

variable {n d : ℕ}

/-- Extended angular distance between two vectors with $\angle(0, 0) = 0$ and
$\angle(u, v) = \pi/2$ when exactly one of `u, v` is zero (`sec/model.tex:11`). -/
noncomputable def extAngle (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if u = 0 ∧ v = 0 then 0 else InnerProductGeometry.angle u v

theorem extAngle_def (u v : EuclideanSpace ℝ (Fin n)) :
    extAngle u v = if u = 0 ∧ v = 0 then 0 else InnerProductGeometry.angle u v := (rfl)

@[simp]
theorem extAngle_zero_zero : extAngle (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  simp [extAngle_def]

theorem extAngle_zero_left {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    extAngle 0 v = Real.pi / 2 := by
  simp [extAngle_def, hv]

theorem extAngle_zero_right {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    extAngle u 0 = Real.pi / 2 := by
  simp [extAngle_def, hu]

theorem extAngle_eq_angle {u v : EuclideanSpace ℝ (Fin n)} (h : ¬ (u = 0 ∧ v = 0)) :
    extAngle u v = InnerProductGeometry.angle u v := by
  simp [extAngle_def, h]

theorem extAngle_of_ne_zero_left {u v : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    extAngle u v = InnerProductGeometry.angle u v :=
  extAngle_eq_angle fun h ↦ hu h.1

theorem extAngle_of_ne_zero_right {u v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    extAngle u v = InnerProductGeometry.angle u v :=
  extAngle_eq_angle fun h ↦ hv h.2

theorem extAngle_comm (u v : EuclideanSpace ℝ (Fin n)) : extAngle u v = extAngle v u := by
  simp only [extAngle_def, and_comm, InnerProductGeometry.angle_comm]

theorem extAngle_nonneg (u v : EuclideanSpace ℝ (Fin n)) : 0 ≤ extAngle u v := by
  rw [extAngle_def]
  split_ifs
  · exact le_rfl
  · exact InnerProductGeometry.angle_nonneg _ _

theorem extAngle_le_pi (u v : EuclideanSpace ℝ (Fin n)) : extAngle u v ≤ Real.pi := by
  rw [extAngle_def]
  split_ifs
  · exact Real.pi_nonneg
  · exact InnerProductGeometry.angle_le_pi _ _

@[simp]
theorem extAngle_smul_left_of_pos (u v : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    extAngle (r • u) v = extAngle u v := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [extAngle_of_ne_zero_left (smul_ne_zero hr.ne' hu), extAngle_of_ne_zero_left hu,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hr]

@[simp]
theorem extAngle_smul_right_of_pos (u v : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    extAngle u (r • v) = extAngle u v := by
  rw [extAngle_comm, extAngle_smul_left_of_pos _ _ hr, extAngle_comm]

theorem extAngle_eq_zero_iff {u v : EuclideanSpace ℝ (Fin n)} :
    extAngle u v = 0 ↔ (u = 0 ∧ v = 0) ∨ (u ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ v = r • u) := by
  rw [extAngle_def]
  split_ifs with h0
  · simp [h0]
  · rw [InnerProductGeometry.angle_eq_zero_iff]
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · exact False.elim (h0 h)
      · exact h

theorem extAngle_eq_zero_of_ne_zero_right {u v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    extAngle u v = 0 ↔ ∃ r : ℝ, 0 < r ∧ u = r • v := by
  rw [extAngle_of_ne_zero_right hv, InnerProductGeometry.angle_eq_zero_iff]
  constructor
  · rintro ⟨hu, r, hr, rfl⟩
    exact ⟨r⁻¹, inv_pos.mpr hr, by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩
  · rintro ⟨r, hr, rfl⟩
    have hu : r • v ≠ 0 := smul_ne_zero hr.ne' hv
    exact ⟨hu, r⁻¹, inv_pos.mpr hr, by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩

/-- Prediction loss $L_{\mathrm{pred}}(P^a, P^{DM}, x) = \angle(P^a x, P^{DM} x)$
(`def:prediction`). -/
noncomputable def predLoss (P_a P_DM : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  extAngle (P_a.toEuclideanLin x) (P_DM.toEuclideanLin x)

theorem predLoss_def (P_a P_DM : Matrix (Fin n) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    predLoss P_a P_DM x = extAngle (P_a.toEuclideanLin x) (P_DM.toEuclideanLin x) := (rfl)

theorem predLoss_nonneg (P_a P_DM : Matrix (Fin n) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ predLoss P_a P_DM x :=
  extAngle_nonneg _ _

theorem predLoss_le_pi (P_a P_DM : Matrix (Fin n) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    predLoss P_a P_DM x ≤ Real.pi :=
  extAngle_le_pi _ _

@[simp]
theorem predLoss_smul_pos {γ : ℝ} (hγ : 0 < γ) (P : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : predLoss (γ • P) P x = 0 := by
  have hmap : (γ • P).toEuclideanLin x = γ • P.toEuclideanLin x := by
    rw [map_smul, LinearMap.smul_apply]
  by_cases hx : P.toEuclideanLin x = 0
  · simp [predLoss_def, hx]
  · rw [predLoss_def, hmap, extAngle_smul_left_of_pos _ _ hγ,
      extAngle_of_ne_zero_left hx, InnerProductGeometry.angle_self hx]

/-- Empirical prediction loss $L_{\mathrm{pred}}(P^a, P^{DM}; D) =
\frac{1}{N} \sum_{i=1}^N \angle(P^a x_i, P^{DM} x_i)$ (`def:prediction`). -/
noncomputable def empPredLoss (P_a P_DM : Matrix (Fin n) (Fin d) ℝ) {N : ℕ}
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, predLoss P_a P_DM (xs i)

theorem empPredLoss_def (P_a P_DM : Matrix (Fin n) (Fin d) ℝ) {N : ℕ}
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) :
    empPredLoss P_a P_DM xs = (N : ℝ)⁻¹ * ∑ i : Fin N, predLoss P_a P_DM (xs i) := (rfl)

theorem empPredLoss_nonneg (P_a P_DM : Matrix (Fin n) (Fin d) ℝ) {N : ℕ}
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ empPredLoss P_a P_DM xs := by
  rw [empPredLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ predLoss_nonneg _ _ _)

/-- The probability simplex $S = \{w \in \mathbb{R}_+^n : \sum_{j=1}^n w_j = 1\}$ in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def simplexSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | (∀ j : Fin n, 0 ≤ w j) ∧ ∑ j : Fin n, w j = 1}

theorem simplexSet_def (n : ℕ) :
    simplexSet n = {w | (∀ j : Fin n, 0 ≤ w j) ∧ ∑ j : Fin n, w j = 1} := (rfl)

@[simp, grind =]
theorem mem_simplexSet_iff {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ simplexSet n ↔ (∀ j : Fin n, 0 ≤ w j) ∧ ∑ j : Fin n, w j = 1 := by
  rw [simplexSet_def]; rfl

theorem convex_simplexSet (n : ℕ) : Convex ℝ (simplexSet n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_simplexSet_iff] at hx hy ⊢
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2, mul_one]
  exact hab

theorem single_mem_simplexSet (i : Fin n) :
    EuclideanSpace.single i (1 : ℝ) ∈ simplexSet n := by
  classical
  rw [mem_simplexSet_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · simp only [PiLp.single_apply]
    split_ifs <;> norm_num
  · simp

theorem simplexSet_eq_convexHull_single (n : ℕ) :
    simplexSet n = convexHull ℝ
      (Finset.univ.image (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) :
        Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  have hsum_apply : ∀ (s : Finset (Fin n)) (f : Fin n → EuclideanSpace ℝ (Fin n)) (j : Fin n),
      (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
    intro s f j
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, ih]
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_simplexSet n))
  · intro w hw
    rw [mem_simplexSet_iff] at hw
    have hw_rep : w = ∑ i : Fin n, w i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      rw [hsum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
      simp
    rw [hw_rep]
    exact (convex_convexHull ℝ _).sum_mem
      (fun i _ ↦ hw.1 i) hw.2 fun i _ ↦ subset_convexHull ℝ _ (by simp)
  · intro x hx
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hx
    rcases hx with ⟨i, rfl⟩
    exact single_mem_simplexSet i

theorem isPolytope_simplexSet (n : ℕ) : Convex.IsPolytope (simplexSet n) := by
  classical
  exact ⟨Finset.univ.image (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)),
    (simplexSet_eq_convexHull_single n).symm⟩

theorem extremePoints_simplexSet (n : ℕ) :
    (simplexSet n).extremePoints ℝ = range (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) := by
  classical
  refine Subset.antisymm ?_ ?_
  · have hconv := simplexSet_eq_convexHull_single n
    rw [Finset.coe_image, Finset.coe_univ, image_univ] at hconv
    rw [hconv]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨i, rfl⟩
    refine mem_extremePoints_iff_left.mpr ⟨single_mem_simplexSet i, fun w₁ hw₁ w₂ hw₂ hseg ↦ ?_⟩
    rw [mem_simplexSet_iff] at hw₁ hw₂
    obtain ⟨a, b, ha, hb, _, heq⟩ := hseg
    have hcoord (j : Fin n) (hj : j ≠ i) : w₁ j = 0 := by
      have hsum0 : a * w₁ j + b * w₂ j = 0 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) heq
        simpa [PiLp.single_apply, hj] using this
      have h1 : 0 ≤ a * w₁ j := mul_nonneg ha.le (hw₁.1 j)
      have h2 : 0 ≤ b * w₂ j := mul_nonneg hb.le (hw₂.1 j)
      have ha1 : a * w₁ j = 0 := by linarith
      exact (mul_eq_zero.mp ha1).resolve_left ha.ne'
    have hw₁i : w₁ i = 1 := by
      rw [← hw₁.2, Finset.sum_eq_single i (fun j _ hj ↦ hcoord j hj) (by simp)]
    ext j
    by_cases hj : j = i
    · subst hj
      simp [hw₁i]
    · simp [hcoord j hj, Ne.symm hj]

theorem single_mem_optSet_simplexSet_iff (c : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    EuclideanSpace.single i (1 : ℝ) ∈ optSet (simplexSet n) c ↔ ∀ j : Fin n, c i ≤ c j := by
  classical
  rw [mem_optSet_iff]
  have hinner (w : EuclideanSpace ℝ (Fin n)) : ⟪c, w⟫_ℝ = ∑ j : Fin n, c j * w j := by
    simp [PiLp.inner_apply, mul_comm]
  have hi_inner : ⟪c, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = c i := by
    rw [hinner, Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
    simp
  refine ⟨fun ⟨_, hmin⟩ j ↦ ?_, fun hle ↦ ⟨single_mem_simplexSet i, fun w hw ↦ ?_⟩⟩
  · have hj_inner : ⟪c, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = c j := by
      rw [hinner, Finset.sum_eq_single j (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
      simp
    simpa [hi_inner, hj_inner] using hmin _ (single_mem_simplexSet j)
  · rw [mem_simplexSet_iff] at hw
    rw [hi_inner, hinner]
    calc
      c i = c i * ∑ j : Fin n, w j := by rw [hw.2, mul_one]
      _ = ∑ j : Fin n, c i * w j := Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin n, c j * w j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle j) (hw.1 j)

/-- Under matched tie-breaking `wStar c = e_{labelSel (-c)}`, `wStar` is an optimal vertex selector
on `simplexSet n` if and only if `labelSel` selects a maximizing coordinate of every class-utility
vector (`sec/app-proof.tex:2-9`). -/
theorem isOptimalVertexSelector_simplexSet_iff_labelSel
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {labelSel : EuclideanSpace ℝ (Fin n) → Fin n}
    (hmatch : ∀ c : EuclideanSpace ℝ (Fin n),
      wStar c = EuclideanSpace.single (labelSel (-c)) (1 : ℝ)) :
    IsOptimalVertexSelector (simplexSet n) wStar ↔
      ∀ u : EuclideanSpace ℝ (Fin n), ∀ j : Fin n, u j ≤ u (labelSel u) := by
  rw [isOptimalVertexSelector_iff]
  refine ⟨fun hwStar u j ↦ ?_, fun hlabel c ↦ ?_⟩
  · have hopt := (hwStar (-u)).1
    rw [hmatch (-u), neg_neg, single_mem_optSet_simplexSet_iff] at hopt
    have hj := hopt j
    simp only [PiLp.neg_apply, neg_le_neg_iff] at hj
    exact hj
  · rw [hmatch c]
    refine ⟨(single_mem_optSet_simplexSet_iff c (labelSel (-c))).mpr fun j ↦ ?_, ?_⟩
    · have hj := hlabel (-c) j
      simp only [PiLp.neg_apply, neg_le_neg_iff] at hj
      exact hj
    · rw [extremePoints_simplexSet]
      exact ⟨labelSel (-c), rfl⟩

/-- Every tie-broken optimal vertex selector on `simplexSet n` induces a matched maximizing
class-label selector (`sec/app-proof.tex:2-9`). -/
theorem exists_labelSel_of_isOptimalVertexSelector_simplexSet
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector (simplexSet n) wStar) :
    ∃ labelSel : EuclideanSpace ℝ (Fin n) → Fin n,
      (∀ u : EuclideanSpace ℝ (Fin n), ∀ j : Fin n, u j ≤ u (labelSel u)) ∧
      ∀ c : EuclideanSpace ℝ (Fin n),
        wStar c = EuclideanSpace.single (labelSel (-c)) (1 : ℝ) := by
  classical
  have hex : ∀ u : EuclideanSpace ℝ (Fin n),
      ∃ i : Fin n, wStar (-u) = EuclideanSpace.single i (1 : ℝ) := fun u ↦ by
    have hext := (isOptimalVertexSelector_iff.mp hwStar (-u)).2
    rw [extremePoints_simplexSet] at hext
    obtain ⟨i, hi⟩ := hext
    exact ⟨i, hi.symm⟩
  choose labelSel hlabelSel using hex
  have hmatch : ∀ c : EuclideanSpace ℝ (Fin n),
      wStar c = EuclideanSpace.single (labelSel (-c)) (1 : ℝ) := fun c ↦ by
    simpa [neg_neg] using hlabelSel (-c)
  exact ⟨labelSel, (isOptimalVertexSelector_simplexSet_iff_labelSel hmatch).mp hwStar, hmatch⟩

/-- **Classification generalization (`prop:generalize-classification`)**: for the standard
probability simplex $S = \{w \in \mathbb{R}_+^n : \sum_{j=1}^n w_j = 1\}$, let $p(x) = -s(x)$ be
the negative class utility vector of an $n$-class classifier. With matched tie-breaking rules
(`wStar c = e_{labelSel (-c)}`), returning the optimal vertex $w^\star(p(x)) = e_i$ is equivalent
to returning the maximizing class label $i$ for utility $s(x)$. -/
theorem prop_generalize_classification {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {labelSel : EuclideanSpace ℝ (Fin n) → Fin n}
    (hwStar : IsOptimalVertexSelector (simplexSet n) wStar)
    (hmatch : ∀ c : EuclideanSpace ℝ (Fin n),
      wStar c = EuclideanSpace.single (labelSel (-c)) (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (wStar (-s x) = EuclideanSpace.single i (1 : ℝ) ↔ labelSel (s x) = i) ∧
      (∀ j : Fin n, s x j ≤ s x (labelSel (s x))) ∧
      EuclideanSpace.single (labelSel (s x)) (1 : ℝ) ∈ optSet (simplexSet n) (-s x) := by
  classical
  have hlabel := (isOptimalVertexSelector_simplexSet_iff_labelSel hmatch).mp hwStar
  have hsingle_inj : Function.Injective (fun k : Fin n ↦ EuclideanSpace.single k (1 : ℝ)) := by
    intro a b hab
    by_contra hne
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v a) hab
    simp [Ne.symm hne] at hval
  have heq_iff : wStar (-s x) = EuclideanSpace.single i (1 : ℝ) ↔ labelSel (s x) = i := by
    rw [hmatch (-s x), neg_neg]
    exact hsingle_inj.eq_iff
  have hopt_mem :
      EuclideanSpace.single (labelSel (s x)) (1 : ℝ) ∈ optSet (simplexSet n) (-s x) := by
    rw [← neg_neg (s x), ← hmatch (-s x), neg_neg]
    exact ((isOptimalVertexSelector_iff.mp hwStar) (-s x)).1
  exact ⟨heq_iff, hlabel (s x), hopt_mem⟩

end PredictionLoss

end Papers.arxiv_2610_29918
