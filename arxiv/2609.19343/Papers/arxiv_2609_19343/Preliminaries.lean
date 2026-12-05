module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmaya Karmarkar, Yves Lucet,
   "Computing the convex envelope of bivariate piecewise linear-quadratic functions in linear
   time", arXiv:2609.19343 (v1), https://arxiv.org/abs/2609.19343. Original paper copyright
   (c) 2026 Tanmaya Karmarkar, Yves Lucet, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Pointed
public import PaperLib.Analysis.Convex.ConvexEnvelope
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.LocallyFinite

/-!
# Preliminaries on PLQ Functions, Parabolic Subdivisions, and Conjugate Structure

Formalizes Sections 1, 2, and 3 of Tanmaya Karmarkar and Yves Lucet,
*"Computing the convex envelope of bivariate piecewise linear-quadratic functions in linear time"*,
`arXiv:2609.19343v1` (`biconjugate.tex`):

- **Planar vectors (`vec2`)**: coordinate constructor on `EuclideanSpace ℝ (Fin 2)` with
  evaluation, extensionality, inner-product, vector-space, and coordinate-continuity APIs.
- **Section 1 minimizer inclusion (`erealArgmin`)**:
  $\overline{\mathrm{conv}}(\mathrm{argmin}\, J) \subseteq \mathrm{argmin}(J^{\star\star})$
  for any $J : E \to \overline{\mathbb{R}}$ avoiding $-\infty$ on a real normed inner product space
  (`closure_convexHull_erealArgmin_subset_biconjugate`).
- **Section 2 PLQ regularity**: `effectiveDom`, `TauCeti.IsProper` domain characterization
  (`isProper_iff_nonempty_effectiveDom`), `quadAffineFun`, `IsPLQ` (with piece-restriction
  agreement per Rockafellar–Wets Def. 10.20), and Rockafellar–Wets Prop. 10.21 consequences
  (`IsPLQ.ne_bot`, `IsPLQ.isClosed_effectiveDom`, `IsPLQ.lowerSemicontinuous`, and
  `IsPLQ.continuousOn_effectiveDom`).
- **Polyhedral and parabolic subdivisions**: `IsHyperplane`, `IsClosedHalfspace`,
  `IsPolyhedralConeSet`, planar edge predicates (`IsSegmentEdge`, `IsRayEdge`, `IsLineEdge`,
  `IsLinearEdge`), `IsPolyhedralSubdivision` (with face `IsExtreme` intersection conditions),
  `planarQuad`, `IsParabola`, `IsParabolicRegion`, `IsParabolicSubdivision`, `IsParabolicFun`,
  polyhedral-to-parabolic bridges, benchmark regions ($y \ge x^2$ and $y \le x^2 \land 1 \le y$),
  and global convexity of parabolic functions (`convexOn_univ_planarQuad_of_disc_eq_zero`,
  `IsParabolicFun.convexOn_univ`).
- **Four-step piecewise biconjugate decomposition**: `fenchelConjugate_iInf`,
  `fenchelConjugate_iInf_biconjugate`, `biconjugate_iInf_eq_fenchelConjugate_iSup`,
  `biconjugate_iInf_biconjugate`, affine-addition commutation for `TauCeti.fenchelConjugate` and
  `Convex.IsConvexEnvelopeOn`, and the 2D indefinite quadratic rotation to $(x_0, x_1) \mapsto
  x_0 x_1$ (`exists_continuousLinearEquiv_planarQuad_eq_mul`).
- **Section 3 conjugate piece classification**: `IsAffinePlanarFun`,
  `IsConjugatePieceType1`, `IsConjugatePieceType2`, `IsConjugatePieceType3`, and
  `IsConjugatePieceType4`.

## Main declarations

- `Papers.arxiv_2609_19343.vec2`, `Papers.arxiv_2609_19343.vec2_def`,
  `Papers.arxiv_2609_19343.vec2_zero`,
  `Papers.arxiv_2609_19343.vec2_one`, `Papers.arxiv_2609_19343.ext_vec2`,
  `Papers.arxiv_2609_19343.inner_vec2`.
- `Papers.arxiv_2609_19343.erealArgmin`, `Papers.arxiv_2609_19343.erealArgmin_def`,
  `Papers.arxiv_2609_19343.mem_erealArgmin_iff`,
  `Papers.arxiv_2609_19343.closure_convexHull_erealArgmin_subset_biconjugate`.
- `Papers.arxiv_2609_19343.effectiveDom`,
  `Papers.arxiv_2609_19343.isProper_iff_nonempty_effectiveDom`,
  `Papers.arxiv_2609_19343.nonempty_effectiveDom_of_isProper`,
  `Papers.arxiv_2609_19343.quadAffineFun`, `Papers.arxiv_2609_19343.IsPLQ`,
  `Papers.arxiv_2609_19343.isPLQ_of_iInf_of_eqOn`,
  `Papers.arxiv_2609_19343.IsPLQ.ne_bot`, `Papers.arxiv_2609_19343.IsPLQ.isClosed_effectiveDom`,
  `Papers.arxiv_2609_19343.IsPLQ.lowerSemicontinuous`,
  `Papers.arxiv_2609_19343.IsPLQ.continuousOn_effectiveDom`,
  `Papers.arxiv_2609_19343.continuousOn_iUnion_of_isConvexPolyhedron_of_eqOn`.
- `Papers.arxiv_2609_19343.IsHyperplane`, `Papers.arxiv_2609_19343.IsClosedHalfspace`,
  `Papers.arxiv_2609_19343.IsPolyhedralConeSet`,
  `Papers.arxiv_2609_19343.IsSegmentEdge`, `Papers.arxiv_2609_19343.IsRayEdge`,
  `Papers.arxiv_2609_19343.IsLineEdge`, `Papers.arxiv_2609_19343.IsLinearEdge`,
  `Papers.arxiv_2609_19343.IsPolyhedralSubdivision`, `Papers.arxiv_2609_19343.planarQuad`,
  `Papers.arxiv_2609_19343.hasGradientAt_planarQuad`, `Papers.arxiv_2609_19343.IsParabola`,
  `Papers.arxiv_2609_19343.IsParabolicRegion`, `Papers.arxiv_2609_19343.IsParabolicSubdivision`,
  `Papers.arxiv_2609_19343.IsParabolicFun`,
  `Papers.arxiv_2609_19343.IsPolyhedralSubdivision.isParabolicSubdivision`,
  `Papers.arxiv_2609_19343.IsParabolicFun.convexOn_univ`.
- `Papers.arxiv_2609_19343.fenchelConjugate_iInf`,
  `Papers.arxiv_2609_19343.fenchelConjugate_iInf_biconjugate`,
  `Papers.arxiv_2609_19343.biconjugate_iInf_eq_fenchelConjugate_iSup`,
  `Papers.arxiv_2609_19343.biconjugate_iInf_biconjugate`,
  `Papers.arxiv_2609_19343.fenchelConjugate_add_affine`,
  `Papers.arxiv_2609_19343.isConvexEnvelopeOn_add_affine_iff`,
  `Papers.arxiv_2609_19343.exists_continuousLinearEquiv_planarQuad_eq_mul`.
- `Papers.arxiv_2609_19343.IsAffinePlanarFun`, `Papers.arxiv_2609_19343.IsConjugatePieceType1`,
  `Papers.arxiv_2609_19343.IsConjugatePieceType2`,
  `Papers.arxiv_2609_19343.IsConjugatePieceType3`,
  `Papers.arxiv_2609_19343.IsConjugatePieceType4`.

## Source correspondence

Anchored to `biconjugate.tex` (`arXiv:2609.19343v1`):

- Section 1 (`\label{s:intro}`, lines 94–95): `erealArgmin`,
  `closure_convexHull_erealArgmin_subset_biconjugate`.
- Section 2 (`\label{s:prelim}`, lines 127–191, lines 195–213):
  `effectiveDom`, `isProper_iff_nonempty_effectiveDom`, `quadAffineFun`, `IsPLQ`, `IsHyperplane`,
  `IsClosedHalfspace`, `IsPolyhedralConeSet`, `IsSegmentEdge`, `IsRayEdge`, `IsLineEdge`,
  `IsLinearEdge`, `IsPolyhedralSubdivision`, `planarQuad`, `IsParabola`, `IsParabolicRegion`,
  `IsParabolicSubdivision`, `IsParabolicFun`, `fenchelConjugate_iInf`,
  `fenchelConjugate_iInf_biconjugate`, `biconjugate_iInf_eq_fenchelConjugate_iSup`,
  `biconjugate_iInf_biconjugate`, `isConvexEnvelopeOn_add_affine_iff`,
  `exists_continuousLinearEquiv_planarQuad_eq_mul`.
- Section 3 (`\label{s:struct}`, `\eqref{eq:qp}`, lines 242–328):
  `IsAffinePlanarFun`, `IsConjugatePieceType1`, `IsConjugatePieceType2`,
  `IsConjugatePieceType3`, `IsConjugatePieceType4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19343

open Set Filter Topology VariationalAnalysis

/-! ### 1. Planar Point Constructor and Coordinate Helpers -/

section PlaneCoords

/-- Constructs a point in `EuclideanSpace ℝ (Fin 2)` from coordinates `(x₀, x₁)`. -/
@[expose]
def vec2 (x₀ x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₀, x₁]

/-- Definitional unfolding of `Papers.arxiv_2609_19343.vec2`. -/
theorem vec2_def (x₀ x₁ : ℝ) : vec2 x₀ x₁ = WithLp.toLp 2 ![x₀, x₁] := rfl

/-- The zeroth coordinate of `vec2 x₀ x₁` is `x₀`. -/
@[simp, grind =]
theorem vec2_zero (x₀ x₁ : ℝ) : (vec2 x₀ x₁) 0 = x₀ := rfl

/-- The first coordinate of `vec2 x₀ x₁` is `x₁`. -/
@[simp, grind =]
theorem vec2_one (x₀ x₁ : ℝ) : (vec2 x₀ x₁) 1 = x₁ := rfl

/-- Extensionality for `EuclideanSpace ℝ (Fin 2)` via coordinates `0` and `1`. -/
theorem ext_vec2 {x y : EuclideanSpace ℝ (Fin 2)} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

/-- Inner product formula on `EuclideanSpace ℝ (Fin 2)` in coordinates. -/
theorem inner_vec2 (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Addition of `vec2` points adds coordinates. -/
@[simp, grind =]
theorem vec2_add (x₀ x₁ y₀ y₁ : ℝ) : vec2 x₀ x₁ + vec2 y₀ y₁ = vec2 (x₀ + y₀) (x₁ + y₁) :=
  ext_vec2 rfl rfl

/-- Subtraction of `vec2` points subtracts coordinates. -/
@[simp, grind =]
theorem vec2_sub (x₀ x₁ y₀ y₁ : ℝ) : vec2 x₀ x₁ - vec2 y₀ y₁ = vec2 (x₀ - y₀) (x₁ - y₁) :=
  ext_vec2 rfl rfl

/-- Scalar multiplication of `vec2` scales both coordinates. -/
@[simp, grind =]
theorem vec2_smul (c x₀ x₁ : ℝ) : c • vec2 x₀ x₁ = vec2 (c * x₀) (c * x₁) :=
  ext_vec2 rfl rfl

/-- `vec2 0 0` is the zero vector of `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem vec2_zero_zero : vec2 0 0 = 0 := ext_vec2 rfl rfl

/-- Coordinate projection onto index `0` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_eval_zero : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
  (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).continuous

/-- Coordinate projection onto index `1` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_eval_one : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
  (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).continuous

end PlaneCoords

/-! ### 2. Minimizer Set and Biconjugate Minimizer Inclusion (Section 1) -/

section ArgminBiconjugate

/-- The set of global minimizers of an extended-real function `J : E → EReal`, requiring `J x ≠ ⊤`
so that `⊤` cannot be a minimizer of a function finite somewhere (or identically `⊤`). -/
def erealArgmin {E : Type*} (J : E → EReal) : Set E :=
  {x | J x ≠ ⊤ ∧ ∀ y, J x ≤ J y}

/-- Membership characterization for `Papers.arxiv_2609_19343.erealArgmin`. -/
@[simp, grind =]
theorem mem_erealArgmin_iff {E : Type*} {J : E → EReal} {x : E} :
    x ∈ erealArgmin J ↔ J x ≠ ⊤ ∧ ∀ y, J x ≤ J y := Iff.rfl

/-- Definitional unfolding of `Papers.arxiv_2609_19343.erealArgmin`. -/
theorem erealArgmin_def {E : Type*} (J : E → EReal) :
    erealArgmin J = {x | J x ≠ ⊤ ∧ ∀ y, J x ≤ J y} := by
  ext x; exact mem_erealArgmin_iff

private lemma erealArgmin_subset_biconjugate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {J : E → EReal} (hbot : ∀ x, J x ≠ ⊥) :
    erealArgmin J ⊆
      erealArgmin
        (TauCeti.fenchelConjugate (innerₗ E)
          (TauCeti.fenchelConjugate (innerₗ E) J)) := by
  intro x₀ hx₀
  rcases hx₀ with ⟨hx₀_top, hx₀_min⟩
  set J2 := TauCeti.fenchelConjugate (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) J)
  have hle : J2 ≤ J := by
    have h := TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ E) J
    rwa [flip_innerₗ] at h
  obtain ⟨c, hc⟩ : ∃ c : ℝ, (c : EReal) = J x₀ :=
    ⟨(J x₀).toReal, EReal.coe_toReal hx₀_top (hbot x₀)⟩
  have hminor : ∀ x : E, (((innerₗ E) x (0 : E) + c : ℝ) : EReal) ≤ J x := by
    intro x
    rw [innerₗ_apply_apply, inner_zero_right, zero_add, hc]
    exact hx₀_min x
  have hJ2_ge : ∀ x : E, J x₀ ≤ J2 x := by
    intro x
    have h := TauCeti.coe_add_le_fenchelConjugate_flip_fenchelConjugate (innerₗ E) hminor x
    rw [flip_innerₗ, innerₗ_apply_apply, inner_zero_right, zero_add, hc] at h
    exact h
  have hx₀_eq : J2 x₀ = J x₀ := le_antisymm (hle x₀) (hJ2_ge x₀)
  refine ⟨hx₀_eq ▸ hx₀_top, fun y ↦ ?_⟩
  rw [hx₀_eq]
  exact hJ2_ge y

private lemma isClosed_erealArgmin_of_lowerSemicontinuous {E : Type*} [TopologicalSpace E]
    {g : E → EReal} (hg : LowerSemicontinuous g) : IsClosed (erealArgmin g) := by
  by_cases hempty : (erealArgmin g).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hempty
    have heq : erealArgmin g = g ⁻¹' Set.Iic (g x₀) := by
      ext x; simp only [mem_erealArgmin_iff, Set.mem_preimage, Set.mem_Iic]
      refine ⟨fun h ↦ h.2 x₀, fun hx ↦
        ⟨ne_top_of_le_ne_top hx₀.1 hx, fun y ↦ hx.trans (hx₀.2 y)⟩⟩
    rw [heq]; exact (lowerSemicontinuous_iff_isClosed_preimage.mp hg) (g x₀)
  · rw [Set.not_nonempty_iff_eq_empty.mp hempty]; exact isClosed_empty

private lemma convex_erealArgmin_of_convex_epigraph {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {g : E → EReal} (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ (erealArgmin g) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx_top, hx_min⟩
  rcases hy with ⟨hy_top, hy_min⟩
  rcases eq_or_ne (g x) ⊥ with hx_bot | hx_bot
  · have heq : g (a • x + b • y) = ⊥ := by
      have hmin_y : g y = ⊥ := le_bot_iff.mp ((hy_min x).trans_eq hx_bot)
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · obtain rfl : b = 1 := by linarith
        rw [zero_smul, one_smul, zero_add]
        exact hmin_y
      · have hbound : ∀ r : ℝ, g (a • x + b • y) ≤ (r : EReal) := fun r ↦ by
          let r₁ : ℝ := r / a
          have hp : g x ≤ (r₁ : EReal) := by rw [hx_bot]; exact bot_le
          have hq : g y ≤ ((0 : ℝ) : EReal) := by rw [hmin_y]; exact bot_le
          have hcomb := hg (x := (x, r₁)) (y := (y, (0 : ℝ))) hp hq ha hb hab
          have hr_eq : a • r₁ + b • (0 : ℝ) = r := by
            rw [smul_eq_mul, smul_eq_mul, mul_zero, add_zero, mul_div_cancel₀ _ ha_pos.ne']
          simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, hr_eq] using hcomb
        by_contra hnb
        rcases eq_or_ne (g (a • x + b • y)) ⊤ with ht | ht
        · have h0 := hbound 0; rw [ht, top_le_iff] at h0; exact EReal.coe_ne_top 0 h0
        · obtain ⟨t, ht'⟩ := (⟨(g (a • x + b • y)).toReal, EReal.coe_toReal ht hnb⟩ :
              ∃ t : ℝ, (t : EReal) = g (a • x + b • y))
          have hlt := hbound (t - 1); rw [← ht', EReal.coe_le_coe_iff] at hlt; linarith
    refine ⟨heq ▸ bot_ne_top, fun z ↦ heq ▸ bot_le⟩
  · have hy_bot : g y ≠ ⊥ := fun hb_bot ↦ hx_bot (le_bot_iff.mp ((hx_min y).trans_eq hb_bot))
    have hxy_eq : g x = g y := le_antisymm (hx_min y) (hy_min x)
    set r : ℝ := (g x).toReal
    have hgx : g x = (r : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
    have hgy : g y = (r : EReal) := hxy_eq.symm.trans hgx
    have hcomb := hg (x := (x, r)) (y := (y, r))
      (by simp [hgx]) (by simp [hgy]) ha hb hab
    have hr_comb : a * r + b * r = r := by linear_combination r * hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hr_comb] at hcomb
    have hnt : g (a • x + b • y) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r) hcomb
    exact ⟨hnt, fun z ↦ hcomb.trans (hgx ▸ hx_min z)⟩

/-- **Minimizer inclusion under biconjugation** (`\label{s:intro}`, lines 94–95):
for any extended-real function $J : E \to \overline{\mathbb{R}}$ on a real normed inner product
space never taking $-\infty$, the closed convex hull of its minimizers is contained in the
minimizer set of its biconjugate $J^{\star\star}$. -/
theorem closure_convexHull_erealArgmin_subset_biconjugate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {J : E → EReal} (hbot : ∀ x, J x ≠ ⊥) :
    closure (convexHull ℝ (erealArgmin J)) ⊆
      erealArgmin
        (TauCeti.fenchelConjugate (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) J)) := by
  set J2 := TauCeti.fenchelConjugate (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) J)
  have hcl : IsClosed (erealArgmin J2) :=
    isClosed_erealArgmin_of_lowerSemicontinuous
      (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _)
  have hconv : Convex ℝ (erealArgmin J2) :=
    convex_erealArgmin_of_convex_epigraph (TauCeti.convex_epigraph_fenchelConjugate _ _)
  exact closure_minimal (convexHull_min (erealArgmin_subset_biconjugate hbot) hconv) hcl

end ArgminBiconjugate

/-! ### 3. Section 2 Preliminaries: Domain, Properness, PLQ Functions, and Prop. 10.21 -/

section PLQPrelims

/-- The effective domain $\{x \in E \mid f(x) < +\infty\}$ of an extended-real function. -/
def effectiveDom {E : Type*} (f : E → EReal) : Set E :=
  {x | f x < ⊤}

/-- Membership characterization for `Papers.arxiv_2609_19343.effectiveDom`. -/
@[simp, grind =]
theorem mem_effectiveDom_iff {E : Type*} {f : E → EReal} {x : E} :
    x ∈ effectiveDom f ↔ f x < ⊤ := Iff.rfl

/-- Definitional unfolding of `Papers.arxiv_2609_19343.effectiveDom`. -/
theorem effectiveDom_def {E : Type*} (f : E → EReal) :
    effectiveDom f = {x | f x < ⊤} := by
  ext x; exact mem_effectiveDom_iff

/-- Equivalence between `effectiveDom f` and `{x | f x ≠ ⊤}`. -/
theorem effectiveDom_eq_setOf_ne_top {E : Type*} (f : E → EReal) :
    effectiveDom f = {x | f x ≠ ⊤} := by
  ext x; simp only [mem_effectiveDom_iff, Set.mem_ofPred_eq, lt_top_iff_ne_top]

/-- Characterization of `TauCeti.IsProper` in terms of `effectiveDom`. -/
theorem isProper_iff_nonempty_effectiveDom {E : Type*} {f : E → EReal} :
    TauCeti.IsProper f ↔ (∀ x, f x ≠ ⊥) ∧ (effectiveDom f).Nonempty := by
  simp only [TauCeti.isProper_iff, mem_effectiveDom_iff, lt_top_iff_ne_top, Set.Nonempty]

/-- Every proper extended-real function (`TauCeti.IsProper`) has nonempty effective domain. -/
theorem nonempty_effectiveDom_of_isProper {E : Type*} {f : E → EReal} (hf : TauCeti.IsProper f) :
    (effectiveDom f).Nonempty :=
  (isProper_iff_nonempty_effectiveDom.mp hf).2

/-- Quadratic-affine function $\frac{1}{2} \langle x, Q x \rangle + \langle q, x \rangle + \kappa$
on $\mathbb{R}^n$. -/
@[expose]
noncomputable def quadAffineFun {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n)) (κ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ x (Q x) + inner ℝ q x + κ

/-- Definitional unfolding of `Papers.arxiv_2609_19343.quadAffineFun`. -/
theorem quadAffineFun_def {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n)) (κ : ℝ) :
    quadAffineFun Q q κ =
      fun x ↦ (1 / 2 : ℝ) * inner ℝ x (Q x) + inner ℝ q x + κ := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2609_19343.quadAffineFun`. -/
@[simp, grind =]
theorem quadAffineFun_apply {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n)) (κ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadAffineFun Q q κ x = (1 / 2 : ℝ) * inner ℝ x (Q x) + inner ℝ q x + κ := rfl

/-- Every `quadAffineFun` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_quadAffineFun {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n)) (κ : ℝ) :
    Continuous (quadAffineFun Q q κ) := by
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * inner ℝ x (Q x)) :=
    continuous_const.mul (continuous_id.inner Q.continuous)
  have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ q x) :=
    continuous_const.inner continuous_id
  exact (h1.add h2).add continuous_const

/-- Piecewise linear-quadratic (PLQ) function on `EuclideanSpace ℝ (Fin n)`
(Rockafellar–Wets Definition 10.20, Section 2 line 131): `f` restricts to a symmetric
quadratic-affine function `quadAffineFun (Q i) (q i) (κ i)` on each closed convex polyhedron
`R i` (forcing overlap agreement) and equals $+\infty$ outside $\bigcup_i R_i$. -/
def IsPLQ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  ∃ (m : ℕ) (R : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (Q : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (q : Fin m → EuclideanSpace ℝ (Fin n)) (κ : Fin m → ℝ),
    (∀ i, TauCeti.IsConvexPolyhedron (R i)) ∧
    (∀ i, IsSelfAdjoint (Q i)) ∧
    (∀ i, ∀ x ∈ R i, f x = (quadAffineFun (Q i) (q i) (κ i) x : EReal)) ∧
    (∀ x, (∀ i, x ∉ R i) → f x = ⊤)

/-- Logical characterization of `Papers.arxiv_2609_19343.IsPLQ`. -/
theorem isPLQ_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal} :
    IsPLQ f ↔ ∃ (m : ℕ) (R : Fin m → Set (EuclideanSpace ℝ (Fin n)))
      (Q : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (q : Fin m → EuclideanSpace ℝ (Fin n)) (κ : Fin m → ℝ),
      (∀ i, TauCeti.IsConvexPolyhedron (R i)) ∧
      (∀ i, IsSelfAdjoint (Q i)) ∧
      (∀ i, ∀ x ∈ R i, f x = (quadAffineFun (Q i) (q i) (κ i) x : EReal)) ∧
      (∀ x, (∀ i, x ∉ R i) → f x = ⊤) :=
  Iff.rfl

private lemma iInf_add_charIndicator_eq_of_mem_of_eqOn {n m : ℕ}
    {R : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {u : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hagree : ∀ i j, Set.EqOn (u i) (u j) (R i ∩ R j))
    {i : Fin m} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ R i) :
    (⨅ j, ((u j x : EReal) + charIndicator (R j) x)) = (u i x : EReal) := by
  refine le_antisymm ?_ (le_iInf fun j ↦ ?_)
  · exact (iInf_le _ i).trans_eq (by rw [charIndicator_of_mem hx, add_zero])
  · by_cases hxj : x ∈ R j
    · rw [charIndicator_of_mem hxj, add_zero, EReal.coe_le_coe_iff]
      exact (hagree i j ⟨hx, hxj⟩).le
    · rw [charIndicator_of_notMem hxj, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-- A finite infimum of quadratic-affine pieces over closed convex polyhedra `R i` that agree on
all pairwise overlaps `R i ∩ R j` defines a PLQ function. -/
theorem isPLQ_of_iInf_of_eqOn {n m : ℕ}
    {R : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {Q : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {q : Fin m → EuclideanSpace ℝ (Fin n)} {κ : Fin m → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hR : ∀ i, TauCeti.IsConvexPolyhedron (R i))
    (hQ : ∀ i, IsSelfAdjoint (Q i))
    (hagree : ∀ i j, Set.EqOn (quadAffineFun (Q i) (q i) (κ i))
      (quadAffineFun (Q j) (q j) (κ j)) (R i ∩ R j))
    (hf : ∀ x, f x = ⨅ i, ((quadAffineFun (Q i) (q i) (κ i) x : EReal) + charIndicator (R i) x)) :
    IsPLQ f := by
  refine ⟨m, R, Q, q, κ, hR, hQ, fun i x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hf x]; exact iInf_add_charIndicator_eq_of_mem_of_eqOn hagree hx
  · rw [hf x]; exact eq_top_iff.mpr (le_iInf fun i ↦ by
      rw [charIndicator_of_notMem (hx i), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)])

/-- Overlap agreement of quadratic pieces for any PLQ function. -/
theorem IsPLQ.eqOn {n m : ℕ}
    {R : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {Q : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {q : Fin m → EuclideanSpace ℝ (Fin n)} {κ : Fin m → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hpiece : ∀ i, ∀ x ∈ R i, f x = (quadAffineFun (Q i) (q i) (κ i) x : EReal)) (i j : Fin m) :
    Set.EqOn (quadAffineFun (Q i) (q i) (κ i)) (quadAffineFun (Q j) (q j) (κ j)) (R i ∩ R j) :=
  fun x hx ↦ EReal.coe_eq_coe_iff.mp ((hpiece i x hx.1).symm.trans (hpiece j x hx.2))

/-- Infimum representation of any PLQ function together with overlap agreement. -/
theorem IsPLQ.eq_iInf {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsPLQ f) :
    ∃ (m : ℕ) (R : Fin m → Set (EuclideanSpace ℝ (Fin n)))
      (Q : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (q : Fin m → EuclideanSpace ℝ (Fin n)) (κ : Fin m → ℝ),
      (∀ i, TauCeti.IsConvexPolyhedron (R i)) ∧
      (∀ i, IsSelfAdjoint (Q i)) ∧
      (∀ i j, Set.EqOn (quadAffineFun (Q i) (q i) (κ i))
        (quadAffineFun (Q j) (q j) (κ j)) (R i ∩ R j)) ∧
      ∀ x, f x = ⨅ i, ((quadAffineFun (Q i) (q i) (κ i) x : EReal) + charIndicator (R i) x) := by
  classical
  obtain ⟨m, R, Q, q, κ, hR, hQ, hpiece, hout⟩ := hf
  have hagree := IsPLQ.eqOn hpiece
  refine ⟨m, R, Q, q, κ, hR, hQ, hagree, fun x ↦ ?_⟩
  by_cases hx : ∃ i, x ∈ R i
  · obtain ⟨i, hi⟩ := hx
    rw [hpiece i x hi, iInf_add_charIndicator_eq_of_mem_of_eqOn hagree hi]
  · push Not at hx
    rw [hout x hx]
    exact (eq_top_iff.mpr (le_iInf fun i ↦ by
      rw [charIndicator_of_notMem (hx i), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)])).symm

/-- A PLQ function never takes the value $-\infty$. -/
theorem IsPLQ.ne_bot {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsPLQ f) (x : EuclideanSpace ℝ (Fin n)) : f x ≠ ⊥ := by
  classical
  obtain ⟨m, R, Q, q, κ, -, -, hpiece, hout⟩ := hf
  by_cases hx : ∃ i, x ∈ R i
  · obtain ⟨i, hi⟩ := hx; rw [hpiece i x hi]; exact EReal.coe_ne_bot _
  · push Not at hx; rw [hout x hx]; exact top_ne_bot

/-- The effective domain of a PLQ function equals the union of its polyhedral pieces. -/
theorem IsPLQ.effectiveDom_eq_iUnion {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {m : ℕ} {R : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {Q : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {q : Fin m → EuclideanSpace ℝ (Fin n)} {κ : Fin m → ℝ}
    (hpiece : ∀ i, ∀ x ∈ R i, f x = (quadAffineFun (Q i) (q i) (κ i) x : EReal))
    (hout : ∀ x, (∀ i, x ∉ R i) → f x = ⊤) :
    effectiveDom f = ⋃ i, R i := by
  classical
  ext x; rw [mem_effectiveDom_iff, Set.mem_iUnion]
  constructor
  · intro hlt; by_contra hnot; push Not at hnot; exact hlt.ne (hout x hnot)
  · rintro ⟨i, hi⟩; rw [hpiece i x hi]; exact EReal.coe_lt_top _

/-- The effective domain of a PLQ function is closed (Rockafellar–Wets Prop. 10.21, line 132). -/
theorem IsPLQ.isClosed_effectiveDom {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsPLQ f) : IsClosed (effectiveDom f) := by
  obtain ⟨m, R, Q, q, κ, hR, -, hpiece, hout⟩ := hf
  rw [IsPLQ.effectiveDom_eq_iUnion hpiece hout]
  exact isClosed_iUnion_of_finite fun i ↦ (hR i).isClosed

private lemma lowerSemicontinuous_iInf_fin {α : Type*} [TopologicalSpace α] {m : ℕ}
    (g : Fin m → α → EReal) (hg : ∀ i, LowerSemicontinuous (g i)) :
    LowerSemicontinuous (fun x ↦ ⨅ i, g i x) := by
  induction m with
  | zero =>
    simpa only [iInf_of_empty] using
      (continuous_const : Continuous (fun _ : α ↦ (⊤ : EReal))).lowerSemicontinuous
  | succ k ih =>
    have hfun : (fun x ↦ ⨅ i : Fin (k + 1), g i x) =
        fun x ↦ min (g 0 x) (⨅ i : Fin k, g i.succ x) := by
      ext x
      refine le_antisymm (le_min (iInf_le _ 0) (le_iInf fun i ↦ iInf_le _ i.succ)) ?_
      exact le_iInf (Fin.cases (min_le_left _ _) fun j ↦ (min_le_right _ _).trans (iInf_le _ j))
    rw [hfun]; exact (hg 0).inf (ih (fun i ↦ g i.succ) fun i ↦ hg i.succ)

/-- Every PLQ function is lower semicontinuous (Rockafellar–Wets Prop. 10.21, line 132). -/
theorem IsPLQ.lowerSemicontinuous {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsPLQ f) : LowerSemicontinuous f := by
  obtain ⟨m, R, Q, q, κ, hR, -, -, hfx⟩ := hf.eq_iInf
  have hfun : f = fun x ↦ ⨅ i : Fin m,
      ((quadAffineFun (Q i) (q i) (κ i) x : EReal) + charIndicator (R i) x) := funext hfx
  rw [hfun]
  refine lowerSemicontinuous_iInf_fin _ fun i ↦ ?_
  have hcont : LowerSemicontinuous (fun x ↦ (quadAffineFun (Q i) (q i) (κ i) x : EReal)) :=
    (continuous_coe_real_ereal.comp
      (continuous_quadAffineFun (Q i) (q i) (κ i))).lowerSemicontinuous
  have hind : LowerSemicontinuous (charIndicator (R i)) :=
    lowerSemicontinuous_charIndicator_iff.mpr (hR i).isClosed
  exact hcont.add' hind fun x ↦
    EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))

/-- **Continuity relative to the domain** (Rockafellar–Wets Prop. 10.21, line 132):
if `f` is given on closed polyhedra `R i` by continuous real functions `u i` agreeing on all
overlaps `R i ∩ R j`, then `fun x ↦ (f x).toReal` is continuous on `⋃ i, R i`. -/
theorem continuousOn_iUnion_of_isConvexPolyhedron_of_eqOn {n m : ℕ}
    {R : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {u : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hR : ∀ i, TauCeti.IsConvexPolyhedron (R i))
    (hu : ∀ i, ContinuousOn (u i) (R i))
    (hagree : ∀ i j, Set.EqOn (u i) (u j) (R i ∩ R j))
    (hf : ∀ x, f x = ⨅ i, ((u i x : EReal) + charIndicator (R i) x)) :
    ContinuousOn (fun x ↦ (f x).toReal) (⋃ i, R i) := by
  classical
  have hfloc : LocallyFinite R := locallyFinite_of_finite R
  refine hfloc.continuousOn_iUnion (fun i ↦ (hR i).isClosed) fun i ↦ ?_
  refine (hu i).congr fun x hx ↦ ?_
  rw [hf x, iInf_add_charIndicator_eq_of_mem_of_eqOn hagree hx, EReal.toReal_coe]

/-- Every PLQ function is continuous relative to its effective domain
(Rockafellar–Wets Prop. 10.21, line 132). -/
theorem IsPLQ.continuousOn_effectiveDom {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsPLQ f) : ContinuousOn (fun x ↦ (f x).toReal) (effectiveDom f) := by
  obtain ⟨m, R, Q, q, κ, hR, -, hagree, hfx⟩ := hf.eq_iInf
  have hdom : effectiveDom f = ⋃ i : Fin m, R i := by
    ext x; rw [mem_effectiveDom_iff, Set.mem_iUnion, hfx x]
    constructor
    · intro hlt; by_contra hnot; push Not at hnot
      exact hlt.ne (eq_top_iff.mpr (le_iInf fun i ↦ by
        rw [charIndicator_of_notMem (hnot i), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]))
    · rintro ⟨i, hi⟩
      rw [iInf_add_charIndicator_eq_of_mem_of_eqOn hagree hi]
      exact EReal.coe_lt_top _
  rw [hdom]
  exact continuousOn_iUnion_of_isConvexPolyhedron_of_eqOn hR
    (fun i ↦ (continuous_quadAffineFun (Q i) (q i) (κ i)).continuousOn) hagree hfx

end PLQPrelims

/-! ### 4. Polyhedral & Parabolic Subdivisions and Parabolic Functions (`\eqref{eq:qp}`) -/

section SubdivisionsAndParabolas

/-- A hyperplane in `EuclideanSpace ℝ (Fin d)`: $\{x \mid \langle \alpha, x \rangle - \beta = 0\}$
with normal vector $\alpha \ne 0$ (line 140). -/
def IsHyperplane {d : ℕ} (H : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (α : EuclideanSpace ℝ (Fin d)) (β : ℝ), α ≠ 0 ∧ H = {x | inner ℝ α x - β = 0}

/-- Logical characterization of `Papers.arxiv_2609_19343.IsHyperplane`. -/
theorem isHyperplane_iff {d : ℕ} {H : Set (EuclideanSpace ℝ (Fin d))} :
    IsHyperplane H ↔ ∃ (α : EuclideanSpace ℝ (Fin d)) (β : ℝ),
      α ≠ 0 ∧ H = {x | inner ℝ α x - β = 0} := Iff.rfl

/-- A closed halfspace in `EuclideanSpace ℝ (Fin d)`:
$\{x \mid \langle \alpha, x \rangle - \beta \le 0\}$ with $\alpha \ne 0$
(line 140; the $\ge 0$ case reduces by negating $(\alpha, \beta)$). -/
def IsClosedHalfspace {d : ℕ} (H : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (α : EuclideanSpace ℝ (Fin d)) (β : ℝ), α ≠ 0 ∧ H = {x | inner ℝ α x - β ≤ 0}

/-- Logical characterization of `Papers.arxiv_2609_19343.IsClosedHalfspace`. -/
theorem isClosedHalfspace_iff {d : ℕ} {H : Set (EuclideanSpace ℝ (Fin d))} :
    IsClosedHalfspace H ↔ ∃ (α : EuclideanSpace ℝ (Fin d)) (β : ℝ),
      α ≠ 0 ∧ H = {x | inner ℝ α x - β ≤ 0} := Iff.rfl

/-- Every hyperplane is a convex polyhedron. -/
theorem IsHyperplane.isConvexPolyhedron {d : ℕ} {H : Set (EuclideanSpace ℝ (Fin d))}
    (hH : IsHyperplane H) : TauCeti.IsConvexPolyhedron H := by
  obtain ⟨α, β, -, rfl⟩ := hH
  let g : Bool → (EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ) := fun b ↦
    if b then (innerSL ℝ α).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ β
    else ContinuousAffineMap.const ℝ _ β - (innerSL ℝ α).toContinuousAffineMap
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext x
  simp only [Set.mem_ofPred_eq, Bool.forall_bool, g]
  have heq1 : (((innerSL ℝ α).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) β) x ≤ 0) ↔
      inner ℝ α x - β ≤ 0 := by simp
  have heq2 : ((ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) β -
      (innerSL ℝ α).toContinuousAffineMap) x ≤ 0) ↔
      β - inner ℝ α x ≤ 0 := by simp
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact heq2.mpr (by linarith)
    · simp only [↓reduceIte]; exact heq1.mpr (by linarith)
  · rintro ⟨h2, h1⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    simp only [↓reduceIte] at h1
    have h1' := heq1.mp h1
    have h2' := heq2.mp h2
    linarith

/-- Every closed halfspace is a convex polyhedron. -/
theorem IsClosedHalfspace.isConvexPolyhedron {d : ℕ} {H : Set (EuclideanSpace ℝ (Fin d))}
    (hH : IsClosedHalfspace H) : TauCeti.IsConvexPolyhedron H := by
  obtain ⟨α, β, -, rfl⟩ := hH
  let g : EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ :=
    (innerSL ℝ α).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ β
  convert TauCeti.isConvexPolyhedron_setOf_le g using 1
  ext x
  simp [g]

/-- A finitely generated polyhedral cone in `EuclideanSpace ℝ (Fin d)` (lines 146–147). -/
def IsPolyhedralConeSet {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ D : Finset (EuclideanSpace ℝ (Fin d)),
    S = (PointedCone.hull ℝ (D : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))

/-- Logical characterization of `Papers.arxiv_2609_19343.IsPolyhedralConeSet`. -/
theorem isPolyhedralConeSet_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsPolyhedralConeSet S ↔
      ∃ D : Finset (EuclideanSpace ℝ (Fin d)),
        S = (PointedCone.hull ℝ (D : Set (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d))) :=
  Iff.rfl

/-- A segment edge in $\mathbb{R}^2$ (lines 160–162): convex hull $\delta_1 u + \delta_2 v$ with
$u \ne v$, $\delta_1, \delta_2 \ge 0$, $\delta_1 + \delta_2 = 1$. -/
def IsSegmentEdge (E : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ u v : EuclideanSpace ℝ (Fin 2), u ≠ v ∧
    E = {x | ∃ δ₁ δ₂ : ℝ, 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ δ₁ + δ₂ = 1 ∧ x = δ₁ • u + δ₂ • v}

/-- Logical characterization of `Papers.arxiv_2609_19343.IsSegmentEdge`. -/
theorem isSegmentEdge_iff {E : Set (EuclideanSpace ℝ (Fin 2))} :
    IsSegmentEdge E ↔ ∃ u v : EuclideanSpace ℝ (Fin 2), u ≠ v ∧
      E = {x | ∃ δ₁ δ₂ : ℝ, 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ δ₁ + δ₂ = 1 ∧ x = δ₁ • u + δ₂ • v} := Iff.rfl

/-- A ray edge in $\mathbb{R}^2$ (lines 160–162): $\delta_1 u + \delta_2 v$ with $u \ne v$,
$\delta_1 \ge 0$, $\delta_2 \in \mathbb{R}$, $\delta_1 + \delta_2 = 1$. -/
def IsRayEdge (E : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ u v : EuclideanSpace ℝ (Fin 2), u ≠ v ∧
    E = {x | ∃ δ₁ δ₂ : ℝ, 0 ≤ δ₁ ∧ δ₁ + δ₂ = 1 ∧ x = δ₁ • u + δ₂ • v}

/-- Logical characterization of `Papers.arxiv_2609_19343.IsRayEdge`. -/
theorem isRayEdge_iff {E : Set (EuclideanSpace ℝ (Fin 2))} :
    IsRayEdge E ↔ ∃ u v : EuclideanSpace ℝ (Fin 2), u ≠ v ∧
      E = {x | ∃ δ₁ δ₂ : ℝ, 0 ≤ δ₁ ∧ δ₁ + δ₂ = 1 ∧ x = δ₁ • u + δ₂ • v} := Iff.rfl

/-- A line edge in $\mathbb{R}^2$ (lines 160–162): $\delta_1 u + \delta_2 v$ with $u \ne v$,
$\delta_1, \delta_2 \in \mathbb{R}$, $\delta_1 + \delta_2 = 1$. -/
def IsLineEdge (E : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ u v : EuclideanSpace ℝ (Fin 2), u ≠ v ∧
    E = {x | ∃ δ₁ δ₂ : ℝ, δ₁ + δ₂ = 1 ∧ x = δ₁ • u + δ₂ • v}

/-- Logical characterization of `Papers.arxiv_2609_19343.IsLineEdge`. -/
theorem isLineEdge_iff {E : Set (EuclideanSpace ℝ (Fin 2))} :
    IsLineEdge E ↔ ∃ u v : EuclideanSpace ℝ (Fin 2), u ≠ v ∧
      E = {x | ∃ δ₁ δ₂ : ℝ, δ₁ + δ₂ = 1 ∧ x = δ₁ • u + δ₂ • v} := Iff.rfl

/-- A one-dimensional linear edge in $\mathbb{R}^2$ (lines 160–162): a segment, ray, or line. -/
def IsLinearEdge (E : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsSegmentEdge E ∨ IsRayEdge E ∨ IsLineEdge E

/-- Logical characterization of `Papers.arxiv_2609_19343.IsLinearEdge`. -/
@[simp, grind =]
theorem isLinearEdge_iff {E : Set (EuclideanSpace ℝ (Fin 2))} :
    IsLinearEdge E ↔ IsSegmentEdge E ∨ IsRayEdge E ∨ IsLineEdge E := Iff.rfl

/-- Every linear edge in $\mathbb{R}^2$ is contained in a hyperplane (a line in $\mathbb{R}^2$). -/
theorem IsLinearEdge.exists_isHyperplane_superset {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : IsLinearEdge E) :
    ∃ H : Set (EuclideanSpace ℝ (Fin 2)), IsHyperplane H ∧ E ⊆ H := by
  have haff : ∀ u v : EuclideanSpace ℝ (Fin 2), u ≠ v →
      ∃ H : Set (EuclideanSpace ℝ (Fin 2)), IsHyperplane H ∧
        {x : EuclideanSpace ℝ (Fin 2) | ∃ δ₁ δ₂ : ℝ, δ₁ + δ₂ = 1 ∧ x = δ₁ • u + δ₂ • v} ⊆ H := by
    intro u v huv
    let α : EuclideanSpace ℝ (Fin 2) := vec2 (v 1 - u 1) (u 0 - v 0)
    have hα : α ≠ 0 := by
      intro h0
      have h00 : α 0 = 0 := by rw [h0]; rfl
      have h01 : α 1 = 0 := by rw [h0]; rfl
      simp only [α, vec2_zero, vec2_one] at h00 h01
      exact huv (ext_vec2 (by linarith) (by linarith))
    let β : ℝ := inner ℝ α u
    refine ⟨{x | inner ℝ α x - β = 0}, ⟨α, β, hα, rfl⟩, ?_⟩
    rintro x ⟨δ₁, δ₂, hsum, rfl⟩
    simp only [Set.mem_ofPred_eq, sub_eq_zero, β]
    rw [inner_vec2, inner_vec2]
    have hα0 : α 0 = v 1 - u 1 := by simp [α]
    have hα1 : α 1 = u 0 - v 0 := by simp [α]
    have hc0 : (δ₁ • u + δ₂ • v) 0 = δ₁ * u 0 + δ₂ * v 0 := rfl
    have hc1 : (δ₁ • u + δ₂ • v) 1 = δ₁ * u 1 + δ₂ * v 1 := rfl
    rw [hα0, hα1, hc0, hc1]
    have hδ : δ₁ = 1 - δ₂ := by linarith
    rw [hδ]
    ring
  rcases hE with ⟨u, v, huv, rfl⟩ | ⟨u, v, huv, rfl⟩ | ⟨u, v, huv, rfl⟩
  · obtain ⟨H, hH, hsub⟩ := haff u v huv
    exact ⟨H, hH, fun x ⟨δ₁, δ₂, _, _, hsum, hx⟩ ↦ hsub ⟨δ₁, δ₂, hsum, hx⟩⟩
  · obtain ⟨H, hH, hsub⟩ := haff u v huv
    exact ⟨H, hH, fun x ⟨δ₁, δ₂, _, hsum, hx⟩ ↦ hsub ⟨δ₁, δ₂, hsum, hx⟩⟩
  · exact haff u v huv

/-- A polyhedral subdivision of a convex set $R \subseteq \mathbb{R}^2$ (Patrinos–Sarimveis,
Section 2 lines 165–168): $R = \bigcup_i P_i$ with each $P_i$ a convex polyhedron and every
pairwise intersection $P_j \cap P_k$ ($j \ne k$) empty, a common vertex, or a common linear edge
that is an extreme face of both $P_j$ and $P_k$. -/
def IsPolyhedralSubdivision {m : ℕ} (P : Fin m → Set (EuclideanSpace ℝ (Fin 2)))
    (R : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Convex ℝ R ∧ R = (⋃ i, P i) ∧ (∀ i, TauCeti.IsConvexPolyhedron (P i)) ∧
    ∀ j k, j ≠ k → P j ∩ P k = ∅ ∨
      (∃ v ∈ extremePoints ℝ (P j) ∩ extremePoints ℝ (P k), P j ∩ P k = {v}) ∨
      (IsLinearEdge (P j ∩ P k) ∧ IsExtreme ℝ (P j) (P j ∩ P k) ∧ IsExtreme ℝ (P k) (P j ∩ P k))

/-- Logical characterization of `Papers.arxiv_2609_19343.IsPolyhedralSubdivision`. -/
theorem isPolyhedralSubdivision_iff {m : ℕ} {P : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
    {R : Set (EuclideanSpace ℝ (Fin 2))} :
    IsPolyhedralSubdivision P R ↔ Convex ℝ R ∧ R = (⋃ i, P i) ∧
      (∀ i, TauCeti.IsConvexPolyhedron (P i)) ∧
      ∀ j k, j ≠ k → P j ∩ P k = ∅ ∨
        (∃ v ∈ extremePoints ℝ (P j) ∩ extremePoints ℝ (P k), P j ∩ P k = {v}) ∨
        (IsLinearEdge (P j ∩ P k) ∧
          IsExtreme ℝ (P j) (P j ∩ P k) ∧ IsExtreme ℝ (P k) (P j ∩ P k)) := Iff.rfl

/-- General planar quadratic polynomial
$a x_0^2 + b x_0 x_1 + c x_1^2 + d x_0 + e x_1 + f_0$ on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def planarQuad (a b c d e f₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a * (x 0) ^ 2 + b * (x 0) * (x 1) + c * (x 1) ^ 2 + d * (x 0) + e * (x 1) + f₀

/-- Definitional unfolding of `Papers.arxiv_2609_19343.planarQuad`. -/
theorem planarQuad_def (a b c d e f₀ : ℝ) :
    planarQuad a b c d e f₀ =
      fun x ↦ a * (x 0) ^ 2 + b * (x 0) * (x 1) + c * (x 1) ^ 2 + d * (x 0) + e * (x 1) + f₀ :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2609_19343.planarQuad`. -/
@[simp, grind =]
theorem planarQuad_apply (a b c d e f₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuad a b c d e f₀ x =
      a * (x 0) ^ 2 + b * (x 0) * (x 1) + c * (x 1) ^ 2 + d * (x 0) + e * (x 1) + f₀ := rfl

/-- Continuity of `planarQuad a b c d e f₀`. -/
theorem continuous_planarQuad (a b c d e f₀ : ℝ) :
    Continuous (planarQuad a b c d e f₀) := by
  have h0 := continuous_eval_zero
  have h1 := continuous_eval_one
  have heq : planarQuad a b c d e f₀ = fun x ↦
      a * (x 0) ^ 2 + b * (x 0) * (x 1) + c * (x 1) ^ 2 + d * (x 0) + e * (x 1) + f₀ := rfl
  rw [heq]
  exact (((((continuous_const.mul (h0.pow 2)).add
    ((continuous_const.mul h0).mul h1)).add
    (continuous_const.mul (h1.pow 2))).add
    (continuous_const.mul h0)).add
    (continuous_const.mul h1)).add continuous_const

/-- Gradient of `planarQuad a b c d e f₀` at `x`:
$\nabla q(x) = (2 a x_0 + b x_1 + d,\; b x_0 + 2 c x_1 + e)$. -/
theorem hasGradientAt_planarQuad (a b c d e f₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (planarQuad a b c d e f₀)
      (vec2 (2 * a * x 0 + b * x 1 + d) (b * x 0 + 2 * c * x 1 + e)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) p1 x := p1.hasFDerivAt
  have h0sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * y 0)
      (x 0 • p0 + x 0 • p0) x := hp0.mul hp0
  have h1sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 * y 1)
      (x 1 • p1 + x 1 • p1) x := hp1.mul hp1
  have h01 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * y 1)
      (x 0 • p1 + x 1 • p0) x := hp0.mul hp1
  have ha0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * (y 0 * y 0))
      (a • (x 0 • p0 + x 0 • p0)) x :=
    (hasFDerivAt_const a x).mul h0sq |>.congr_fderiv (by ext v; simp)
  have hb01 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ b * (y 0 * y 1))
      (b • (x 0 • p1 + x 1 • p0)) x :=
    (hasFDerivAt_const b x).mul h01 |>.congr_fderiv (by ext v; simp)
  have hc1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * (y 1 * y 1))
      (c • (x 1 • p1 + x 1 • p1)) x :=
    (hasFDerivAt_const c x).mul h1sq |>.congr_fderiv (by ext v; simp)
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ d * y 0) (d • p0) x :=
    (hasFDerivAt_const d x).mul hp0 |>.congr_fderiv (by ext v; simp)
  have he1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ e * y 1) (e • p1) x :=
    (hasFDerivAt_const e x).mul hp1 |>.congr_fderiv (by ext v; simp)
  have hf0 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ f₀)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x := hasFDerivAt_const f₀ x
  have hsum := ((((ha0.add hb01).add hc1).add hd0).add he1).add hf0
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp only [Pi.add_apply, planarQuad_apply]; ring
  · ext v
    simp only [InnerProductSpace.toDual_apply_apply, inner_vec2, vec2_zero, vec2_one]
    have hadd : ∀ (f g : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ), (f + g) v = f v + g v := fun _ _ ↦ rfl
    have hsmul : ∀ (r : ℝ) (f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ), (r • f) v = r * f v :=
      fun _ _ ↦ rfl
    have hzero : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v = 0 := rfl
    have hp0v : p0 v = v 0 := rfl; have hp1v : p1 v = v 1 := rfl
    simp only [hadd, hsmul, hzero, hp0v, hp1v]; ring

/-- A parabola in $\mathbb{R}^2$ (Section 2, lines 173–176): zero locus of a non-identically-zero
planar quadratic with zero discriminant $b^2 - 4 a c = 0$ (including lines and the empty set,
excluding $\mathbb{R}^2$). -/
def IsParabola (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ a b c d e f₀ : ℝ,
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f₀ ≠ 0) ∧
    b ^ 2 - 4 * a * c = 0 ∧
    S = {x | planarQuad a b c d e f₀ x = 0}

/-- Logical characterization of `Papers.arxiv_2609_19343.IsParabola`. -/
theorem isParabola_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    IsParabola S ↔ ∃ a b c d e f₀ : ℝ,
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f₀ ≠ 0) ∧
      b ^ 2 - 4 * a * c = 0 ∧
      S = {x | planarQuad a b c d e f₀ x = 0} := Iff.rfl

/-- Every hyperplane (line) in $\mathbb{R}^2$ is a parabola (line 176). -/
theorem IsHyperplane.isParabola {H : Set (EuclideanSpace ℝ (Fin 2))} (hH : IsHyperplane H) :
    IsParabola H := by
  obtain ⟨α, β, hα, rfl⟩ := hH
  have hne : α 0 ≠ 0 ∨ α 1 ≠ 0 := by
    by_contra h0; push Not at h0; exact hα (ext_vec2 h0.1 h0.2)
  refine ⟨0, 0, 0, α 0, α 1, -β, ?_, by ring, ?_⟩
  · rcases hne with h0 | h1
    · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  · ext x; simp only [Set.mem_ofPred_eq, planarQuad_apply, inner_vec2]; ring_nf

/-- The empty set is a parabola in $\mathbb{R}^2$ (line 176). -/
theorem isParabola_empty : IsParabola (∅ : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨0, 0, 0, 0, 0, 1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr one_ne_zero)))), by ring, ?_⟩
  ext x; simp

/-- The whole plane `Set.univ` is not a parabola (line 176). -/
theorem not_isParabola_univ : ¬ IsParabola (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := by
  rintro ⟨a, b, c, d, e, f₀, hne, -, huniv⟩
  have heval : ∀ x₀ x₁ : ℝ, planarQuad a b c d e f₀ (vec2 x₀ x₁) = 0 := fun x₀ x₁ ↦ by
    have hmem : vec2 x₀ x₁ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := Set.mem_univ _
    rw [huniv] at hmem; exact hmem
  have h00 := heval 0 0; have h10 := heval 1 0; have hn10 := heval (-1) 0
  have h01 := heval 0 1; have h0n1 := heval 0 (-1); have h11 := heval 1 1
  simp only [planarQuad_apply, vec2_zero, vec2_one] at h00 h10 hn10 h01 h0n1 h11
  have hf0 : f₀ = 0 := by linarith
  have ha0 : a = 0 := by linarith
  have hd0 : d = 0 := by linarith
  have hc0 : c = 0 := by linarith
  have he0 : e = 0 := by linarith
  have hb0 : b = 0 := by linarith
  rcases hne with h | h | h | h | h | h <;> contradiction

/-- Every linear edge in $\mathbb{R}^2$ is contained in a parabola. -/
theorem IsLinearEdge.exists_isParabola_superset {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : IsLinearEdge E) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 2)), IsParabola Q ∧ E ⊆ Q :=
  let ⟨H, hH, hsub⟩ := hE.exists_isHyperplane_superset; ⟨H, hH.isParabola, hsub⟩

/-- A parabolic region in $\mathbb{R}^2$ (lines 178–180): the intersection of finitely many
parabolic inequalities `planarQuad (a i) (b i) (c i) (d i) (e i) (f₀ i) x ≤ 0` with nonzero
coefficient tuples and zero discriminants $(b_i)^2 - 4 a_i c_i = 0$. -/
def IsParabolicRegion (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (k : ℕ) (a b c d e f₀ : Fin k → ℝ),
    (∀ i, a i ≠ 0 ∨ b i ≠ 0 ∨ c i ≠ 0 ∨ d i ≠ 0 ∨ e i ≠ 0 ∨ f₀ i ≠ 0) ∧
    (∀ i, (b i) ^ 2 - 4 * (a i) * (c i) = 0) ∧
    S = {x | ∀ i, planarQuad (a i) (b i) (c i) (d i) (e i) (f₀ i) x ≤ 0}

/-- Logical characterization of `Papers.arxiv_2609_19343.IsParabolicRegion`. -/
theorem isParabolicRegion_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    IsParabolicRegion S ↔ ∃ (k : ℕ) (a b c d e f₀ : Fin k → ℝ),
      (∀ i, a i ≠ 0 ∨ b i ≠ 0 ∨ c i ≠ 0 ∨ d i ≠ 0 ∨ e i ≠ 0 ∨ f₀ i ≠ 0) ∧
      (∀ i, (b i) ^ 2 - 4 * (a i) * (c i) = 0) ∧
      S = {x | ∀ i, planarQuad (a i) (b i) (c i) (d i) (e i) (f₀ i) x ≤ 0} := Iff.rfl

/-- Every parabolic region is closed in $\mathbb{R}^2$. -/
theorem IsParabolicRegion.isClosed {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsParabolicRegion S) :
    IsClosed S := by
  obtain ⟨k, a, b, c, d, e, f₀, -, -, rfl⟩ := hS
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_planarQuad _ _ _ _ _ _) continuous_const

/-- Every convex polyhedron in $\mathbb{R}^2$ is a parabolic region (line 181). -/
theorem isParabolicRegion_of_isConvexPolyhedron
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : TauCeti.IsConvexPolyhedron S) :
    IsParabolicRegion S := by
  classical
  obtain ⟨k, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hS
  let m : ℕ := k + 1
  let d' : Fin m → ℝ := Fin.cases 0 (fun j ↦ (g j).contLinear (vec2 1 0))
  let e' : Fin m → ℝ := Fin.cases 0 (fun j ↦ (g j).contLinear (vec2 0 1))
  let f' : Fin m → ℝ := Fin.cases (-1) (fun j ↦
    if (g j).contLinear (vec2 1 0) = 0 ∧ (g j).contLinear (vec2 0 1) = 0 ∧ g j 0 = 0
    then -1 else g j 0)
  have hval : ∀ (j : Fin k) (x : EuclideanSpace ℝ (Fin 2)),
      g j x = (g j).contLinear (vec2 1 0) * x 0 + (g j).contLinear (vec2 0 1) * x 1 + g j 0 := by
    intro j x
    have hx : x = x 0 • vec2 1 0 + x 1 • vec2 0 1 :=
      ext_vec2 (by simp) (by simp)
    have hlin := (g j).contLinear_apply_vsub x 0
    rw [vsub_eq_sub, sub_zero, vsub_eq_sub, eq_sub_iff_add_eq] at hlin
    rw [← hlin]
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  refine ⟨m, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, d', e', f', fun i ↦ ?_, fun _ ↦ by ring, ?_⟩
  · refine Fin.cases (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [f'])))))) (fun j ↦ ?_) i
    by_cases hj : (g j).contLinear (vec2 1 0) = 0 ∧ (g j).contLinear (vec2 0 1) = 0 ∧ g j 0 = 0
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
      dsimp only [f', Fin.cases_succ]; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hj).elim]; norm_num
    · rw [not_and_or, not_and_or] at hj
      rcases hj with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
        have hnot : ¬ ((g j).contLinear (vec2 1 0) = 0 ∧
            (g j).contLinear (vec2 0 1) = 0 ∧ g j 0 = 0) := fun ha ↦ h ha.2.2
        dsimp only [f', Fin.cases_succ]; rw [ite_eq_right_iff.mpr fun hc ↦ (hnot hc).elim]; exact h
  · ext x
    simp only [Set.mem_ofPred_eq, planarQuad_apply, zero_mul, zero_add]
    rw [Fin.forall_fin_succ]
    refine ⟨fun h ↦ ⟨by simp [d', e', f'], fun j ↦ ?_⟩, fun ⟨_, h⟩ j ↦ ?_⟩
    · specialize h j; rw [hval j x] at h; dsimp only [d', e', f', Fin.cases_succ]
      split_ifs with hj
      · have h0 : (g j).contLinear (vec2 1 0) = 0 := hj.1
        have h1 : (g j).contLinear (vec2 0 1) = 0 := hj.2.1
        rw [h0, h1]; norm_num
      · exact h
    · specialize h j; dsimp only [d', e', f', Fin.cases_succ] at h; rw [hval j x]
      split_ifs at h with hj
      · rw [hj.1, hj.2.1, hj.2.2]; norm_num
      · exact h

/-- Benchmark example (line 181): $\{x \in \mathbb{R}^2 \mid x_0^2 \le x_1\}$ is a convex
parabolic region that is not a convex polyhedron. -/
theorem isParabolicRegion_epigraph_sq :
    IsParabolicRegion {x : EuclideanSpace ℝ (Fin 2) | (x 0) ^ 2 ≤ x 1} := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ -1, fun _ ↦ 0,
    fun _ ↦ Or.inl one_ne_zero, fun _ ↦ by ring, ?_⟩
  ext x; simp [planarQuad_apply]

/-- Convexity of $\{x \in \mathbb{R}^2 \mid x_0^2 \le x_1\}$. -/
theorem convex_epigraph_sq :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | (x 0) ^ 2 ≤ x 1} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  change (a * x 0 + b * y 0) ^ 2 ≤ a * x 1 + b * y 1
  have h1 : (a * x 0 + b * y 0) ^ 2 ≤ a * (x 0) ^ 2 + b * (y 0) ^ 2 := by
    have hsq : 0 ≤ a * b * (x 0 - y 0) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith [sq_nonneg (x 0 - y 0), show a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2 =
      a * b * (x 0 - y 0) ^ 2 by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]; ring]
  exact h1.trans (by nlinarith)

/-- Non-polyhedrality of $\{x \in \mathbb{R}^2 \mid x_0^2 \le x_1\}$ (line 181). -/
theorem not_isConvexPolyhedron_epigraph_sq :
    ¬ TauCeti.IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin 2) | (x 0) ^ 2 ≤ x 1} := by
  classical
  intro hpoly
  obtain ⟨n, g, hP⟩ := TauCeti.isConvexPolyhedron_iff.mp hpoly
  have hmem : ∀ t : ℝ, vec2 t (t ^ 2) ∈ {x : EuclideanSpace ℝ (Fin 2) | (x 0) ^ 2 ≤ x 1} :=
    fun t ↦ by simp
  have hmem0 : ∀ i : Fin n, g i (vec2 0 0) ≤ 0 := fun i ↦ by
    have h0 : g i (vec2 0 (0 ^ 2)) ≤ 0 := (hP ▸ hmem 0) i
    simpa using h0
  have hval : ∀ (i : Fin n) (x₀ x₁ : ℝ),
      g i (vec2 x₀ x₁) = (g i).contLinear (vec2 1 0) * x₀ +
        (g i).contLinear (vec2 0 1) * x₁ + g i (vec2 0 0) := fun i x₀ x₁ ↦ by
    have hv := (g i).contLinear_apply_vsub (vec2 x₀ x₁) (vec2 0 0)
    have hx : vec2 x₀ x₁ - vec2 0 0 = x₀ • vec2 1 0 + x₁ • vec2 0 1 := ext_vec2 (by simp) (by simp)
    rw [vsub_eq_sub, vsub_eq_sub, hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hv
    linarith [hv]
  have ha_zero : ∀ i : Fin n, g i (vec2 0 0) = 0 → (g i).contLinear (vec2 1 0) = 0 := by
    intro i hc0
    have hle : ∀ t : ℝ, (g i).contLinear (vec2 1 0) * t +
        (g i).contLinear (vec2 0 1) * t ^ 2 ≤ 0 := fun t ↦ by
      have hi := (hP ▸ hmem t) i
      rw [hval i t (t ^ 2), hc0, add_zero] at hi
      exact hi
    by_contra hne
    let A := (g i).contLinear (vec2 1 0)
    let B := (g i).contLinear (vec2 0 1)
    let t : ℝ := A / (2 * (|B| + 1))
    have hB1 : 0 < |B| + 1 := by positivity
    have ht_eq : A * t = A ^ 2 / (2 * (|B| + 1)) := by dsimp [t]; ring
    have hBt_le : |B * t ^ 2| ≤ A ^ 2 / (4 * (|B| + 1)) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      have ht_sq : t ^ 2 = A ^ 2 / (4 * (|B| + 1) ^ 2) := by dsimp [t]; rw [div_pow]; ring
      rw [ht_sq, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg A, sq_nonneg |B|]
    have hA_pos : 0 < A ^ 2 := sq_pos_iff.mpr hne
    have hgap : A ^ 2 / (4 * (|B| + 1)) < A ^ 2 / (2 * (|B| + 1)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hsum_pos : 0 < A * t + B * t ^ 2 := by have hneg := neg_abs_le (B * t ^ 2); linarith
    linarith [hle t]
  have hevt : ∀ i : Fin n, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), g i (vec2 t 0) ≤ 0 := fun i ↦ by
    rcases (hmem0 i).eq_or_lt with h0 | hlt
    · exact Filter.Eventually.of_forall fun t ↦ by rw [hval i t 0, ha_zero i h0, h0]; norm_num
    · have hcont : Continuous (fun t : ℝ ↦ g i (vec2 t 0)) := by
        have hmap : Continuous (fun t : ℝ ↦ vec2 t 0) := by
          have : (fun t : ℝ ↦ vec2 t 0) = fun t ↦ t • vec2 1 0 :=
            funext fun t ↦ ext_vec2 (by simp) (by simp)
          rw [this]; exact continuous_id.smul continuous_const
        exact (g i).continuous.comp hmap
      exact ((hcont.tendsto 0).eventually (gt_mem_nhds hlt)).mono fun t ht ↦ ht.le
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (Filter.eventually_all.mpr hevt)
  have hmem_t : vec2 (δ / 2) 0 ∈ {x : EuclideanSpace ℝ (Fin 2) | (x 0) ^ 2 ≤ x 1} := by
    rw [hP]; exact hball (δ / 2) (by simp [abs_of_pos hδ, hδ])
  simp only [Set.mem_ofPred_eq, vec2_zero, vec2_one] at hmem_t
  nlinarith [sq_pos_iff.mpr (half_pos hδ).ne']

/-- Benchmark example (line 181): $\{x \in \mathbb{R}^2 \mid x_1 \le x_0^2 \land 1 \le x_1\}$ is a
nonconvex parabolic region. -/
theorem isParabolicRegion_nonconvex_benchmark :
    IsParabolicRegion {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ (x 0) ^ 2 ∧ 1 ≤ x 1} := by
  let a : Fin 2 → ℝ := ![(-1), 0]; let b : Fin 2 → ℝ := ![0, 0]; let c : Fin 2 → ℝ := ![0, 0]
  let d : Fin 2 → ℝ := ![0, 0]; let e : Fin 2 → ℝ := ![1, (-1)]; let f₀ : Fin 2 → ℝ := ![0, 1]
  refine ⟨2, a, b, c, d, e, f₀, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact Or.inl (by norm_num [a])
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by norm_num [f₀])))))
  · fin_cases i <;> simp [a, b, c]
  · ext x
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, planarQuad_apply, a, b, c, d, e, f₀,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Non-convexity of $\{x \in \mathbb{R}^2 \mid x_1 \le x_0^2 \land 1 \le x_1\}$ (line 181). -/
theorem not_convex_nonconvex_benchmark :
    ¬ Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ (x 0) ^ 2 ∧ 1 ≤ x 1} := by
  intro hconv
  have hp : vec2 (-1) 1 ∈ {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ (x 0) ^ 2 ∧ 1 ≤ x 1} := by simp
  have hq : vec2 1 1 ∈ {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ (x 0) ^ 2 ∧ 1 ≤ x 1} := by simp
  have hmid := hconv hp hq (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  simp only [vec2_smul, vec2_add, Set.mem_ofPred_eq, vec2_zero, vec2_one] at hmid
  norm_num at hmid

/-- A parabolic subdivision of a convex set $R \subseteq \mathbb{R}^2$ (lines 183–184):
$R = \bigcup_i P_i$ with each $P_i$ a parabolic region and each intersection $P_j \cap P_k$
($j \ne k$) either empty or contained in a parabola. -/
def IsParabolicSubdivision {m : ℕ} (P : Fin m → Set (EuclideanSpace ℝ (Fin 2)))
    (R : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Convex ℝ R ∧ R = (⋃ i, P i) ∧ (∀ i, IsParabolicRegion (P i)) ∧
    ∀ j k, j ≠ k → P j ∩ P k = ∅ ∨ ∃ Q, IsParabola Q ∧ P j ∩ P k ⊆ Q

/-- Logical characterization of `Papers.arxiv_2609_19343.IsParabolicSubdivision`. -/
theorem isParabolicSubdivision_iff {m : ℕ} {P : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
    {R : Set (EuclideanSpace ℝ (Fin 2))} :
    IsParabolicSubdivision P R ↔ Convex ℝ R ∧ R = (⋃ i, P i) ∧
      (∀ i, IsParabolicRegion (P i)) ∧
      ∀ j k, j ≠ k → P j ∩ P k = ∅ ∨ ∃ Q, IsParabola Q ∧ P j ∩ P k ⊆ Q := Iff.rfl

/-- Every polyhedral subdivision in $\mathbb{R}^2$ is a parabolic subdivision (line 184). -/
theorem IsPolyhedralSubdivision.isParabolicSubdivision {m : ℕ}
    {P : Fin m → Set (EuclideanSpace ℝ (Fin 2))} {R : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPolyhedralSubdivision P R) : IsParabolicSubdivision P R := by
  rcases h with ⟨hconv, hcov, hpoly, hinter⟩
  refine ⟨hconv, hcov, fun i ↦ isParabolicRegion_of_isConvexPolyhedron (hpoly i), fun j k hjk ↦ ?_⟩
  rcases hinter j k hjk with hempty | ⟨v, _, hsing⟩ | ⟨hedge, -, -⟩
  · exact Or.inl hempty
  · refine Or.inr ⟨{x | inner ℝ (vec2 1 0) x - v 0 = 0},
      IsHyperplane.isParabola ⟨vec2 1 0, v 0,
        by intro h0; have h00 := congrArg (fun z ↦ z 0) h0; simp at h00, rfl⟩,
      fun x hx ↦ ?_⟩
    rw [hsing, Set.mem_singleton_iff] at hx
    subst hx
    simp [inner_vec2]
  · exact Or.inr hedge.exists_isParabola_superset

/-- A parabolic function on $\mathbb{R}^2$ (`\eqref{eq:qp}`, lines 190 & 325–328): a planar
quadratic $a x_0^2 + b x_0 x_1 + c x_1^2 + d x_0 + e x_1 + f_0$ with $a > 0$, $c > 0$, and
$b^2 - 4ac = 0$. -/
def IsParabolicFun (g : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ a b c d e f₀ : ℝ, 0 < a ∧ 0 < c ∧ b ^ 2 - 4 * a * c = 0 ∧ g = planarQuad a b c d e f₀

/-- Logical characterization of `Papers.arxiv_2609_19343.IsParabolicFun`. -/
theorem isParabolicFun_iff {g : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsParabolicFun g ↔ ∃ a b c d e f₀ : ℝ,
      0 < a ∧ 0 < c ∧ b ^ 2 - 4 * a * c = 0 ∧ g = planarQuad a b c d e f₀ := Iff.rfl

/-- Any planar quadratic with $a \ge 0$, $c \ge 0$, and $b^2 - 4ac = 0$ is convex on all of
$\mathbb{R}^2$ (line 328). -/
theorem convexOn_univ_planarQuad_of_disc_eq_zero {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hdisc : b ^ 2 - 4 * a * c = 0) (d e f₀ : ℝ) :
    ConvexOn ℝ Set.univ (planarQuad a b c d e f₀) := by
  refine ⟨convex_univ, fun x _ y _ t s ht hs hts ↦ ?_⟩
  simp only [smul_eq_mul, planarQuad_apply]
  change a * (t * x 0 + s * y 0) ^ 2 + b * (t * x 0 + s * y 0) * (t * x 1 + s * y 1) +
    c * (t * x 1 + s * y 1) ^ 2 + d * (t * x 0 + s * y 0) + e * (t * x 1 + s * y 1) + f₀ ≤
    t * (a * (x 0) ^ 2 + b * x 0 * x 1 + c * (x 1) ^ 2 + d * x 0 + e * x 1 + f₀) +
    s * (a * (y 0) ^ 2 + b * y 0 * y 1 + c * (y 1) ^ 2 + d * y 0 + e * y 1 + f₀)
  let dx : ℝ := x 0 - y 0; let dy : ℝ := x 1 - y 1
  have hb2 : b ^ 2 = 4 * a * c := sub_eq_zero.mp hdisc
  have hquad_nonneg : 0 ≤ a * dx ^ 2 + b * dx * dy + c * dy ^ 2 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb0 : b = 0 := sq_eq_zero_iff.mp (by linarith)
      rw [hb0]; exact add_nonneg (by norm_num) (mul_nonneg hc (sq_nonneg dy))
    · have h4a : 0 < 4 * a := by linarith
      have hsq : 4 * a * (a * dx ^ 2 + b * dx * dy + c * dy ^ 2) =
          (2 * a * dx + b * dy) ^ 2 := by
        calc 4 * a * (a * dx ^ 2 + b * dx * dy + c * dy ^ 2)
            = 4 * a ^ 2 * dx ^ 2 + 4 * a * b * dx * dy + (4 * a * c) * dy ^ 2 := by ring
          _ = 4 * a ^ 2 * dx ^ 2 + 4 * a * b * dx * dy + b ^ 2 * dy ^ 2 := by rw [← hb2]
          _ = (2 * a * dx + b * dy) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * a * dx + b * dy)]
  have hdiff : t * (a * (x 0) ^ 2 + b * x 0 * x 1 + c * (x 1) ^ 2 + d * x 0 + e * x 1 + f₀) +
      s * (a * (y 0) ^ 2 + b * y 0 * y 1 + c * (y 1) ^ 2 + d * y 0 + e * y 1 + f₀) -
      (a * (t * x 0 + s * y 0) ^ 2 + b * (t * x 0 + s * y 0) * (t * x 1 + s * y 1) +
        c * (t * x 1 + s * y 1) ^ 2 + d * (t * x 0 + s * y 0) + e * (t * x 1 + s * y 1) + f₀) =
      t * s * (a * dx ^ 2 + b * dx * dy + c * dy ^ 2) := by
    have ht1 : t = 1 - s := by linarith
    dsimp only [dx, dy]; rw [ht1]; ring
  linarith [mul_nonneg (mul_nonneg ht hs) hquad_nonneg]

/-- Every parabolic function is globally convex on $\mathbb{R}^2$ (line 328). -/
theorem IsParabolicFun.convexOn_univ {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : IsParabolicFun g) :
    ConvexOn ℝ Set.univ g := by
  obtain ⟨a, b, c, d, e, f₀, ha, hc, hdisc, rfl⟩ := hg
  exact convexOn_univ_planarQuad_of_disc_eq_zero ha.le hc.le hdisc d e f₀

end SubdivisionsAndParabolas

/-! ### 5. Four-Step Piecewise Conjugate & Biconjugate Decomposition -/

section FourStepDecomposition

/-- **Conjugate of an infimum** (`\label{steps}`, line 195):
$(\inf_i f_i)^\star = \sup_i f_i^\star$ for an arbitrary family
$f_i : E \to \overline{\mathbb{R}}$. -/
theorem fenchelConjugate_iInf {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {ι : Sort*} (f : ι → E → EReal) (y : F) :
    TauCeti.fenchelConjugate B (fun x ↦ ⨅ i, f i x) y =
      ⨆ i, TauCeti.fenchelConjugate B (f i) y := by
  refine le_antisymm ?_ (iSup_le fun i ↦ TauCeti.fenchelConjugate_antitone B
    (fun x ↦ iInf_le (fun j ↦ f j x) i) y)
  refine TauCeti.fenchelConjugate_le B fun x ↦ ?_
  rw [EReal.coe_sub_le_comm, le_iInf_iff]; intro i; rw [EReal.coe_sub_le_comm]
  exact (TauCeti.sub_le_fenchelConjugate B (f i) x y).trans
    (le_iSup (fun j ↦ TauCeti.fenchelConjugate B (f j) y) i)

/-- **Piecewise conjugate invariance under piece biconjugation** (`\label{steps}`,
lines 195–199): $(\inf_i f_i^{\star\star})^\star = \sup_i f_i^\star = (\inf_i f_i)^\star$. -/
theorem fenchelConjugate_iInf_biconjugate {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {ι : Sort*} (f : ι → E → EReal) :
    TauCeti.fenchelConjugate B
        (fun x ↦ ⨅ i, TauCeti.fenchelConjugate B.flip (TauCeti.fenchelConjugate B (f i)) x) =
      TauCeti.fenchelConjugate B (fun x ↦ ⨅ i, f i x) := by
  ext y; rw [fenchelConjugate_iInf, fenchelConjugate_iInf]
  exact iSup_congr fun i ↦
    congrFun (TauCeti.fenchelConjugate_fenchelConjugate_flip_fenchelConjugate B (f i)) y

/-- **Four-step biconjugate decomposition** (`\label{steps}`, lines 196–200):
$(\inf_i f_i)^{\star\star} = (\sup_i f_i^\star)^\star$. -/
theorem biconjugate_iInf_eq_fenchelConjugate_iSup {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {ι : Sort*} (f : ι → E → EReal) :
    TauCeti.fenchelConjugate B.flip (TauCeti.fenchelConjugate B (fun x ↦ ⨅ i, f i x)) =
      TauCeti.fenchelConjugate B.flip (fun y ↦ ⨆ i, TauCeti.fenchelConjugate B (f i) y) := by
  congr 1; ext y; exact fenchelConjugate_iInf B f y

/-- **Piecewise convex envelope biconjugation identity** (`\label{steps}`, lines 196–200):
$(\inf_i f_i^{\star\star})^{\star\star} = (\sup_i f_i^\star)^\star = (\inf_i f_i)^{\star\star}$. -/
theorem biconjugate_iInf_biconjugate {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {ι : Sort*} (f : ι → E → EReal) :
    TauCeti.fenchelConjugate B.flip
        (TauCeti.fenchelConjugate B
          (fun x ↦ ⨅ i, TauCeti.fenchelConjugate B.flip (TauCeti.fenchelConjugate B (f i)) x)) =
      TauCeti.fenchelConjugate B.flip (TauCeti.fenchelConjugate B (fun x ↦ ⨅ i, f i x)) := by
  rw [fenchelConjugate_iInf_biconjugate]

/-- Adding an affine function $x \mapsto \langle b, x \rangle + c$ to $f$ shifts its
Legendre–Fenchel conjugate by subtracting $c$ and translating $s \mapsto s - b$. -/
theorem fenchelConjugate_add_affine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (b : E) (c : ℝ) (s : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ f x + ((inner ℝ b x + c : ℝ) : EReal)) s =
      TauCeti.fenchelConjugate (innerₗ E) f (s - b) - (c : EReal) := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply, ← EReal.iSup_sub_coe]
  refine iSup_congr fun x ↦ ?_
  have hinner : inner ℝ x (s - b) = inner ℝ x s - inner ℝ b x := by
    rw [inner_sub_right, real_inner_comm b x]
  simp only [innerₗ_apply_apply]; rw [hinner]
  induction f x with
  | bot => simp only [EReal.bot_add]; rw [EReal.coe_sub_bot, EReal.coe_sub_bot, EReal.top_sub_coe]
  | top => simp
  | coe r => simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring

/-- Adding an affine functional $x \mapsto \ell x + c$ commutes with taking the convex envelope
on any convex set `P` (line 212). -/
theorem isConvexEnvelopeOn_add_affine_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {f g : E → ℝ} (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) :
    Convex.IsConvexEnvelopeOn P (fun x ↦ f x + (ℓ x + c)) (fun x ↦ g x + (ℓ x + c)) ↔
      Convex.IsConvexEnvelopeOn P f g := by
  have hstep : ∀ {f₀ g₀ : E → ℝ} (ℓ₀ : E →ₗ[ℝ] ℝ) (c₀ : ℝ),
      Convex.IsConvexEnvelopeOn P f₀ g₀ →
      Convex.IsConvexEnvelopeOn P (fun x ↦ f₀ x + (ℓ₀ x + c₀)) (fun x ↦ g₀ x + (ℓ₀ x + c₀)) := by
    intro f₀ g₀ ℓ₀ c₀ ⟨⟨hg_conv, hg_le⟩, hmax⟩
    have haff : ConvexOn ℝ P (fun x ↦ ℓ₀ x + c₀) :=
      ((ℓ₀.convexOn hg_conv.1).add_const c₀).congr (fun _ _ ↦ rfl)
    have haff_neg : ConvexOn ℝ P (fun x ↦ -(ℓ₀ x + c₀)) := by
      refine ((-ℓ₀).convexOn hg_conv.1).add_const (-c₀) |>.congr fun x _ ↦ ?_
      change -ℓ₀ x + -c₀ = -(ℓ₀ x + c₀); ring
    refine ⟨⟨hg_conv.add haff, fun x hx ↦ by linarith [hg_le x hx]⟩, fun h hh x hx ↦ ?_⟩
    have hshifted : Convex.IsConvexMinorantOn P f₀ (fun y ↦ h y + -(ℓ₀ y + c₀)) :=
      ⟨hh.1.add haff_neg, fun y hy ↦ by linarith [hh.2 y hy]⟩
    linarith [hmax _ hshifted x hx]
  refine ⟨fun h ↦ ?_, hstep ℓ c⟩
  exact (hstep (-ℓ) (-c) h).congr (fun x _ ↦ by simp; ring) (fun x _ ↦ by simp; ring)

/-- **2D indefinite quadratic basis transformation** (line 213):
for any $a, b, c \in \mathbb{R}$ with $b^2 - 4ac > 0$, there is a continuous linear equivalence
$L : \mathbb{R}^2 \simeq_L \mathbb{R}^2$ with $a x_0^2 + b x_0 x_1 + c x_1^2 = (L x)_0 (L x)_1$. -/
theorem exists_continuousLinearEquiv_planarQuad_eq_mul {a b c : ℝ} (hdisc : 0 < b ^ 2 - 4 * a * c) :
    ∃ L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ x, planarQuad a b c 0 0 0 x = (L x) 0 * (L x) 1 := by
  let Δ : ℝ := Real.sqrt (b ^ 2 - 4 * a * c)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hdisc
  have hΔ_sq : Δ ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hdisc.le
  by_cases ha : a = 0
  · subst ha
    have hb2 : 0 < b ^ 2 := by simpa using hdisc
    have hb : b ≠ 0 := sq_pos_iff.mp hb2
    by_cases hc : c = 0
    · subst hc
      let L0 : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toFun := fun x ↦ vec2 (b * x 0) (x 1)
          invFun := fun y ↦ vec2 (y 0 / b) (y 1)
          left_inv := fun x ↦ ext_vec2 (by simp [hb]) (by simp)
          right_inv := fun y ↦ ext_vec2 (by simp; field_simp) (by simp)
          map_add' := fun x y ↦ ext_vec2 (by simp; ring) (by simp)
          map_smul' := fun r x ↦ ext_vec2 (by simp; ring) (by simp) }
      refine ⟨L0.toContinuousLinearEquiv, fun x ↦ ?_⟩
      change 0 * (x 0) ^ 2 + b * x 0 * x 1 + 0 * (x 1) ^ 2 + 0 * x 0 + 0 * x 1 + 0 =
        (L0 x) 0 * (L0 x) 1
      change 0 * (x 0) ^ 2 + b * x 0 * x 1 + 0 * (x 1) ^ 2 + 0 * x 0 + 0 * x 1 + 0 =
        (b * x 0) * (x 1)
      ring
    · let L1 : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toFun := fun x ↦ vec2 (x 1) (b * x 0 + c * x 1)
          invFun := fun y ↦ vec2 ((y 1 - c * y 0) / b) (y 0)
          left_inv := fun x ↦ ext_vec2 (by simp only [vec2_zero, vec2_one]; field_simp; ring)
            (by simp)
          right_inv := fun y ↦ ext_vec2 (by simp)
            (by simp only [vec2_zero, vec2_one]; field_simp; ring)
          map_add' := fun x y ↦ ext_vec2 (by simp) (by simp; ring)
          map_smul' := fun r x ↦ ext_vec2 (by simp) (by simp; ring) }
      refine ⟨L1.toContinuousLinearEquiv, fun x ↦ ?_⟩
      change 0 * (x 0) ^ 2 + b * x 0 * x 1 + c * (x 1) ^ 2 + 0 * x 0 + 0 * x 1 + 0 =
        (L1 x) 0 * (L1 x) 1
      have h0 : (L1 x) 0 = x 1 := rfl; have h1 : (L1 x) 1 = b * x 0 + c * x 1 := rfl
      rw [h0, h1]; ring
  · let u₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (2 * a * x 0 + (b - Δ) * x 1) / (2 * a)
    let u₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (2 * a * x 0 + (b + Δ) * x 1) / 2
    let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun x ↦ vec2 (u₁ x) (u₂ x)
        invFun := fun y ↦ vec2 ((2 * a * (b + Δ) * y 0 - 2 * (b - Δ) * y 1) / (4 * a * Δ))
          ((2 * y 1 - 2 * a * y 0) / (2 * Δ))
        left_inv := fun x ↦ by
          apply ext_vec2 <;> simp only [vec2_zero, vec2_one, u₁, u₂] <;>
            field_simp [ha, hΔ_pos.ne'] <;> ring
        right_inv := fun y ↦ by
          apply ext_vec2 <;> simp only [vec2_zero, vec2_one, u₁, u₂] <;>
            field_simp [ha, hΔ_pos.ne'] <;> ring
        map_add' := fun x y ↦ ext_vec2
          (by simp only [vec2_add, vec2_zero, u₁]; change _ = u₁ x + u₁ y; dsimp [u₁]; ring)
          (by simp only [vec2_add, vec2_one, u₂]; change _ = u₂ x + u₂ y; dsimp [u₂]; ring)
        map_smul' := fun r x ↦ ext_vec2
          (by simp only [vec2_smul, vec2_zero, u₁]; change _ = r * u₁ x; dsimp [u₁]; ring)
          (by simp only [vec2_smul, vec2_one, u₂]; change _ = r * u₂ x; dsimp [u₂]; ring) }
    refine ⟨L.toContinuousLinearEquiv, fun x ↦ ?_⟩
    change a * (x 0) ^ 2 + b * x 0 * x 1 + c * (x 1) ^ 2 + 0 * x 0 + 0 * x 1 + 0 = u₁ x * u₂ x
    dsimp [u₁, u₂]; field_simp [ha]
    have hmain : 4 * a * (a * (x 0) ^ 2 + b * x 0 * x 1 + c * (x 1) ^ 2) =
        (2 * a * x 0 + (b - Δ) * x 1) * (2 * a * x 0 + (b + Δ) * x 1) := by
      calc 4 * a * (a * (x 0) ^ 2 + b * x 0 * x 1 + c * (x 1) ^ 2)
          = 4 * a ^ 2 * (x 0) ^ 2 + 4 * a * b * x 0 * x 1 + (4 * a * c) * (x 1) ^ 2 := by ring
        _ = 4 * a ^ 2 * (x 0) ^ 2 + 4 * a * b * x 0 * x 1 + (b ^ 2 - Δ ^ 2) * (x 1) ^ 2 := by
            rw [hΔ_sq]; ring
        _ = (2 * a * x 0 + (b - Δ) * x 1) * (2 * a * x 0 + (b + Δ) * x 1) := by ring
    linarith [hmain]

end FourStepDecomposition

/-! ### 6. Section 3 Conjugate Piece Classification -/

section ConjugatePieceTypes

/-- An affine (linear + constant) function on $\mathbb{R}^2$: $d x_0 + e x_1 + f_0$. -/
def IsAffinePlanarFun (g : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ d e f₀ : ℝ, g = planarQuad 0 0 0 d e f₀

/-- Logical characterization of `Papers.arxiv_2609_19343.IsAffinePlanarFun`. -/
theorem isAffinePlanarFun_iff {g : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsAffinePlanarFun g ↔ ∃ d e f₀ : ℝ, g = planarQuad 0 0 0 d e f₀ := Iff.rfl

/-- Type 1 conjugate piece (Section 3, line 245): affine function on a convex polyhedron. -/
def IsConjugatePieceType1 (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsAffinePlanarFun g ∧ TauCeti.IsConvexPolyhedron P

/-- Logical characterization of `Papers.arxiv_2609_19343.IsConjugatePieceType1`. -/
@[simp, grind =]
theorem isConjugatePieceType1_iff {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P : Set (EuclideanSpace ℝ (Fin 2))} :
    IsConjugatePieceType1 g P ↔ IsAffinePlanarFun g ∧ TauCeti.IsConvexPolyhedron P := Iff.rfl

/-- Type 2 conjugate piece (Section 3, line 246): affine function on a convex parabolic region
bounded by two parallel linear edges and the convex side of one parabolic inequality. -/
def IsConjugatePieceType2 (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsAffinePlanarFun g ∧ IsParabolicRegion P ∧ Convex ℝ P ∧
    ∃ (α : EuclideanSpace ℝ (Fin 2)) (β₁ β₂ : ℝ) (a b c d e f₀ : ℝ),
      α ≠ 0 ∧ β₁ ≤ β₂ ∧
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ b ^ 2 - 4 * a * c = 0 ∧
      Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | planarQuad a b c d e f₀ x ≤ 0} ∧
      P = {x | β₁ ≤ inner ℝ α x ∧ inner ℝ α x ≤ β₂ ∧ planarQuad a b c d e f₀ x ≤ 0}

/-- Logical characterization of `Papers.arxiv_2609_19343.IsConjugatePieceType2`. -/
theorem isConjugatePieceType2_iff {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P : Set (EuclideanSpace ℝ (Fin 2))} :
    IsConjugatePieceType2 g P ↔ IsAffinePlanarFun g ∧ IsParabolicRegion P ∧ Convex ℝ P ∧
      ∃ (α : EuclideanSpace ℝ (Fin 2)) (β₁ β₂ : ℝ) (a b c d e f₀ : ℝ),
        α ≠ 0 ∧ β₁ ≤ β₂ ∧
        (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ b ^ 2 - 4 * a * c = 0 ∧
        Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | planarQuad a b c d e f₀ x ≤ 0} ∧
        P = {x | β₁ ≤ inner ℝ α x ∧ inner ℝ α x ≤ β₂ ∧ planarQuad a b c d e f₀ x ≤ 0} :=
  Iff.rfl

/-- Type 3 conjugate piece (Section 3, line 247): parabolic function on the nonconvex parabolic
region between two parallel linear edges and the nonconvex side of a parabolic curve. -/
def IsConjugatePieceType3 (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsParabolicFun g ∧ IsParabolicRegion P ∧
    ∃ (α : EuclideanSpace ℝ (Fin 2)) (β₁ β₂ : ℝ) (a b c d e f₀ : ℝ),
      α ≠ 0 ∧ β₁ ≤ β₂ ∧
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ b ^ 2 - 4 * a * c = 0 ∧
      Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | planarQuad (-a) (-b) (-c) (-d) (-e) (-f₀) x ≤ 0} ∧
      P = {x | β₁ ≤ inner ℝ α x ∧ inner ℝ α x ≤ β₂ ∧ planarQuad a b c d e f₀ x ≤ 0}

/-- Logical characterization of `Papers.arxiv_2609_19343.IsConjugatePieceType3`. -/
theorem isConjugatePieceType3_iff {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P : Set (EuclideanSpace ℝ (Fin 2))} :
    IsConjugatePieceType3 g P ↔ IsParabolicFun g ∧ IsParabolicRegion P ∧
      ∃ (α : EuclideanSpace ℝ (Fin 2)) (β₁ β₂ : ℝ) (a b c d e f₀ : ℝ),
        α ≠ 0 ∧ β₁ ≤ β₂ ∧
        (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ b ^ 2 - 4 * a * c = 0 ∧
        Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | planarQuad (-a) (-b) (-c) (-d) (-e) (-f₀) x ≤ 0} ∧
        P = {x | β₁ ≤ inner ℝ α x ∧ inner ℝ α x ≤ β₂ ∧ planarQuad a b c d e f₀ x ≤ 0} :=
  Iff.rfl

/-- Type 4 conjugate piece (Section 3, line 248): parabolic function on an unbounded convex
polyhedron cut out by two parallel linear bounds (`α ≠ 0`) and one non-parallel transverse
halfspace (`α 0 * γ 1 - α 1 * γ 0 ≠ 0`). -/
def IsConjugatePieceType4 (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsParabolicFun g ∧ TauCeti.IsConvexPolyhedron P ∧
    ∃ (α γ : EuclideanSpace ℝ (Fin 2)) (β₁ β₂ δ : ℝ),
      α ≠ 0 ∧ γ ≠ 0 ∧ α 0 * γ 1 - α 1 * γ 0 ≠ 0 ∧ β₁ ≤ β₂ ∧
      P = {x | β₁ ≤ inner ℝ α x ∧ inner ℝ α x ≤ β₂ ∧ inner ℝ γ x ≤ δ}

/-- Logical characterization of `Papers.arxiv_2609_19343.IsConjugatePieceType4`. -/
theorem isConjugatePieceType4_iff {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P : Set (EuclideanSpace ℝ (Fin 2))} :
    IsConjugatePieceType4 g P ↔ IsParabolicFun g ∧ TauCeti.IsConvexPolyhedron P ∧
      ∃ (α γ : EuclideanSpace ℝ (Fin 2)) (β₁ β₂ δ : ℝ),
        α ≠ 0 ∧ γ ≠ 0 ∧ α 0 * γ 1 - α 1 * γ 0 ≠ 0 ∧ β₁ ≤ β₂ ∧
        P = {x | β₁ ≤ inner ℝ α x ∧ inner ℝ α x ≤ β₂ ∧ inner ℝ γ x ≤ δ} := Iff.rfl

end ConjugatePieceTypes

end Papers.arxiv_2609_19343
