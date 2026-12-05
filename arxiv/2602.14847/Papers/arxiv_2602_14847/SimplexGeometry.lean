module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Grundbacher, Tomasz Kobos,
   "John-type decompositions for affinely-optimal positions of convex bodies", arXiv:2602.14847
   (v1), https://arxiv.org/abs/2602.14847. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Homothetic
public import PaperLib.Geometry.Convex.SmoothBody
public import Papers.arxiv_2602_14847.Defs

import PaperLib.LinearAlgebra.AffineSpace.SimplexChart
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Regular and Maximal-Volume Simplices in Finite-Dimensional Euclidean Spaces

Reusable simplex geometry over canonical `Affine.Simplex` and `Convex.IsSimplex` carriers:
regular unit-sphere simplices and their tight-frame identity, existence and affine equivalence of
arbitrary full-dimensional simplices to a regular unit-sphere simplex, the circumscribed regular
simplex `-(finrank ℝ E) • conv(range u)` and its halfspace/contact characterization, existence of
maximal-volume simplices in convex bodies, and vertex contact characterization for smooth bodies.

## Main declarations

- **Regular unit-sphere simplices**: `IsRegularUnitSimplex`, `isRegularUnitSimplex_def`,
  `isRegularUnitSimplex_iff`, `IsRegularUnitSimplex.sum_eq_zero`,
  `IsRegularUnitSimplex.sum_inner_smul`, `IsRegularUnitSimplex.affineIndependent`,
  `IsRegularUnitSimplex.toSimplex`, `IsRegularUnitSimplex.isSimplex_convexHull`,
  `IsRegularUnitSimplex.eq_sum_div_of_sum_smul_eq_zero`,
  `IsRegularUnitSimplex.eq_of_sum_smul_eq_zero`.
- **Existence & affine equivalence**: `exists_isRegularUnitSimplex`,
  `exists_affineEquiv_convexHull_regularUnitSimplex`.
- **Circumscribed regular simplex**: `regularCircumscribedSimplex_eq_inter_halfspaces`,
  `closedBall_subset_regularCircumscribedSimplex`,
  `regularCircumscribedSimplex_subset_closedBall`, `eq_regularCircumscribedSimplex_of_sandwich`,
  `mem_regularCircumscribedSimplex_contact_inner`,
  `mem_regularCircumscribedSimplex_contact_outer`,
  `isContactPair_regularCircumscribedSimplex_inner`,
  `isContactPair_regularCircumscribedSimplex_outer`.
- **Maximal-volume simplices & smooth contact**: `exists_maximal_volume_isSimplex`,
  `inner_le_one_of_maximal_regularUnitSimplex`, `contactPair_regularUnitSimplex_of_maximal_smooth`.

## Source correspondence

Compiled source (`arXiv:2602.14847v1`):
`John-TypeDecompositionsForAffinely-OptimalPositionsOfConvexBodies.tex`, Section 3 Corollary 2
(L1005–1077) and Section 6 Corollary 1 (`cor:dist`, L2095–2117). Standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_14847

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace

section DefsAndProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A family of `finrank ℝ E + 1` vectors in `E` forms the vertices of a **regular simplex
inscribed in the unit sphere** if every vector has unit norm and any two distinct vectors have
inner product `-1 / finrank ℝ E`. -/
def IsRegularUnitSimplex (u : Fin (Module.finrank ℝ E + 1) → E) : Prop :=
  (∀ i, ‖u i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ = -(1 / (Module.finrank ℝ E : ℝ))

/-- Definitional unfolding of `IsRegularUnitSimplex`. -/
theorem isRegularUnitSimplex_def (u : Fin (Module.finrank ℝ E + 1) → E) :
    IsRegularUnitSimplex u =
      ((∀ i, ‖u i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ = -(1 / (Module.finrank ℝ E : ℝ))) := by
  rfl

/-- Characterization of `IsRegularUnitSimplex`. -/
@[simp]
theorem isRegularUnitSimplex_iff {u : Fin (Module.finrank ℝ E + 1) → E} :
    IsRegularUnitSimplex u ↔
      (∀ i, ‖u i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ = -(1 / (Module.finrank ℝ E : ℝ)) := by
  rfl

/-- Every vertex of a regular unit-sphere simplex has norm `1`. -/
theorem IsRegularUnitSimplex.norm_eq_one {u : Fin (Module.finrank ℝ E + 1) → E}
    (hu : IsRegularUnitSimplex u) (i : Fin (Module.finrank ℝ E + 1)) : ‖u i‖ = 1 := hu.1 i

/-- Every vertex of a regular unit-sphere simplex has self-inner-product `1`. -/
theorem IsRegularUnitSimplex.inner_self {u : Fin (Module.finrank ℝ E + 1) → E}
    (hu : IsRegularUnitSimplex u) (i : Fin (Module.finrank ℝ E + 1)) : ⟪u i, u i⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hu.norm_eq_one i, one_pow]

/-- Distinct vertices of a regular unit-sphere simplex have inner product `-1 / finrank ℝ E`. -/
theorem IsRegularUnitSimplex.inner_ne {u : Fin (Module.finrank ℝ E + 1) → E}
    (hu : IsRegularUnitSimplex u) {i j : Fin (Module.finrank ℝ E + 1)} (hij : i ≠ j) :
    ⟪u i, u j⟫_ℝ = -(1 / (Module.finrank ℝ E : ℝ)) := hu.2 i j hij

end DefsAndProjections

section RegularSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- The vertices of a regular unit-sphere simplex are centered at the origin: their sum is `0`. -/
theorem IsRegularUnitSimplex.sum_eq_zero {u : Fin (Module.finrank ℝ E + 1) → E}
    (hu : IsRegularUnitSimplex u) : ∑ i, u i = 0 := by
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  have hrow (i : Fin (Module.finrank ℝ E + 1)) : ⟪u i, ∑ j, u j⟫_ℝ = 0 := by
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hu.inner_self i,
      Finset.sum_congr rfl fun j hj ↦ hu.inner_ne (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  rw [← @inner_self_eq_zero ℝ, sum_inner]
  exact Finset.sum_eq_zero fun i _ ↦ hrow i

/-- Any linear relation `∑ j, μ j • u j = 0` among the vertices of a regular unit-sphere simplex
forces every coefficient `μ i` to equal `(∑ j, μ j) / (finrank ℝ E + 1)`. -/
theorem IsRegularUnitSimplex.eq_sum_div_of_sum_smul_eq_zero
    {u : Fin (Module.finrank ℝ E + 1) → E} (hu : IsRegularUnitSimplex u)
    {μ : Fin (Module.finrank ℝ E + 1) → ℝ} (hμ : ∑ j, μ j • u j = 0)
    (i : Fin (Module.finrank ℝ E + 1)) :
    μ i = (∑ j, μ j) / ((Module.finrank ℝ E : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  have hn1_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) + 1 := by positivity
  have h0 : ⟪u i, ∑ j, μ j • u j⟫_ℝ = 0 := by rw [hμ, inner_zero_right]
  rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    real_inner_smul_right, hu.inner_self i, mul_one] at h0
  have herase : ∑ j ∈ Finset.univ.erase i, ⟪u i, μ j • u j⟫_ℝ =
      ∑ j ∈ Finset.univ.erase i, μ j * -(1 / (Module.finrank ℝ E : ℝ)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [real_inner_smul_right, hu.inner_ne (Finset.ne_of_mem_erase hj).symm]
  have hsum_erase : ∑ j ∈ Finset.univ.erase i, μ j = (∑ j, μ j) - μ i := by
    have := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ i); linarith
  rw [herase, ← Finset.sum_mul, hsum_erase] at h0
  have hmul : (Module.finrank ℝ E : ℝ) *
      (μ i + ((∑ j, μ j) - μ i) * -(1 / (Module.finrank ℝ E : ℝ))) = 0 := by rw [h0, mul_zero]
  field_simp [hn_pos.ne'] at hmul
  exact eq_div_of_mul_eq hn1_pos.ne' (by linarith)

/-- Any linear relation `∑ j, μ j • u j = 0` among the vertices of a regular unit-sphere simplex
has equal coefficients `μ i = μ j`. -/
theorem IsRegularUnitSimplex.eq_of_sum_smul_eq_zero
    {u : Fin (Module.finrank ℝ E + 1) → E} (hu : IsRegularUnitSimplex u)
    {μ : Fin (Module.finrank ℝ E + 1) → ℝ} (hμ : ∑ j, μ j • u j = 0)
    (i j : Fin (Module.finrank ℝ E + 1)) : μ i = μ j := by
  rw [hu.eq_sum_div_of_sum_smul_eq_zero hμ i, hu.eq_sum_div_of_sum_smul_eq_zero hμ j]

private theorem linearIndependent_succ_sub_zero {u : Fin (Module.finrank ℝ E + 1) → E}
    (hu : IsRegularUnitSimplex u) :
    LinearIndependent ℝ (fun k : Fin (Module.finrank ℝ E) ↦ u k.succ - u 0) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  let μ : Fin (Module.finrank ℝ E + 1) → ℝ := Fin.cases (-∑ k, c k) c
  have hμ_zero : ∑ j, μ j • u j = 0 := by
    rw [Fin.sum_univ_succ]; dsimp only [μ, Fin.cases_zero, Fin.cases_succ]
    rw [neg_smul, Finset.sum_smul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    simpa [smul_sub, sub_eq_add_neg, add_comm] using hc
  have hμ_sum : ∑ j, μ j = 0 := by rw [Fin.sum_univ_succ]; simp [μ]
  intro k; simpa [μ, hμ_sum] using hu.eq_sum_div_of_sum_smul_eq_zero hμ_zero k.succ

/-- The vertices of a regular unit-sphere simplex are affinely independent over `ℝ`. -/
theorem IsRegularUnitSimplex.affineIndependent {u : Fin (Module.finrank ℝ E + 1) → E}
    (hu : IsRegularUnitSimplex u) : AffineIndependent ℝ u :=
  (affineIndependent_iff_linearIndependent_sub_zero u).mpr (linearIndependent_succ_sub_zero hu)

/-- A regular unit-sphere simplex packaged as an `Affine.Simplex` of dimension `finrank ℝ E`. -/
def IsRegularUnitSimplex.toSimplex {u : Fin (Module.finrank ℝ E + 1) → E}
    (hu : IsRegularUnitSimplex u) : Affine.Simplex ℝ E (Module.finrank ℝ E) :=
  ⟨u, hu.affineIndependent⟩

/-- The vertex family of `hu.toSimplex` is `u`. -/
@[simp]
theorem IsRegularUnitSimplex.toSimplex_points {u : Fin (Module.finrank ℝ E + 1) → E}
    (hu : IsRegularUnitSimplex u) : hu.toSimplex.points = u := by rfl

/-- The convex hull of a regular unit-sphere simplex is a full-dimensional simplex. -/
theorem IsRegularUnitSimplex.isSimplex_convexHull {u : Fin (Module.finrank ℝ E + 1) → E}
    (hu : IsRegularUnitSimplex u) : Convex.IsSimplex (convexHull ℝ (Set.range u)) :=
  Convex.isSimplex_iff.mpr ⟨hu.toSimplex, hu.toSimplex.closedSimplex_def.symm⟩

private theorem sum_inner_smul_vertex {u : Fin (Module.finrank ℝ E + 1) → E}
    (hu : IsRegularUnitSimplex u) (i : Fin (Module.finrank ℝ E + 1)) :
    ∑ j, ⟪u i, u j⟫_ℝ • u j =
      (((Module.finrank ℝ E : ℝ) + 1) / (Module.finrank ℝ E : ℝ)) • u i := by
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hu.inner_self i, one_smul]
  have hsum : ∑ j ∈ Finset.univ.erase i, ⟪u i, u j⟫_ℝ • u j =
      ∑ j ∈ Finset.univ.erase i, (-(1 / (Module.finrank ℝ E : ℝ))) • u j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hu.inner_ne (Finset.ne_of_mem_erase hj).symm]
  have herase : ∑ j ∈ Finset.univ.erase i, u j = -u i := by
    have h0 := hu.sum_eq_zero; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
    exact eq_neg_of_add_eq_zero_right h0
  rw [hsum, ← Finset.smul_sum, herase, smul_neg, neg_smul, neg_neg,
    show u i + (1 / (Module.finrank ℝ E : ℝ)) • u i =
      (1 + 1 / (Module.finrank ℝ E : ℝ)) • u i by rw [add_smul, one_smul]]
  congr 1; field_simp [hn_pos.ne']

/-- Tight-frame / Parseval identity for the vertices of a regular unit-sphere simplex: every
`x : E` equals `∑ j, ((finrank ℝ E / (finrank ℝ E + 1)) * ⟪x, u j⟫) • u j`. -/
theorem IsRegularUnitSimplex.sum_inner_smul {u : Fin (Module.finrank ℝ E + 1) → E}
    (hu : IsRegularUnitSimplex u) (x : E) :
    ∑ j, (((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) * ⟪x, u j⟫_ℝ) • u j = x := by
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  have hn1_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) + 1 := by positivity
  have : Nonempty (Fin (Module.finrank ℝ E)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  have hspan_diff := LinearIndependent.span_eq_top_of_card_eq_finrank
    (linearIndependent_succ_sub_zero hu) (Fintype.card_fin _)
  have hspan : Submodule.span ℝ (Set.range u) = ⊤ := by
    rw [eq_top_iff, ← hspan_diff, Submodule.span_le]; rintro _ ⟨k, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨k.succ, rfl⟩)
      (Submodule.subset_span ⟨0, rfl⟩)
  let c₀ : ℝ := (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)
  let P : E →ₗ[ℝ] E :=
    { toFun := fun z ↦ ∑ j, (c₀ * ⟪z, u j⟫_ℝ) • u j
      map_add' := fun z₁ z₂ ↦ by simp_rw [inner_add_left, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r z ↦ by
        simp_rw [real_inner_smul_left, RingHom.id_apply, ← mul_assoc, mul_comm c₀ r,
          mul_assoc, mul_smul, ← Finset.smul_sum] }
  suffices hPid : P = LinearMap.id from LinearMap.congr_fun hPid x
  apply LinearMap.ext_on_range hspan; intro i; change ∑ j, (c₀ * ⟪u i, u j⟫_ℝ) • u j = u i
  calc ∑ j, (c₀ * ⟪u i, u j⟫_ℝ) • u j
      = c₀ • ∑ j, ⟪u i, u j⟫_ℝ • u j := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul]
    _ = c₀ • ((((Module.finrank ℝ E : ℝ) + 1) / (Module.finrank ℝ E : ℝ)) • u i) := by
        rw [sum_inner_smul_vertex hu i]
    _ = u i := by
        rw [smul_smul, show c₀ * (((Module.finrank ℝ E : ℝ) + 1) / (Module.finrank ℝ E : ℝ)) = 1
          by dsimp only [c₀]; field_simp [hn_pos.ne', hn1_pos.ne'], one_smul]

/-! ### Existence and Affine Equivalence of Simplices -/

/-- Every nontrivial finite-dimensional real inner product space admits a regular simplex
inscribed in its unit sphere. -/
theorem exists_isRegularUnitSimplex :
    ∃ u : Fin (Module.finrank ℝ E + 1) → E, IsRegularUnitSimplex u := by
  let n := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let e : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun i ↦ EuclideanSpace.single i 1
  let s : EuclideanSpace ℝ (Fin (n + 1)) := ∑ j : Fin (n + 1), e j
  let m : EuclideanSpace ℝ (Fin (n + 1)) := ((n : ℝ) + 1)⁻¹ • s
  let c : ℝ := Real.sqrt (((n : ℝ) + 1) / n)
  let w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun i ↦ c • (e i - m)
  have he_inner (i j : Fin (n + 1)) : ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single i j
  have hes (i : Fin (n + 1)) : ⟪e i, s⟫_ℝ = 1 := by
    change ⟪e i, ∑ j : Fin (n + 1), e j⟫_ℝ = 1; rw [inner_sum]; simp [he_inner]
  have hss : ⟪s, s⟫_ℝ = (n : ℝ) + 1 := by
    change ⟪∑ i : Fin (n + 1), e i, s⟫_ℝ = (n : ℝ) + 1; rw [sum_inner]; simp [hes]
  have hs_ne : s ≠ 0 := fun hs0 ↦ by rw [hs0, inner_zero_left] at hss; linarith
  have hw_orth (i : Fin (n + 1)) : w i ∈ (ℝ ∙ s)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp only [w, m, real_inner_smul_left, inner_sub_left, hes, hss]
    rw [inv_mul_cancel₀ hn1_pos.ne', sub_self, mul_zero]
  have hw_inner (i j : Fin (n + 1)) :
      ⟪w i, w j⟫_ℝ = (if i = j then (1 : ℝ) else 0) * (((n : ℝ) + 1) / n) - 1 / n := by
    have hc_sq : c * c = ((n : ℝ) + 1) / n := Real.mul_self_sqrt (div_nonneg hn1_pos.le hn_pos.le)
    have hem (k : Fin (n + 1)) : ⟪e k, m⟫_ℝ = ((n : ℝ) + 1)⁻¹ := by
      simp [m, real_inner_smul_right, hes]
    have hme (k : Fin (n + 1)) : ⟪m, e k⟫_ℝ = ((n : ℝ) + 1)⁻¹ := by rw [real_inner_comm, hem]
    have hmm : ⟪m, m⟫_ℝ = ((n : ℝ) + 1)⁻¹ := by
      simp only [m, real_inner_smul_left, real_inner_smul_right, hss]; field_simp [hn1_pos.ne']
    calc ⟪w i, w j⟫_ℝ
        = (c * c) * (⟪e i, e j⟫_ℝ - ((n : ℝ) + 1)⁻¹) := by
          simp only [w, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
          rw [inner_sub_left, inner_sub_right, inner_sub_right, hem, hme, hmm]; ring
      _ = (if i = j then (1 : ℝ) else 0) * (((n : ℝ) + 1) / n) - 1 / n := by
          rw [hc_sq, he_inner]; field_simp [hn_pos.ne', hn1_pos.ne']
  have hdimH : Module.finrank ℝ (ℝ ∙ s)ᗮ = n := by
    have : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
    have : Module.finrank ℝ (ℝ ∙ s) = 1 := finrank_span_singleton hs_ne
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ s); omega
  let φ : (ℝ ∙ s)ᗮ ≃ₗᵢ[ℝ] E :=
    ((stdOrthonormalBasis ℝ (ℝ ∙ s)ᗮ).reindex (finCongr hdimH)).repr.trans
      (stdOrthonormalBasis ℝ E).repr.symm
  refine ⟨fun i ↦ φ ⟨w i, hw_orth i⟩, ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · have h1 : ⟪φ ⟨w i, hw_orth i⟩, φ ⟨w i, hw_orth i⟩⟫_ℝ = 1 := by
      rw [φ.inner_map_map, Submodule.coe_inner, hw_inner i i]
      simp only [↓reduceIte, one_mul]; field_simp [hn_pos.ne']; ring
    have hsq : ‖φ ⟨w i, hw_orth i⟩‖ ^ 2 = 1 := by rwa [← real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (φ ⟨w i, hw_orth i⟩)]
  · rw [φ.inner_map_map, Submodule.coe_inner, hw_inner i j,
      ite_eq_right_iff.mpr fun h ↦ (hij h).elim]; ring

private theorem affineEquiv_symm_image_image {F₁ F₂ : Type*} [AddCommGroup F₁] [Module ℝ F₁]
    [AddCommGroup F₂] [Module ℝ F₂] (e : F₁ ≃ᵃ[ℝ] F₂) (S : Set F₁) :
    (e.symm : F₂ → F₁) '' ((e : F₁ → F₂) '' S) = S := by ext x; simp

omit [Nontrivial E] in
private noncomputable def simplexCoordAffineEquiv
    (s : Affine.Simplex ℝ E (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵃ[ℝ] E :=
  (LinearEquiv.ofBijective s.coordLinear ⟨s.coordLinear_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank finrank_euclideanSpace_fin).mp
      s.coordLinear_injective⟩).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E (s.points 0))

omit [Nontrivial E] in
private theorem image_simplexCoordAffineEquiv_fullSimplex
    (s : Affine.Simplex ℝ E (Module.finrank ℝ E)) :
    (simplexCoordAffineEquiv s : _ → E) '' TauCeti.fullSimplex (Module.finrank ℝ E) =
      s.closedSimplex := by
  rw [show (simplexCoordAffineEquiv s : _ → E) = s.coordMap from funext fun α ↦ by
    rw [Affine.Simplex.coordMap_eq_add_coordLinear]; rfl, s.image_coordMap_fullSimplex]

/-- Every full-dimensional simplex `S ⊆ E` can be mapped by an affine equivalence `e : E ≃ᵃ[ℝ] E`
onto the convex hull of a regular unit-sphere simplex. -/
theorem exists_affineEquiv_convexHull_regularUnitSimplex {S : Set E} (hS : Convex.IsSimplex S) :
    ∃ (e : E ≃ᵃ[ℝ] E) (u : Fin (Module.finrank ℝ E + 1) → E),
      IsRegularUnitSimplex u ∧ (e : E → E) '' S = convexHull ℝ (Set.range u) := by
  obtain ⟨s, rfl⟩ := Convex.isSimplex_iff.mp hS
  obtain ⟨u, hu⟩ := exists_isRegularUnitSimplex (E := E)
  refine ⟨(simplexCoordAffineEquiv s).symm.trans (simplexCoordAffineEquiv hu.toSimplex), u, hu, ?_⟩
  rw [← image_simplexCoordAffineEquiv_fullSimplex s, AffineEquiv.coe_trans, Set.image_comp,
    affineEquiv_symm_image_image, image_simplexCoordAffineEquiv_fullSimplex,
    hu.toSimplex.closedSimplex_def, hu.toSimplex_points]

/-! ### Circumscribed Regular Simplex and Boundary Contacts -/

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem convex_preimage_smul (r : ℝ) {S : Set E} (hS : Convex ℝ S) :
    Convex ℝ {w : E | r • w ∈ S} := fun a ha b hb α β hα hβ hαβ ↦ by
  change r • (α • a + β • b) ∈ S
  rw [smul_add, smul_comm r α, smul_comm r β]
  exact hS ha hb hα hβ hαβ

/-- Halfspace characterization of the regular simplex `-(finrank ℝ E) • conv(range u)`
circumscribed about the unit ball: it is the intersection of `{x | ⟪u i, x⟫ ≤ 1}`. -/
theorem regularCircumscribedSimplex_eq_inter_halfspaces
    {u : Fin (Module.finrank ℝ E + 1) → E} (hu : IsRegularUnitSimplex u) :
    (-(Module.finrank ℝ E : ℝ)) • convexHull ℝ (Set.range u) = {x : E | ∀ i, ⟪u i, x⟫_ℝ ≤ 1} := by
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  have hn1_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) + 1 := by positivity
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩ i
    have hhalf_conv : Convex ℝ {x : E | ⟪u i, x⟫_ℝ ≤ 1} := fun a ha b hb α β hα hβ hαβ ↦ by
      change ⟪u i, α • a + β • b⟫_ℝ ≤ 1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have ha' : ⟪u i, a⟫_ℝ ≤ 1 := ha
      have hb' : ⟪u i, b⟫_ℝ ≤ 1 := hb
      nlinarith
    have hverts : Set.range u ⊆ {w : E | (-(Module.finrank ℝ E : ℝ)) • w ∈
        {x : E | ⟪u i, x⟫_ℝ ≤ 1}} := by
      rintro _ ⟨j, rfl⟩; change ⟪u i, (-(Module.finrank ℝ E : ℝ)) • u j⟫_ℝ ≤ 1
      rw [real_inner_smul_right]
      by_cases hij : i = j
      · subst hij; rw [hu.inner_self i]; linarith
      · rw [hu.inner_ne hij]; field_simp [hn_pos.ne']; linarith
    exact convexHull_min hverts (convex_preimage_smul _ hhalf_conv) hz
  · intro x hx
    let w : Fin (Module.finrank ℝ E + 1) → ℝ :=
      fun i ↦ (1 - ⟪u i, x⟫_ℝ) / ((Module.finrank ℝ E : ℝ) + 1)
    have hw_nonneg (i : Fin (Module.finrank ℝ E + 1)) : 0 ≤ w i :=
      div_nonneg (sub_nonneg.mpr (hx i)) hn1_pos.le
    have hw_sum : ∑ i, w i = 1 := by
      simp only [w, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div]
      rw [← sum_inner, hu.sum_eq_zero, inner_zero_left, zero_div, sub_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one,
        div_self hn1_pos.ne']
    have hz_mem : ∑ i, w i • u i ∈ convexHull ℝ (Set.range u) := by
      rw [← hu.toSimplex_points, ← hu.toSimplex.closedSimplex_def,
        hu.toSimplex.mem_closedSimplex_iff]
      exact ⟨w, hw_nonneg, hw_sum, rfl⟩
    refine ⟨∑ i, w i • u i, hz_mem, ?_⟩
    dsimp only; rw [Finset.smul_sum]
    have hterm (i : Fin (Module.finrank ℝ E + 1)) :
        (-(Module.finrank ℝ E : ℝ)) • (w i • u i) =
          (-(Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) • u i +
            (((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) * ⟪x, u i⟫_ℝ) • u i := by
      rw [smul_smul, ← add_smul, real_inner_comm (u i) x]; congr 1; dsimp only [w]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, hu.sum_eq_zero, smul_zero,
      zero_add, hu.sum_inner_smul x]

/-- The unit Euclidean ball is contained in the circumscribed regular simplex
`-(finrank ℝ E) • conv(range u)`. -/
theorem closedBall_subset_regularCircumscribedSimplex
    {u : Fin (Module.finrank ℝ E + 1) → E} (hu : IsRegularUnitSimplex u) :
    closedBall (0 : E) 1 ⊆ (-(Module.finrank ℝ E : ℝ)) • convexHull ℝ (Set.range u) := by
  rw [regularCircumscribedSimplex_eq_inter_halfspaces hu]; intro x hx i
  calc ⟪u i, x⟫_ℝ ≤ ‖u i‖ * ‖x‖ := real_inner_le_norm (u i) x
    _ = ‖x‖ := by rw [hu.norm_eq_one i, one_mul]
    _ ≤ 1 := mem_closedBall_zero_iff.mp hx

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- The circumscribed regular simplex `-(finrank ℝ E) • conv(range u)` is contained in
`(finrank ℝ E) • closedBall 0 1`. -/
theorem regularCircumscribedSimplex_subset_closedBall
    {u : Fin (Module.finrank ℝ E + 1) → E} (hu : IsRegularUnitSimplex u) :
    (-(Module.finrank ℝ E : ℝ)) • convexHull ℝ (Set.range u) ⊆
      (Module.finrank ℝ E : ℝ) • closedBall (0 : E) 1 := by
  have hsub : convexHull ℝ (Set.range u) ⊆ closedBall (0 : E) 1 :=
    convexHull_min (by rintro _ ⟨i, rfl⟩; rw [mem_closedBall_zero_iff, hu.norm_eq_one i])
      (convex_closedBall 0 1)
  rintro _ ⟨z, hz, rfl⟩; refine ⟨-z, ?_, by simp [smul_neg, neg_smul]⟩
  rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp (hsub hz)

/-- Uniqueness of the circumscribed regular simplex: any convex set `K` containing the vertices
`-(finrank ℝ E) • u i` and satisfying `⟪u i, x⟫ ≤ 1` on `K` equals
`-(finrank ℝ E) • conv(range u)`. -/
theorem eq_regularCircumscribedSimplex_of_sandwich
    {u : Fin (Module.finrank ℝ E + 1) → E} (hu : IsRegularUnitSimplex u)
    {K : Set E} (hK_conv : Convex ℝ K) (hverts : ∀ i, -(Module.finrank ℝ E : ℝ) • u i ∈ K)
    (hhalf : ∀ i, ∀ x ∈ K, ⟪u i, x⟫_ℝ ≤ 1) :
    K = (-(Module.finrank ℝ E : ℝ)) • convexHull ℝ (Set.range u) := by
  apply Subset.antisymm
  · rw [regularCircumscribedSimplex_eq_inter_halfspaces hu]; exact fun x hx i ↦ hhalf i x hx
  · rintro _ ⟨z, hz, rfl⟩
    exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact hverts i) (convex_preimage_smul _ hK_conv) hz

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem notMem_interior_of_unit_inner_le {v : E} (hv : ‖v‖ = 1) {S : Set E}
    (hle : ∀ x ∈ S, ⟪v, x⟫_ℝ ≤ 1) : v ∉ interior S := fun hv_int ↦ by
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior v hv_int
  have h := hle (v + (δ / 2) • v) <| interior_subset <| hδ_sub <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), hv, mul_one]; linarith
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow] at h
  linarith

/-- Each `u i` is a common boundary point of the circumscribed regular simplex
`-(finrank ℝ E) • conv(range u)` and the inscribed unit ball `closedBall 0 1`. -/
theorem mem_regularCircumscribedSimplex_contact_inner
    {u : Fin (Module.finrank ℝ E + 1) → E} (hu : IsRegularUnitSimplex u)
    (i : Fin (Module.finrank ℝ E + 1)) :
    u i ∈ frontier ((-(Module.finrank ℝ E : ℝ)) • convexHull ℝ (Set.range u)) ∩
      frontier (closedBall (0 : E) 1) := by
  have hui_ball : u i ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, hu.norm_eq_one i]
  refine ⟨⟨subset_closure (closedBall_subset_regularCircumscribedSimplex hu hui_ball),
    notMem_interior_of_unit_inner_le (hu.norm_eq_one i) fun x hx ↦ ?_⟩, ?_⟩
  · rw [regularCircumscribedSimplex_eq_inter_halfspaces hu] at hx; exact hx i
  · rw [frontier_closedBall (0 : E) one_ne_zero, mem_sphere_zero_iff_norm]; exact hu.norm_eq_one i

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem smul_unit_closedBall_eq {r : ℝ} (hr : 0 < r) :
    r • closedBall (0 : E) 1 = closedBall (0 : E) r := by
  ext x; simp only [mem_closedBall_zero_iff, mem_smul_set]
  refine ⟨?_, fun hx ↦ ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩⟩
  · rintro ⟨y, hy, rfl⟩; rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hy
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_one₀ hr]; exact hx

/-- Each vertex `-(finrank ℝ E) • u i` is a common boundary point of the circumscribed regular
simplex `-(finrank ℝ E) • conv(range u)` and the outer ball `(finrank ℝ E) • closedBall 0 1`. -/
theorem mem_regularCircumscribedSimplex_contact_outer
    {u : Fin (Module.finrank ℝ E + 1) → E} (hu : IsRegularUnitSimplex u)
    (i : Fin (Module.finrank ℝ E + 1)) :
    -(Module.finrank ℝ E : ℝ) • u i ∈
      frontier ((-(Module.finrank ℝ E : ℝ)) • convexHull ℝ (Set.range u)) ∩
        frontier ((Module.finrank ℝ E : ℝ) • closedBall (0 : E) 1) := by
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  have hv_S : -(Module.finrank ℝ E : ℝ) • u i ∈
      (-(Module.finrank ℝ E : ℝ)) • convexHull ℝ (Set.range u) :=
    ⟨u i, subset_convexHull ℝ _ ⟨i, rfl⟩, rfl⟩
  have hv_fr_ball : -(Module.finrank ℝ E : ℝ) • u i ∈
      frontier ((Module.finrank ℝ E : ℝ) • closedBall (0 : E) 1) := by
    rw [smul_unit_closedBall_eq hn_pos, frontier_closedBall (0 : E) hn_pos.ne',
      mem_sphere_zero_iff_norm, norm_smul, norm_neg, Real.norm_of_nonneg hn_pos.le,
      hu.norm_eq_one i, mul_one]
  exact ⟨⟨subset_closure hv_S, fun hv_int ↦
    hv_fr_ball.2 (interior_mono (regularCircumscribedSimplex_subset_closedBall hu) hv_int)⟩,
    hv_fr_ball⟩

/-- Each `(u i, u i)` is a contact pair of `-(finrank ℝ E) • conv(range u)` and the inscribed
unit ball `closedBall 0 1`. -/
theorem isContactPair_regularCircumscribedSimplex_inner
    {u : Fin (Module.finrank ℝ E + 1) → E} (hu : IsRegularUnitSimplex u)
    (i : Fin (Module.finrank ℝ E + 1)) :
    IsContactPair ((-(Module.finrank ℝ E : ℝ)) • convexHull ℝ (Set.range u))
      (closedBall (0 : E) 1) (u i) (u i) := by
  rw [isContactPair_iff]
  refine ⟨mem_regularCircumscribedSimplex_contact_inner hu i, fun h0 ↦ ?_, fun x hx ↦ ?_⟩
  · have := hu.norm_eq_one i; rw [h0, norm_zero] at this; norm_num at this
  · rw [hu.inner_self i]
    have hmem : x ∈ (-(Module.finrank ℝ E : ℝ)) • convexHull ℝ (Set.range u) :=
      hx.elim id fun hx' ↦ closedBall_subset_regularCircumscribedSimplex hu hx'
    rw [regularCircumscribedSimplex_eq_inter_halfspaces hu] at hmem; exact hmem i

/-- Each `(-(finrank ℝ E) • u i, -u i)` is a contact pair of `-(finrank ℝ E) • conv(range u)`
and the outer ball `(finrank ℝ E) • closedBall 0 1`. -/
theorem isContactPair_regularCircumscribedSimplex_outer
    {u : Fin (Module.finrank ℝ E + 1) → E} (hu : IsRegularUnitSimplex u)
    (i : Fin (Module.finrank ℝ E + 1)) :
    IsContactPair ((-(Module.finrank ℝ E : ℝ)) • convexHull ℝ (Set.range u))
      ((Module.finrank ℝ E : ℝ) • closedBall (0 : E) 1)
      (-(Module.finrank ℝ E : ℝ) • u i) (-u i) := by
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  rw [isContactPair_iff]
  refine ⟨mem_regularCircumscribedSimplex_contact_outer hu i, fun h0 ↦ ?_, fun x hx ↦ ?_⟩
  · have := hu.norm_eq_one i; rw [neg_eq_zero.mp h0, norm_zero] at this; norm_num at this
  · rcases hx.elim (fun hx' ↦ regularCircumscribedSimplex_subset_closedBall hu hx') id with
      ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz; dsimp only
    rw [inner_neg_left, inner_neg_left, real_inner_smul_right, real_inner_smul_right,
      hu.inner_self i, mul_one]
    have hcs : ⟪-u i, z⟫_ℝ ≤ 1 := by
      calc ⟪-u i, z⟫_ℝ ≤ ‖-u i‖ * ‖z‖ := real_inner_le_norm (-u i) z
        _ = ‖z‖ := by rw [norm_neg, hu.norm_eq_one i, one_mul]
        _ ≤ 1 := hz
    rw [inner_neg_left] at hcs; nlinarith

/-! ### Maximal-Volume Simplex and Smooth Contact Characterization -/

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private noncomputable def tupleLinear (p : Fin (Module.finrank ℝ E + 1) → E) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →ₗ[ℝ] E :=
  ∑ k : Fin (Module.finrank ℝ E), (EuclideanSpace.proj k).toLinearMap.smulRight (p k.succ - p 0)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem tupleLinear_apply (p : Fin (Module.finrank ℝ E + 1) → E)
    (α : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    tupleLinear p α = ∑ k : Fin (Module.finrank ℝ E), α k • (p k.succ - p 0) := by
  simp [tupleLinear]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private noncomputable def tupleAffine (p : Fin (Module.finrank ℝ E + 1) → E) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →ᵃ[ℝ] E :=
  (tupleLinear p).toAffineMap + AffineMap.const ℝ _ (p 0)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem tupleAffine_apply (p : Fin (Module.finrank ℝ E + 1) → E)
    (α : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    tupleAffine p α = p 0 + ∑ k : Fin (Module.finrank ℝ E), α k • (p k.succ - p 0) := by
  simp [tupleAffine, tupleLinear, add_comm]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem image_tupleAffine_fullSimplex (p : Fin (Module.finrank ℝ E + 1) → E) :
    (tupleAffine p : _ → E) '' TauCeti.fullSimplex (Module.finrank ℝ E) =
      convexHull ℝ (Set.range p) := by
  rw [← Affine.Simplex.stdEuclideanSimplex_closedSimplex,
    Affine.Simplex.closedSimplex_def, AffineMap.image_convexHull]
  congr 1; ext y; simp only [mem_image, mem_range]
  have hpt (i : Fin (Module.finrank ℝ E + 1)) :
      tupleAffine p ((Affine.Simplex.stdEuclideanSimplex (Module.finrank ℝ E)).points i) = p i := by
    cases i using Fin.cases with
    | zero => simp [Affine.Simplex.stdEuclideanSimplex_points_zero, tupleAffine_apply]
    | succ k =>
      rw [Affine.Simplex.stdEuclideanSimplex_points_succ, tupleAffine_apply]
      have hsum : ∑ j : Fin (Module.finrank ℝ E),
          (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ _) j • (p j.succ - p 0) =
            p k.succ - p 0 := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      rw [hsum, add_sub_cancel]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ ↦ ⟨i, (hpt i).symm.trans h⟩,
    fun ⟨i, h⟩ ↦ ⟨_, ⟨i, rfl⟩, (hpt i).trans h⟩⟩

/-- Every convex body `K ⊆ E` contains a full-dimensional simplex of maximal volume among all
full-dimensional simplices contained in `K`. -/
theorem exists_maximal_volume_isSimplex [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : Convex.IsConvexBody K) :
    ∃ S : Set E, Convex.IsSimplex S ∧ S ⊆ K ∧
      ∀ S' : Set E, Convex.IsSimplex S' → S' ⊆ K →
        MeasureTheory.volume.real S' ≤ MeasureTheory.volume.real S := by
  obtain ⟨u₀, hu₀⟩ := exists_isRegularUnitSimplex (E := E)
  let s₀ := hu₀.toSimplex; let e₀ := simplexCoordAffineEquiv s₀
  let g : (Fin (Module.finrank ℝ E + 1) → E) → (E →ᵃ[ℝ] E) :=
    fun p ↦ (tupleAffine p).comp e₀.symm.toAffineMap
  have hg_linear_apply (p : Fin (Module.finrank ℝ E + 1) → E) (v : E) :
      (g p).linear v = tupleLinear p (e₀.symm.linear v) := by
    change ((tupleAffine p).linear.comp e₀.symm.toAffineMap.linear) v = _
    simp [tupleAffine]
  have hg_image (p : Fin (Module.finrank ℝ E + 1) → E) :
      (g p : E → E) '' s₀.closedSimplex = convexHull ℝ (Set.range p) := by
    rw [← image_simplexCoordAffineEquiv_fullSimplex s₀]; dsimp only [g]
    rw [AffineMap.coe_comp, Set.image_comp, AffineEquiv.coe_toAffineMap,
      affineEquiv_symm_image_image, image_tupleAffine_fullSimplex]
  have hs₀_vol_pos : 0 < volume.real s₀.closedSimplex := by
    have hs₀_simp : Convex.IsSimplex s₀.closedSimplex := Convex.isSimplex_iff.mpr ⟨s₀, rfl⟩
    exact (Convex.isConvexBody_iff.mpr ⟨s₀.convex_closedSimplex, s₀.isCompact_closedSimplex,
      hs₀_simp.nonempty_interior⟩).volumeReal_pos
  have hg_vol (p : Fin (Module.finrank ℝ E + 1) → E) : volume.real (convexHull ℝ (Set.range p)) =
      |LinearMap.det (g p).linear| * volume.real s₀.closedSimplex := by
    rw [← hg_image p]
    have hhaar := Measure.addHaar_image_affineMap (μ := volume) (g p) s₀.closedSimplex
    simp only [Measure.real, hhaar, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  let bE := Module.finBasis ℝ E
  let G : (Fin (Module.finrank ℝ E + 1) → E) →ₗ[ℝ] (E →ₗ[ℝ] E) :=
    { toFun := fun p ↦ (g p).linear
      map_add' := fun p q ↦ by
        ext v; rw [LinearMap.add_apply, hg_linear_apply, hg_linear_apply, hg_linear_apply,
          tupleLinear_apply, tupleLinear_apply, tupleLinear_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Pi.add_apply, Pi.add_apply, ← sub_add_sub_comm, smul_add]
      map_smul' := fun r p ↦ by
        ext v; rw [LinearMap.smul_apply, RingHom.id_apply, hg_linear_apply, hg_linear_apply,
          tupleLinear_apply, tupleLinear_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, smul_comm] }
  have hcont : Continuous (fun p : Fin (Module.finrank ℝ E + 1) → E ↦
      |LinearMap.det (g p).linear|) := by
    simp_rw [fun p ↦ (LinearMap.det_toMatrix bE (g p).linear).symm]
    exact continuous_abs.comp
      (LinearMap.continuous_of_finiteDimensional ((LinearMap.toMatrix bE bE).toLinearMap.comp G)
        |>.matrix_det)
  obtain ⟨x₀, hx₀⟩ := hK.nonempty_interior
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hr₂ : 0 < r / 2 := half_pos hr
  let p₁ : Fin (Module.finrank ℝ E + 1) → E := fun i ↦ x₀ + (r / 2) • u₀ i
  have hp₁_mem : p₁ ∈ Set.pi Set.univ fun _ ↦ K := fun i _ ↦ interior_subset <| hball <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₂.le,
      hu₀.norm_eq_one i, mul_one]; exact half_lt_self hr
  have hp₁_det_pos : 0 < |LinearMap.det (g p₁).linear| := by
    let h_aff : E ≃ᵃ[ℝ] E := (Units.mk0 (r / 2) hr₂.ne' • LinearEquiv.refl ℝ E).toAffineEquiv.trans
      (AffineEquiv.constVAdd ℝ E x₀)
    have hh_img : (h_aff : E → E) '' s₀.closedSimplex = convexHull ℝ (Set.range p₁) := by
      rw [s₀.closedSimplex_def, hu₀.toSimplex_points, ← AffineEquiv.coe_toAffineMap,
        AffineMap.image_convexHull]; congr 1; ext y; simp [h_aff, p₁, vadd_eq_add]
    have hp₁_simp : Convex.IsSimplex (convexHull ℝ (Set.range p₁)) :=
      hh_img ▸ hu₀.isSimplex_convexHull.image_affineEquiv h_aff
    have hvol_pos := (Convex.isConvexBody_iff.mpr
      ⟨hp₁_simp.convex, hp₁_simp.isCompact, hp₁_simp.nonempty_interior⟩).volumeReal_pos
    rw [hg_vol p₁] at hvol_pos; exact pos_of_mul_pos_left hvol_pos hs₀_vol_pos.le
  obtain ⟨p_max, hp_max_mem, hp_max⟩ :=
    (isCompact_univ_pi fun _ ↦ hK.isCompact).exists_isMaxOn ⟨p₁, hp₁_mem⟩ hcont.continuousOn
  have hp_max_det_ne : LinearMap.det (g p_max).linear ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le hp₁_det_pos (hp_max hp₁_mem))
  let g_max_equiv : E ≃ᵃ[ℝ] E :=
    ((g p_max).linear.equivOfDetNeZero hp_max_det_ne).toAffineEquiv.trans
      (AffineEquiv.constVAdd ℝ E (g p_max 0))
  have hg_max_coe : (g_max_equiv : E → E) = g p_max := by
    ext z; have hmap : g p_max z = (g p_max).linear z +ᵥ g p_max 0 := by
      simpa using (g p_max).map_vadd 0 z
    rw [hmap]; simp [g_max_equiv, vadd_eq_add, add_comm]
  have hS_max_simp : Convex.IsSimplex (convexHull ℝ (Set.range p_max)) := by
    rw [← hg_image p_max, ← hg_max_coe]
    exact (Convex.isSimplex_iff.mpr ⟨s₀, rfl⟩).image_affineEquiv g_max_equiv
  refine ⟨convexHull ℝ (Set.range p_max), hS_max_simp,
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact hp_max_mem i (mem_univ i)) hK.convex,
    fun S' hS' hS'K ↦ ?_⟩
  obtain ⟨s', rfl⟩ := Convex.isSimplex_iff.mp hS'
  rw [s'.closedSimplex_def, hg_vol s'.points, hg_vol p_max]
  exact mul_le_mul_of_nonneg_right (hp_max fun i _ ↦ hS'K (s'.point_mem_closedSimplex i))
    hs₀_vol_pos.le

/-- If `conv(range u)` is a regular unit-sphere simplex contained in a convex body `K` and has
maximal volume among all simplices in `K`, then every hyperplane `{x | ⟪u i, x⟫ = 1}` supports
`K` at `u i`: `⟪u i, x⟫ ≤ 1` for all `x ∈ K`. -/
theorem inner_le_one_of_maximal_regularUnitSimplex [MeasurableSpace E] [BorelSpace E]
    {u : Fin (Module.finrank ℝ E + 1) → E} (hu : IsRegularUnitSimplex u)
    {K : Set E} (hK : Convex.IsConvexBody K) (hSK : convexHull ℝ (Set.range u) ⊆ K)
    (hmaxS : ∀ S' : Set E, Convex.IsSimplex S' → S' ⊆ K →
      MeasureTheory.volume.real S' ≤ MeasureTheory.volume.real (convexHull ℝ (Set.range u)))
    (i : Fin (Module.finrank ℝ E + 1)) {x : E} (hx : x ∈ K) : ⟪u i, x⟫_ℝ ≤ 1 := by
  by_contra hlt; push Not at hlt
  let n := Module.finrank ℝ E
  have hn_pos_nat : 0 < n := Module.finrank_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let c : ℝ := ((n : ℝ) * ⟪u i, x⟫_ℝ + 1) / ((n : ℝ) + 1)
  have hc_gt_one : 1 < c := by rw [lt_div_iff₀ hn1_pos]; nlinarith
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt_one
  let d₀ : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  let L : E →ₗ[ℝ] E :=
    { toFun := fun v ↦ v + (d₀ * ⟪u i, v⟫_ℝ) • (x - u i)
      map_add' := fun v₁ v₂ ↦ by simp only [inner_add_right, mul_add, add_smul]; abel
      map_smul' := fun r v ↦ by
        simp only [real_inner_smul_right, RingHom.id_apply, smul_add, mul_smul]
        rw [smul_comm d₀ r] }
  have hL_apply (v : E) : L v = v + (((n : ℝ) / ((n : ℝ) + 1)) * ⟪u i, v⟫_ℝ) • (x - u i) := rfl
  let g : E →ᵃ[ℝ] E := L.toAffineMap + AffineMap.const ℝ E ((1 / ((n : ℝ) + 1)) • (x - u i))
  have hg_apply (z : E) :
      g z = z + (((n : ℝ) * ⟪u i, z⟫_ℝ + 1) / ((n : ℝ) + 1)) • (x - u i) := by
    change L z + (1 / ((n : ℝ) + 1)) • (x - u i) = _; rw [hL_apply, add_assoc, ← add_smul]
    congr 2; ring
  have hg_sub : (g : E → E) '' convexHull ℝ (Set.range u) ⊆ K := by
    rw [AffineMap.image_convexHull]; refine convexHull_min ?_ hK.convex
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    by_cases hij : j = i
    · subst hij; rwa [hg_apply, hu.inner_self j, mul_one, div_self hn1_pos.ne', one_smul,
        add_sub_cancel]
    · rw [hg_apply, hu.inner_ne (Ne.symm hij),
        show (n : ℝ) * -(1 / (n : ℝ)) + 1 = 0 by field_simp [hn_pos.ne']; ring,
        zero_div, zero_smul, add_zero]
      exact hSK (subset_convexHull ℝ _ ⟨j, rfl⟩)
  have hdetL : LinearMap.det L = c := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos_nat.ne'
    have hui_ne : u i ≠ 0 := fun h0 ↦ by
      have := hu.norm_eq_one i; rw [h0, norm_zero] at this; norm_num at this
    have hdimW : Module.finrank ℝ (ℝ ∙ u i)ᗮ = m := by
      have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u i)
      have := finrank_span_singleton (K := ℝ) hui_ne; omega
    let bW : Basis (Fin m) ℝ (ℝ ∙ u i)ᗮ := (Module.finBasis ℝ (ℝ ∙ u i)ᗮ).reindex (finCongr hdimW)
    have hbW_orth (q : Fin m) : ⟪u i, (bW q : E)⟫_ℝ = 0 := by
      have hq : (bW q : E) ∈ (ℝ ∙ u i)ᗮ := (bW q).2
      rwa [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm] at hq
    let v : Fin (m + 1) → E := Fin.cases (u i) fun k ↦ (bW k : E)
    have hv_li : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]; intro α hα; rw [Fin.sum_univ_succ] at hα
      have hα0 : α 0 = 0 := by
        have h_in : ⟪u i, α 0 • v 0 + ∑ k : Fin m, α k.succ • v k.succ⟫_ℝ = 0 := by
          rw [hα, inner_zero_right]
        rw [inner_add_right, real_inner_smul_right, inner_sum,
          show ⟪u i, v 0⟫_ℝ = 1 from hu.inner_self i, mul_one, Finset.sum_eq_zero fun k _ ↦ by
            change ⟪u i, α k.succ • (bW k : E)⟫_ℝ = 0
            rw [real_inner_smul_right, hbW_orth k, mul_zero], add_zero] at h_in
        exact h_in
      have hsum_sub : ∑ k : Fin m, α k.succ • bW k = 0 := by
        apply Subtype.ext; rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
        rwa [show α 0 • v 0 = 0 by rw [hα0, zero_smul], zero_add] at hα
      exact Fin.cases hα0 (Fintype.linearIndependent_iff.mp bW.linearIndependent _ hsum_sub)
    let b : Basis (Fin (m + 1)) ℝ E :=
      basisOfLinearIndependentOfCardEqFinrank hv_li (by rw [Fintype.card_fin]; exact hm.symm)
    have hb_apply (k : Fin (m + 1)) : b k = v k := by simp [b]
    have hb_repr_zero (z : E) : b.repr z 0 = ⟪u i, z⟫_ℝ := by
      conv_rhs => rw [← b.sum_repr z]
      rw [inner_sum, Fin.sum_univ_succ, real_inner_smul_right, hb_apply 0,
        show ⟪u i, v 0⟫_ℝ = 1 from hu.inner_self i, mul_one, Finset.sum_eq_zero fun q _ ↦ by
          rw [real_inner_smul_right, hb_apply q.succ]
          change b.repr z q.succ * ⟪u i, (bW q : E)⟫_ℝ = 0; rw [hbW_orth q, mul_zero], add_zero]
    rw [← LinearMap.det_toMatrix b L]
    let A := LinearMap.toMatrix b b L
    have hA_zero_zero : A 0 0 = c := by
      rw [show A 0 0 = b.repr (L (b 0)) 0 from LinearMap.toMatrix_apply b b L 0 0,
        hb_repr_zero, hb_apply 0]; change ⟪u i, L (u i)⟫_ℝ = c
      rw [hL_apply, inner_add_right, real_inner_smul_right, inner_sub_right, hu.inner_self i]
      dsimp only [c]; field_simp [hn1_pos.ne']; ring
    have hA_succ_col (p : Fin (m + 1)) (q : Fin m) :
        A p q.succ = if p = q.succ then 1 else 0 := by
      rw [show A p q.succ = b.repr (L (b q.succ)) p from LinearMap.toMatrix_apply b b L p q.succ]
      have hLq : L (b q.succ) = b q.succ := by
        rw [hb_apply q.succ, hL_apply]
        change (bW q : E) + (((n : ℝ) / ((n : ℝ) + 1)) * ⟪u i, (bW q : E)⟫_ℝ) • (x - u i) =
          (bW q : E)
        rw [hbW_orth q, mul_zero, zero_smul, add_zero]
      rw [hLq, b.repr_self, Finsupp.single_apply]
      by_cases hpq : p = q.succ <;> simp [hpq, eq_comm]
    have hsub_one : A.submatrix Fin.succ Fin.succ = (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext p q; simp [Matrix.submatrix_apply, hA_succ_col, Matrix.one_apply, Fin.succ_inj]
    rw [show LinearMap.toMatrix b b L = A from rfl, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun q _ ↦ by simp [hA_succ_col 0 q, (Fin.succ_ne_zero q).symm],
      add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hsub_one, Matrix.det_one,
      mul_one, hA_zero_zero]
  let g_equiv : E ≃ᵃ[ℝ] E := (L.equivOfDetNeZero (by rw [hdetL]; exact hc_pos.ne')).toAffineEquiv
    |>.trans (AffineEquiv.constVAdd ℝ E ((1 / ((n : ℝ) + 1)) • (x - u i)))
  have hg_simp : Convex.IsSimplex ((g : E → E) '' convexHull ℝ (Set.range u)) := by
    rw [show (g : E → E) = g_equiv by ext z; simp [g_equiv, g, vadd_eq_add, add_comm]]
    exact hu.isSimplex_convexHull.image_affineEquiv g_equiv
  have hS_vol_pos : 0 < volume.real (convexHull ℝ (Set.range u)) :=
    (Convex.isConvexBody_iff.mpr ⟨convex_convexHull ℝ _, hu.isSimplex_convexHull.isCompact,
      hu.isSimplex_convexHull.nonempty_interior⟩).volumeReal_pos
  have hhaar := Measure.addHaar_image_affineMap (μ := volume) g (convexHull ℝ (Set.range u))
  have hle := hmaxS _ hg_simp hg_sub
  have hg_lin : g.linear = L := by simp [g]
  simp only [Measure.real, hhaar, hg_lin, hdetL, abs_of_pos hc_pos, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc_pos.le] at hle hS_vol_pos
  nlinarith

/-- If `conv(range u)` is a regular unit-sphere simplex of maximal volume inside a smooth convex
body `K`, then every contact pair `(y, a)` of `K` and `conv(range u)` has the form
`y = u i` and `a = ρ • u i` for some vertex index `i` and `ρ > 0`. -/
theorem contactPair_regularUnitSimplex_of_maximal_smooth [MeasurableSpace E] [BorelSpace E]
    {u : Fin (Module.finrank ℝ E + 1) → E} (hu : IsRegularUnitSimplex u)
    {K : Set E} (hK : Convex.IsConvexBody K) (hK_smooth : hK.toConvexBody.IsSmooth)
    (hSK : convexHull ℝ (Set.range u) ⊆ K)
    (hmaxS : ∀ S' : Set E, Convex.IsSimplex S' → S' ⊆ K →
      MeasureTheory.volume.real S' ≤ MeasureTheory.volume.real (convexHull ℝ (Set.range u)))
    {y a : E} (hc : IsContactPair K (convexHull ℝ (Set.range u)) y a) :
    ∃ (i : Fin (Module.finrank ℝ E + 1)) (ρ : ℝ), 0 < ρ ∧ y = u i ∧ a = ρ • u i := by
  have hy_mem : y ∈ convexHull ℝ (Set.range u) :=
    hu.isSimplex_convexHull.isClosed.closure_eq ▸ frontier_subset_closure hc.mem_frontier_right
  obtain ⟨α, hα_nonneg, hα_sum, hy_eq⟩ := hu.toSimplex.mem_closedSimplex_iff.mp
    (by rwa [hu.toSimplex.closedSimplex_def, hu.toSimplex_points] : y ∈ hu.toSimplex.closedSimplex)
  rw [hu.toSimplex_points] at hy_eq
  obtain ⟨i, hi_pos⟩ : ∃ i, 0 < α i := by
    by_contra hall; push Not at hall
    have := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ le_antisymm (hall j) (hα_nonneg j)
    linarith
  have ha_ui_eq : ⟪a, u i⟫_ℝ = ⟪a, y⟫_ℝ := by
    have hdiff_sum : ∑ j, α j * (⟪a, y⟫_ℝ - ⟪a, u j⟫_ℝ) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα_sum, one_mul]
      have h1 : ∑ j, α j * ⟪a, u j⟫_ℝ = ⟪a, y⟫_ℝ := by
        rw [← hy_eq, inner_sum]
        exact Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_right a (u j) (α j)).symm
      linarith
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hα_nonneg j)
      (sub_nonneg.mpr (hc.inner_le (Or.inr (subset_convexHull ℝ _ ⟨j, rfl⟩))))).mp
      hdiff_sum i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hterm_zero with h0 | h0 <;> linarith
  have hui_fr : u i ∈ frontier (hK.toConvexBody : Set E) := by
    rw [hK.coe_toConvexBody]; exact ⟨subset_closure (hSK (subset_convexHull ℝ _ ⟨i, rfl⟩)),
      notMem_interior_of_unit_inner_le (hu.norm_eq_one i) fun x hx ↦
        inner_le_one_of_maximal_regularUnitSimplex hu hK hSK hmaxS i hx⟩
  have hui_normal : hK.toConvexBody.IsOuterNormal (u i) (u i) := by
    rw [ConvexBody.isOuterNormal_iff]; refine ⟨hui_fr, hu.norm_eq_one i, fun x hx ↦ ?_⟩
    rw [hK.coe_toConvexBody] at hx; rw [hu.inner_self i]
    exact inner_le_one_of_maximal_regularUnitSimplex hu hK hSK hmaxS i hx
  let ρ : ℝ := ‖a‖
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr hc.ne_zero
  have ha_normal : hK.toConvexBody.IsOuterNormal (u i) (ρ⁻¹ • a) := by
    rw [ConvexBody.isOuterNormal_iff]; refine ⟨hui_fr, ?_, fun x hx ↦ ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), inv_mul_cancel₀ hρ_pos.ne']
    · rw [hK.coe_toConvexBody] at hx; rw [real_inner_smul_left, real_inner_smul_left, ha_ui_eq]
      exact mul_le_mul_of_nonneg_left (hc.inner_le (Or.inl hx)) (inv_nonneg.mpr hρ_pos.le)
  have ha_eq : a = ρ • u i := by
    rw [← (hK_smooth.existsUnique_isOuterNormal hui_fr).unique ha_normal hui_normal,
      smul_inv_smul₀ hρ_pos.ne']
  have hy_norm_le : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp <|
    convexHull_min (by rintro _ ⟨j, rfl⟩; rw [mem_closedBall_zero_iff, hu.norm_eq_one j])
      (convex_closedBall 0 1) hy_mem
  have hui_y : ⟪u i, y⟫_ℝ = 1 := by
    have h1 := ha_ui_eq
    rw [ha_eq, real_inner_smul_left, real_inner_smul_left, hu.inner_self i, mul_one] at h1
    nlinarith
  have hy_sub_sq : ‖y - u i‖ ^ 2 = 0 := by
    have h1 := norm_sub_sq_real y (u i)
    rw [real_inner_comm (u i) y, hui_y, hu.norm_eq_one i] at h1
    nlinarith [sq_nonneg ‖y - u i‖, norm_nonneg y]
  exact ⟨i, ρ, hρ_pos, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hy_sub_sq)), ha_eq⟩

end RegularSimplex

end Papers.arxiv_2602_14847
