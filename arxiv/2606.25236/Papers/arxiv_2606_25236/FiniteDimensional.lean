module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Notes on q-normed
   Spaces in Constructive Analysis", arXiv:2606.25236, https://arxiv.org/abs/2606.25236.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2606_25236.TotalBoundedness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite-Dimensional q-Normed Spaces

Canonical coordinate equivalences, topological homeomorphism and locally convex uniform-continuity
bridges, bi-uniform q-continuity of the canonical coordinate bijection, uniform q-continuity of
coordinate functionals, and local compactness of finite-dimensional q-normed spaces from the first
half of the "Finite-dimensional q-normed spaces" section of Douglas S. Bridges, *Notes on q-normed
Spaces in Constructive Analysis* (`arXiv:2606.25236v1`), proved under standard Lean axioms.

## Main declarations

* `canonicalCoordEquiv`, `basisContinuousLinearEquivEuclidean`, `basisHomeomorphEuclidean`,
  `nonempty_homeomorph_euclideanSpace_of_finrank`: canonical coordinate linear equivalence `f_X`
  onto `EuclideanSpace ℝ (Fin n)` and homeomorphism between any `n`-dimensional Hausdorff real
  topological vector space and `ℝ^n`.
* `t2Space_locConvexTopology_of_separating`, `t2Space_locConvexTopology`,
  `uniformContinuous_locConvex_canonicalCoordEquiv`,
  `uniformContinuous_locConvex_canonicalCoordEquiv_symm`: Hausdorffness of the locally convex
  topology of a separating seminorm family and locally convex uniform continuity of `f_X` and
  `f_X⁻¹`.
* `isQUniformContinuousUniv_canonicalCoordEquiv`,
  `isQUniformContinuousUniv_canonicalCoordEquiv_symm`,
  `isQBiUniformContinuousUniv_canonicalCoordEquiv`: bi-uniform q-continuity of the canonical
  coordinate bijection `f_X`.
* `coordFunctional`, `isQUniformContinuousUniv_coordFunctional`,
  `isQBoundedLinear_coordFunctional`: the `j`-th coordinate functional `u_j` with respect to a
  finite basis and its uniform q-continuity and q-boundedness.
* `IsLocallyTotallyBounded`, `IsQCompact`, `IsQLocallyCompact`,
  `isQCompact_normQNormFamily_closedBall`, `isQLocallyCompact_of_finiteDimensional`,
  `isLocallyTotallyBounded_of_finiteDimensional`, `isQComplete_of_finiteDimensional`: local total
  boundedness, q-compactness, and local q-compactness (hence local total boundedness and
  q-completeness) of every finite-dimensional q-normed space.

## Source correspondence

* Theorem 15 (`\label{mar16t1}`, lines 850–853): `basisContinuousLinearEquivEuclidean`,
  `basisHomeomorphEuclidean`, `nonempty_homeomorph_euclideanSpace_of_finrank`,
  `nonempty_homeomorph_euclideanSpace` (generalized from Hausdorff locally convex spaces to
  arbitrary Hausdorff real topological vector spaces).
* Equation `\label{a12}` and paragraph `\label{0000804}` (lines 861–871): `canonicalCoordEquiv`,
  `canonicalCoordEquiv_apply`, `canonicalCoordEquiv_sum_smul`, `canonicalCoordEquiv_symm_apply`,
  `t2Space_locConvexTopology`, `uniformContinuous_locConvex_canonicalCoordEquiv`,
  `uniformContinuous_locConvex_canonicalCoordEquiv_symm`.
* Corollary 16 (`\label{mar31c1}`, lines 873–883): `isQUniformContinuousUniv_canonicalCoordEquiv`,
  `isQUniformContinuousUniv_canonicalCoordEquiv_symm`,
  `isQBiUniformContinuousUniv_canonicalCoordEquiv`.
* Proposition 17 (`\label{mar31p2}`, lines 885–901): `coordFunctional`,
  `coordFunctional_eq_comp_canonicalCoordEquiv`, `isQUniformContinuousUniv_coordFunctional`,
  `isQBoundedLinear_coordFunctional`.
* Definitions (`arXiv:2606.25236v1`, lines 911–920): `IsLocallyTotallyBounded`, `IsQCompact`,
  `IsQLocallyCompact`, `IsQLocallyCompact.isLocallyTotallyBounded`.
* Proposition 18 (`\label{mar31p3}`, lines 922–942): `isQCompact_normQNormFamily_closedBall`,
  `isQLocallyCompact_of_finiteDimensional`, `isLocallyTotallyBounded_of_finiteDimensional`,
  `isQComplete_of_finiteDimensional`.
-/

public section

open scoped Topology Uniformity

namespace Papers.arxiv_2606_25236

/-! ### 1. Canonical Coordinate Bijection & Finite-Dimensional Locally Convex Spaces -/

section CanonicalCoordAndTVS

/-- Canonical coordinate linear equivalence `f_X : X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)` associated
with a basis `b : Module.Basis (Fin n) ℝ X`, sending `∑ i, c i • b i` to `WithLp.toLp 2 c`. -/
noncomputable def canonicalCoordEquiv {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    (b : Module.Basis (Fin n) ℝ X) : X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  b.equivFun.trans (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.symm

/-- Unfolding identity for `canonicalCoordEquiv`. -/
theorem canonicalCoordEquiv_def {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    (b : Module.Basis (Fin n) ℝ X) :
    canonicalCoordEquiv b =
      b.equivFun.trans (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.symm := by
  rfl

/-- Underlying coordinate tuple of `canonicalCoordEquiv b x`. -/
theorem ofLp_canonicalCoordEquiv {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    (b : Module.Basis (Fin n) ℝ X) (x : X) :
    (canonicalCoordEquiv b x).ofLp = b.equivFun x := by
  rfl

/-- Pointwise evaluation of `canonicalCoordEquiv b` on `x : X` as `WithLp.toLp 2 (b.equivFun x)`. -/
@[simp]
theorem canonicalCoordEquiv_apply {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    (b : Module.Basis (Fin n) ℝ X) (x : X) :
    canonicalCoordEquiv b x = WithLp.toLp 2 (b.equivFun x) := by
  rfl

/-- `canonicalCoordEquiv b` sends a basis expansion `∑ i, c i • b i` to the coordinate vector
`WithLp.toLp 2 c` in `EuclideanSpace ℝ (Fin n)`. -/
theorem canonicalCoordEquiv_sum_smul {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    (b : Module.Basis (Fin n) ℝ X) (c : Fin n → ℝ) :
    canonicalCoordEquiv b (∑ i, c i • b i) = WithLp.toLp 2 c := by
  rw [← b.equivFun_symm_apply, canonicalCoordEquiv_apply, b.equivFun.apply_symm_apply]

/-- The inverse of `canonicalCoordEquiv b` reconstructs `∑ i, y.ofLp i • b i` from
`y : EuclideanSpace ℝ (Fin n)`. -/
@[simp]
theorem canonicalCoordEquiv_symm_apply {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    (b : Module.Basis (Fin n) ℝ X) (y : EuclideanSpace ℝ (Fin n)) :
    (canonicalCoordEquiv b).symm y = ∑ i, y.ofLp i • b i := by
  change b.equivFun.symm ((EuclideanSpace.equiv (Fin n) ℝ) y) = ∑ i, y.ofLp i • b i
  exact b.equivFun_symm_apply y.ofLp

section HausdorffTVS

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [T2Space X]

/-- Continuous linear equivalence between a Hausdorff real topological vector space `X` equipped
with a `Fin n`-indexed basis and `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def basisContinuousLinearEquivEuclidean (b : Module.Basis (Fin n) ℝ X) :
    X ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let _ : FiniteDimensional ℝ X := b.finiteDimensional_of_finite
  (canonicalCoordEquiv b).toContinuousLinearEquiv

/-- Underlying function of `basisContinuousLinearEquivEuclidean b` equals
`canonicalCoordEquiv b`. -/
@[simp]
theorem coe_basisContinuousLinearEquivEuclidean (b : Module.Basis (Fin n) ℝ X) :
    (basisContinuousLinearEquivEuclidean b : X → EuclideanSpace ℝ (Fin n)) =
      canonicalCoordEquiv b := by
  rfl

/-- Underlying inverse function of `basisContinuousLinearEquivEuclidean b` equals
`(canonicalCoordEquiv b).symm`. -/
@[simp]
theorem coe_basisContinuousLinearEquivEuclidean_symm (b : Module.Basis (Fin n) ℝ X) :
    ((basisContinuousLinearEquivEuclidean b).symm : EuclideanSpace ℝ (Fin n) → X) =
      (canonicalCoordEquiv b).symm := by
  rfl

/-- Underlying `LinearEquiv` of `basisContinuousLinearEquivEuclidean b` equals
`canonicalCoordEquiv b`. -/
@[simp]
theorem toLinearEquiv_basisContinuousLinearEquivEuclidean (b : Module.Basis (Fin n) ℝ X) :
    (basisContinuousLinearEquivEuclidean b).toLinearEquiv = canonicalCoordEquiv b := by
  ext x
  rfl

/-- Homeomorphism between a Hausdorff real topological vector space `X` with basis
`b : Module.Basis (Fin n) ℝ X` and `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def basisHomeomorphEuclidean (b : Module.Basis (Fin n) ℝ X) :
    X ≃ₜ EuclideanSpace ℝ (Fin n) :=
  (basisContinuousLinearEquivEuclidean b).toHomeomorph

/-- Underlying function of `basisHomeomorphEuclidean b` equals `canonicalCoordEquiv b`. -/
@[simp]
theorem coe_basisHomeomorphEuclidean (b : Module.Basis (Fin n) ℝ X) :
    (basisHomeomorphEuclidean b : X → EuclideanSpace ℝ (Fin n)) = canonicalCoordEquiv b := by
  rfl

/-- Underlying inverse function of `basisHomeomorphEuclidean b` equals
`(canonicalCoordEquiv b).symm`. -/
@[simp]
theorem coe_basisHomeomorphEuclidean_symm (b : Module.Basis (Fin n) ℝ X) :
    ((basisHomeomorphEuclidean b).symm : EuclideanSpace ℝ (Fin n) → X) =
      (canonicalCoordEquiv b).symm := by
  rfl

/-- Every `n`-dimensional Hausdorff real topological vector space (in particular every
`n`-dimensional Hausdorff real locally convex space) is homeomorphic to
`EuclideanSpace ℝ (Fin n)`. -/
theorem nonempty_homeomorph_euclideanSpace_of_finrank [FiniteDimensional ℝ X] {n : ℕ}
    (hn : Module.finrank ℝ X = n) : Nonempty (X ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  subst hn
  exact ⟨basisHomeomorphEuclidean (Module.finBasis ℝ X)⟩

/-- Every finite-dimensional Hausdorff real topological vector space is homeomorphic to
`EuclideanSpace ℝ (Fin (Module.finrank ℝ X))`. -/
theorem nonempty_homeomorph_euclideanSpace [FiniteDimensional ℝ X] :
    Nonempty (X ≃ₜ EuclideanSpace ℝ (Fin (Module.finrank ℝ X))) :=
  nonempty_homeomorph_euclideanSpace_of_finrank rfl

end HausdorffTVS

section LocConvexSeminorms

variable {I X : Type*} [AddCommGroup X] [Module ℝ X]

/-- If a seminorm family `p : SeminormFamily ℝ X I` separates points, then `locConvexTopology p`
is Hausdorff (`T2Space`). -/
theorem t2Space_locConvexTopology_of_separating {p : SeminormFamily ℝ X I}
    (hsep : ∀ x : X, (∀ i : I, p i x = 0) → x = 0) :
    @T2Space X (locConvexTopology p) := by
  let _ : TopologicalSpace X := locConvexTopology p
  have hp : WithSeminorms p := withSeminorms_locConvexTopology p
  have _ : IsTopologicalAddGroup X := hp.isTopologicalAddGroup
  have _ : T1Space X := hp.T1_of_separating fun x hx ↦ by
    by_contra! hall
    exact hx (hsep x hall)
  exact inferInstance

/-- For any q-normed space `(X, p)`, the locally convex topology `locConvexTopology p` is
Hausdorff (`T2Space`). -/
theorem t2Space_locConvexTopology (p : SeminormFamily ℝ X I) [IsQNorm p] :
    @T2Space X (locConvexTopology p) :=
  t2Space_locConvexTopology_of_separating IsQNorm.eq_zero_of_forall_apply_eq_zero

/-- Continuity of `canonicalCoordEquiv b` from `(X, locConvexTopology p)` into
`EuclideanSpace ℝ (Fin n)` for any separating seminorm family `p`. -/
theorem continuous_locConvex_canonicalCoordEquiv_of_separating {p : SeminormFamily ℝ X I}
    (hsep : ∀ x : X, (∀ i : I, p i x = 0) → x = 0) {n : ℕ} (b : Module.Basis (Fin n) ℝ X) :
    @Continuous X (EuclideanSpace ℝ (Fin n)) (locConvexTopology p) _ (canonicalCoordEquiv b) := by
  let _ : TopologicalSpace X := locConvexTopology p
  have hp : WithSeminorms p := withSeminorms_locConvexTopology p
  have _ : IsTopologicalAddGroup X := hp.isTopologicalAddGroup
  have _ : ContinuousSMul ℝ X := hp.continuousSMul
  have _ : T2Space X := t2Space_locConvexTopology_of_separating hsep
  exact (basisContinuousLinearEquivEuclidean b).continuous

/-- Continuity of `canonicalCoordEquiv b` from `(X, locConvexTopology p)` into
`EuclideanSpace ℝ (Fin n)` on a q-normed space. -/
theorem continuous_locConvex_canonicalCoordEquiv {p : SeminormFamily ℝ X I} [IsQNorm p]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ X) :
    @Continuous X (EuclideanSpace ℝ (Fin n)) (locConvexTopology p) _ (canonicalCoordEquiv b) :=
  continuous_locConvex_canonicalCoordEquiv_of_separating IsQNorm.eq_zero_of_forall_apply_eq_zero b

/-- Continuity of `(canonicalCoordEquiv b).symm` from `EuclideanSpace ℝ (Fin n)` into
`(X, locConvexTopology p)` for any seminorm family `p`. -/
theorem continuous_locConvex_canonicalCoordEquiv_symm (p : SeminormFamily ℝ X I)
    {n : ℕ} (b : Module.Basis (Fin n) ℝ X) :
    @Continuous (EuclideanSpace ℝ (Fin n)) X _ (locConvexTopology p)
      (canonicalCoordEquiv b).symm := by
  let _ : TopologicalSpace X := locConvexTopology p
  have hp : WithSeminorms p := withSeminorms_locConvexTopology p
  have _ : IsTopologicalAddGroup X := hp.isTopologicalAddGroup
  have _ : ContinuousSMul ℝ X := hp.continuousSMul
  exact (canonicalCoordEquiv b).symm.toLinearMap.continuous_of_finiteDimensional

/-- Uniform continuity of `canonicalCoordEquiv b` with respect to any uniform additive group
structure on `X` induced by a separating seminorm family `p` (`WithSeminorms p`) and the standard
uniformity on `EuclideanSpace ℝ (Fin n)`. -/
theorem uniformContinuous_canonicalCoordEquiv_of_withSeminorms [UniformSpace X]
    [IsUniformAddGroup X] {p : SeminormFamily ℝ X I} (hp : WithSeminorms p)
    (hsep : ∀ x : X, (∀ i : I, p i x = 0) → x = 0) {n : ℕ} (b : Module.Basis (Fin n) ℝ X) :
    UniformContinuous (canonicalCoordEquiv b) := by
  have _ : ContinuousSMul ℝ X := hp.continuousSMul
  have _ : T1Space X := hp.T1_of_separating fun x hx ↦ by
    by_contra! hall
    exact hx (hsep x hall)
  exact (basisContinuousLinearEquivEuclidean b : X →L[ℝ] EuclideanSpace ℝ (Fin n)).uniformContinuous

/-- Uniform continuity of `(canonicalCoordEquiv b).symm` from `EuclideanSpace ℝ (Fin n)` into any
uniform additive group `X` whose topology is induced by a seminorm family `p`
(`WithSeminorms p`). -/
theorem uniformContinuous_canonicalCoordEquiv_symm_of_withSeminorms [UniformSpace X]
    [IsUniformAddGroup X] {p : SeminormFamily ℝ X I} (hp : WithSeminorms p)
    {n : ℕ} (b : Module.Basis (Fin n) ℝ X) :
    UniformContinuous (canonicalCoordEquiv b).symm := by
  have _ : ContinuousSMul ℝ X := hp.continuousSMul
  exact (LinearMap.toContinuousLinearMap
    (canonicalCoordEquiv b).symm.toLinearMap).uniformContinuous

/-- Uniform continuity of `canonicalCoordEquiv b` with respect to the locally convex uniform
structure `p.addGroupFilterBasis.uniformSpace` of a separating seminorm family `p` and the
standard uniformity on `EuclideanSpace ℝ (Fin n)`. -/
theorem uniformContinuous_locConvex_canonicalCoordEquiv_of_separating {p : SeminormFamily ℝ X I}
    (hsep : ∀ x : X, (∀ i : I, p i x = 0) → x = 0) {n : ℕ} (b : Module.Basis (Fin n) ℝ X) :
    @UniformContinuous X (EuclideanSpace ℝ (Fin n))
      p.addGroupFilterBasis.uniformSpace _ (canonicalCoordEquiv b) := by
  let _ : UniformSpace X := p.addGroupFilterBasis.uniformSpace
  have _ : IsUniformAddGroup X := p.addGroupFilterBasis.isUniformAddGroup
  exact uniformContinuous_canonicalCoordEquiv_of_withSeminorms ⟨rfl⟩ hsep b

/-- Uniform continuity of `canonicalCoordEquiv b` with respect to the locally convex uniform
structure `p.addGroupFilterBasis.uniformSpace` of a q-normed space `(X, p)` and the standard
uniformity on `EuclideanSpace ℝ (Fin n)`. -/
theorem uniformContinuous_locConvex_canonicalCoordEquiv {p : SeminormFamily ℝ X I} [IsQNorm p]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ X) :
    @UniformContinuous X (EuclideanSpace ℝ (Fin n))
      p.addGroupFilterBasis.uniformSpace _ (canonicalCoordEquiv b) :=
  uniformContinuous_locConvex_canonicalCoordEquiv_of_separating
    IsQNorm.eq_zero_of_forall_apply_eq_zero b

/-- Uniform continuity of `(canonicalCoordEquiv b).symm` from `EuclideanSpace ℝ (Fin n)` into `X`
equipped with the locally convex uniform structure `p.addGroupFilterBasis.uniformSpace`. -/
theorem uniformContinuous_locConvex_canonicalCoordEquiv_symm (p : SeminormFamily ℝ X I)
    {n : ℕ} (b : Module.Basis (Fin n) ℝ X) :
    @UniformContinuous (EuclideanSpace ℝ (Fin n)) X
      _ p.addGroupFilterBasis.uniformSpace (canonicalCoordEquiv b).symm := by
  let _ : UniformSpace X := p.addGroupFilterBasis.uniformSpace
  have _ : IsUniformAddGroup X := p.addGroupFilterBasis.isUniformAddGroup
  exact uniformContinuous_canonicalCoordEquiv_symm_of_withSeminorms ⟨rfl⟩ b

end LocConvexSeminorms

end CanonicalCoordAndTVS

/-! ### 2. Bi-Uniform q-Continuity of `f_X` & Coordinate Functionals -/

section BiUniformContinuityAndCoords

/-- Composition of whole-space uniformly q-continuous mappings is uniformly q-continuous. -/
theorem IsQUniformContinuousUniv.comp {I J K X Y Z : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    {pX : SeminormFamily ℝ X I} {pY : SeminormFamily ℝ Y J} {pZ : SeminormFamily ℝ Z K}
    {g : Y → Z} {f : X → Y} (hg : IsQUniformContinuousUniv pY pZ g)
    (hf : IsQUniformContinuousUniv pX pY f) :
    IsQUniformContinuousUniv pX pZ (g ∘ f) := by
  rw [isQUniformContinuousUniv_iff] at hg hf ⊢
  intro ε hε
  obtain ⟨η, hη, huc_g⟩ := hg ε hε
  obtain ⟨δ, hδ, huc_f⟩ := hf η hη
  exact ⟨δ, hδ, fun x x' hk ↦ huc_f x x' (huc_g (f x) (f x') hk)⟩

/-- Restriction of a bijection `e : X ≃ Y` to any subset `S ⊆ X` is bi-uniformly q-continuous
whenever `e` and `e.symm` are whole-space uniformly q-continuous. -/
theorem isQBiUniformContinuousOn_domRestrict_of_equiv {I J X Y : Type*} [AddCommGroup X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] {pX : SeminormFamily ℝ X I}
    {pY : SeminormFamily ℝ Y J} (e : X ≃ Y) (he : IsQUniformContinuousUniv pX pY e)
    (hesymm : IsQUniformContinuousUniv pY pX e.symm) (S : Set X) :
    IsQBiUniformContinuousOn pX pY (S.domRestrict e) := by
  rw [isQBiUniformContinuousOn_iff]
  have hinj : Function.Injective (S.domRestrict e) :=
    fun x x' hxx' ↦ Subtype.ext (e.injective hxx')
  refine ⟨hinj, he.isQUniformContinuousOn S, ?_⟩
  have heq : (fun y : Set.range (S.domRestrict e) ↦
      ((Equiv.ofInjective (S.domRestrict e) hinj).symm y : X)) =
      (Set.range (S.domRestrict e)).domRestrict e.symm := by
    ext y
    apply e.injective
    have h1 : e (((Equiv.ofInjective (S.domRestrict e) hinj).symm y : S) : X) = y.1 :=
      Equiv.apply_ofInjective_symm hinj y
    exact h1.trans (e.apply_symm_apply y.1).symm
  rw [heq]
  exact hesymm.isQUniformContinuousOn (Set.range (S.domRestrict e))

/-- Whole-space bi-uniform q-continuity for any bijection `e : X ≃ Y` whose forward and inverse
maps are whole-space uniformly q-continuous. -/
theorem isQBiUniformContinuousUniv_of_equiv {I J X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {pX : SeminormFamily ℝ X I} {pY : SeminormFamily ℝ Y J}
    (e : X ≃ Y) (he : IsQUniformContinuousUniv pX pY e)
    (hesymm : IsQUniformContinuousUniv pY pX e.symm) :
    IsQBiUniformContinuousUniv pX pY e :=
  isQBiUniformContinuousUniv_iff_domRestrict.mpr
    (isQBiUniformContinuousOn_domRestrict_of_equiv e he hesymm Set.univ)

private lemma norm_ofLp_le {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    ‖y.ofLp k‖ ≤ ‖y‖ := by
  have hsq : ‖y.ofLp k‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖y.ofLp j‖) (Finset.mem_univ k)
  simpa only [abs_norm] using sq_le_sq.mp hsq

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] {p : SeminormFamily ℝ X I}

/-- The canonical coordinate bijection `canonicalCoordEquiv b` on an `n`-dimensional q-normed space
is uniformly q-continuous into `EuclideanSpace ℝ (Fin n)`. -/
theorem isQUniformContinuousUniv_canonicalCoordEquiv [IsQNorm p] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ X) :
    IsQUniformContinuousUniv p (normQNormFamily (EuclideanSpace ℝ (Fin n)))
      (canonicalCoordEquiv b) := by
  let _ : TopologicalSpace X := locConvexTopology p
  have hcont : Continuous (canonicalCoordEquiv b) := continuous_locConvex_canonicalCoordEquiv b
  have hcont0 : IsQContinuousAt p (normQNormFamily (EuclideanSpace ℝ (Fin n)))
      (Set.univ.domRestrict (canonicalCoordEquiv b)) ⟨0, Set.mem_univ 0⟩ :=
    isQContinuousAt_of_locConvex_continuousAt
      (hcont.comp continuous_subtype_val).continuousAt
  have hcont0_univ : IsQContinuousAtUniv p (normQNormFamily (EuclideanSpace ℝ (Fin n)))
      (canonicalCoordEquiv b) 0 :=
    isQContinuousAtUniv_iff_domRestrict.mpr hcont0
  have hbdd : IsQBoundedLinear p (normQNormFamily (EuclideanSpace ℝ (Fin n)))
      (canonicalCoordEquiv b).toLinearMap :=
    isQContinuousAtUniv_zero_iff_isQBoundedLinear.mp hcont0_univ
  exact isQUniformContinuousUniv_iff_isQBoundedLinear.mpr hbdd

/-- `canonicalCoordEquiv b` is a q-bounded linear mapping into `EuclideanSpace ℝ (Fin n)`. -/
theorem isQBoundedLinear_canonicalCoordEquiv [IsQNorm p] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ X) :
    IsQBoundedLinear p (normQNormFamily (EuclideanSpace ℝ (Fin n)))
      (canonicalCoordEquiv b).toLinearMap :=
  isQUniformContinuousUniv_iff_isQBoundedLinear.mp
    (isQUniformContinuousUniv_canonicalCoordEquiv b)

/-- Explicit uniform seminorm bound for `(canonicalCoordEquiv b).symm` on a q-normed space:
`p i ((canonicalCoordEquiv b).symm y) ≤ (∑ k, qnorm p (b k)) * ‖y‖` for every `i : I`. -/
theorem apply_canonicalCoordEquiv_symm_le [IsQNorm p] {n : ℕ} (b : Module.Basis (Fin n) ℝ X)
    (y : EuclideanSpace ℝ (Fin n)) (i : I) :
    p i ((canonicalCoordEquiv b).symm y) ≤ (∑ k : Fin n, qnorm p (b k)) * ‖y‖ := by
  rw [canonicalCoordEquiv_symm_apply]
  calc p i (∑ k : Fin n, y.ofLp k • b k)
      ≤ ∑ k : Fin n, p i (y.ofLp k • b k) :=
        Finset.le_sum_of_subadditive (p i) (map_zero (p i)).le (map_add_le_add (p i)) _ _
    _ = ∑ k : Fin n, ‖y.ofLp k‖ * p i (b k) := by
        refine Finset.sum_congr rfl fun k _ ↦ map_smul_eq_mul (p i) (y.ofLp k) (b k)
    _ ≤ ∑ k : Fin n, ‖y‖ * qnorm p (b k) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_mul (norm_ofLp_le y k) (apply_le_qnorm (p := p) (b k) i)
          (apply_nonneg (p i) (b k)) (norm_nonneg y)
    _ = (∑ k : Fin n, qnorm p (b k)) * ‖y‖ := by
        rw [← Finset.mul_sum, mul_comm]

/-- `(canonicalCoordEquiv b).symm` is a q-bounded linear mapping from `EuclideanSpace ℝ (Fin n)`
into `(X, p)`. -/
theorem isQBoundedLinear_canonicalCoordEquiv_symm [IsQNorm p] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ X) :
    IsQBoundedLinear (normQNormFamily (EuclideanSpace ℝ (Fin n))) p
      (canonicalCoordEquiv b).symm.toLinearMap := by
  rw [isQBoundedLinear_iff]
  let c : ℝ := (∑ k : Fin n, qnorm p (b k)) + 1
  have hc : 0 < c := by
    have hsum : 0 ≤ ∑ k : Fin n, qnorm p (b k) :=
      Finset.sum_nonneg fun k _ ↦ qnorm_nonneg p (b k)
    dsimp [c]
    linarith
  refine ⟨c, isQBoundFor_iff.mpr ⟨hc, fun y i {ε} hε ↦ ⟨(), ?_⟩⟩⟩
  rw [normQNormFamily_apply]
  change p i ((canonicalCoordEquiv b).symm y) - ε < c * ‖y‖
  have hle : p i ((canonicalCoordEquiv b).symm y) ≤ c * ‖y‖ := by
    calc p i ((canonicalCoordEquiv b).symm y)
        ≤ (∑ k : Fin n, qnorm p (b k)) * ‖y‖ := apply_canonicalCoordEquiv_symm_le b y i
      _ ≤ c * ‖y‖ := mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) (norm_nonneg y)
  linarith

/-- `(canonicalCoordEquiv b).symm` is whole-space uniformly q-continuous from
`EuclideanSpace ℝ (Fin n)` into `(X, p)`. -/
theorem isQUniformContinuousUniv_canonicalCoordEquiv_symm [IsQNorm p] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ X) :
    IsQUniformContinuousUniv (normQNormFamily (EuclideanSpace ℝ (Fin n))) p
      (canonicalCoordEquiv b).symm :=
  isQUniformContinuousUniv_iff_isQBoundedLinear.mpr (isQBoundedLinear_canonicalCoordEquiv_symm b)

/-- The canonical coordinate bijection `canonicalCoordEquiv b` on an `n`-dimensional q-normed space
is bi-uniformly q-continuous onto `EuclideanSpace ℝ (Fin n)`. -/
theorem isQBiUniformContinuousUniv_canonicalCoordEquiv [IsQNorm p] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ X) :
    IsQBiUniformContinuousUniv p (normQNormFamily (EuclideanSpace ℝ (Fin n)))
      (canonicalCoordEquiv b) :=
  isQBiUniformContinuousUniv_of_equiv (canonicalCoordEquiv b).toEquiv
    (isQUniformContinuousUniv_canonicalCoordEquiv b)
    (isQUniformContinuousUniv_canonicalCoordEquiv_symm b)

/-- The `j`-th coordinate functional `u_j : X →ₗ[ℝ] ℝ` associated with a basis
`b : Module.Basis (Fin n) ℝ X`, sending `∑ k, c k • b k` to `c j`. -/
noncomputable def coordFunctional {n : ℕ} (b : Module.Basis (Fin n) ℝ X) (j : Fin n) : X →ₗ[ℝ] ℝ :=
  b.coord j

/-- Unfolding identity for `coordFunctional`. -/
theorem coordFunctional_def {n : ℕ} (b : Module.Basis (Fin n) ℝ X) (j : Fin n) :
    coordFunctional b j = b.coord j := by
  rfl

/-- Pointwise evaluation of `coordFunctional b j` in terms of `b.repr`. -/
theorem coordFunctional_eq_repr {n : ℕ} (b : Module.Basis (Fin n) ℝ X) (j : Fin n) (x : X) :
    coordFunctional b j x = b.repr x j := by
  rfl

/-- Evaluation of `coordFunctional b j` on basis vectors `b k`. -/
@[simp]
theorem coordFunctional_apply {n : ℕ} (b : Module.Basis (Fin n) ℝ X) (j k : Fin n) :
    coordFunctional b j (b k) = if k = j then 1 else 0 := by
  rw [coordFunctional_def, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

/-- `coordFunctional b j` extracts the `j`-th coefficient of a basis expansion `∑ k, c k • b k`. -/
theorem coordFunctional_sum_smul {n : ℕ} (b : Module.Basis (Fin n) ℝ X) (j : Fin n)
    (c : Fin n → ℝ) :
    coordFunctional b j (∑ k, c k • b k) = c j := by
  simp

/-- Factorization of `coordFunctional b j` as the composition of `canonicalCoordEquiv b` and the
`j`-th coordinate projection on `EuclideanSpace ℝ (Fin n)`. -/
theorem coordFunctional_eq_comp_canonicalCoordEquiv {n : ℕ} (b : Module.Basis (Fin n) ℝ X)
    (j : Fin n) (x : X) :
    coordFunctional b j x = (canonicalCoordEquiv b x).ofLp j := by
  rfl

/-- The `j`-th coordinate projection `y ↦ y.ofLp j` on `EuclideanSpace ℝ (Fin n)` is whole-space
uniformly q-continuous. -/
theorem isQUniformContinuousUniv_euclideanCoordProj {n : ℕ} (j : Fin n) :
    IsQUniformContinuousUniv (normQNormFamily (EuclideanSpace ℝ (Fin n))) (normQNormFamily ℝ)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp j) := by
  rw [isQUniformContinuousUniv_iff]
  intro ε hε
  refine ⟨ε / 2, half_pos hε, fun y y' ⟨_, hj⟩ ↦ ⟨(), ?_⟩⟩
  rw [normQNormFamily_apply] at hj ⊢
  have hle : ‖y.ofLp j - y'.ofLp j‖ ≤ ‖y - y'‖ := norm_ofLp_le (y - y') j
  linarith

/-- Each coordinate functional `coordFunctional b j` on an `n`-dimensional q-normed space is
whole-space uniformly q-continuous, proved as the composition of `canonicalCoordEquiv b` with the
`j`-th coordinate projection on `EuclideanSpace ℝ (Fin n)`. -/
theorem isQUniformContinuousUniv_coordFunctional [IsQNorm p] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ X) (j : Fin n) :
    IsQUniformContinuousUniv p (normQNormFamily ℝ) (coordFunctional b j) := by
  have hcomp : (coordFunctional b j : X → ℝ) =
      (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp j) ∘ canonicalCoordEquiv b := by
    ext x
    exact coordFunctional_eq_comp_canonicalCoordEquiv b j x
  rw [hcomp]
  exact (isQUniformContinuousUniv_euclideanCoordProj j).comp
    (isQUniformContinuousUniv_canonicalCoordEquiv b)

/-- Each coordinate functional `coordFunctional b j` on an `n`-dimensional q-normed space is a
q-bounded linear functional. -/
theorem isQBoundedLinear_coordFunctional [IsQNorm p] {n : ℕ} (b : Module.Basis (Fin n) ℝ X)
    (j : Fin n) :
    IsQBoundedLinear p (normQNormFamily ℝ) (coordFunctional b j) :=
  isQUniformContinuousUniv_iff_isQBoundedLinear.mp (isQUniformContinuousUniv_coordFunctional b j)

end BiUniformContinuityAndCoords

/-! ### 3. Local Total Boundedness, Compactness & Finite-Dimensional Local Compactness -/

section LocalCompactness

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] {p : SeminormFamily ℝ X I}

/-- A space `(X, p)` is locally totally bounded if every q-bounded subset of `X` is contained in
some q-totally bounded subset of `X`. -/
def IsLocallyTotallyBounded (p : SeminormFamily ℝ X I) : Prop :=
  ∀ B : Set X, IsQBounded p B → ∃ K : Set X, B ⊆ K ∧ IsQTotallyBounded p K

/-- Unfolding identity for `IsLocallyTotallyBounded`. -/
theorem isLocallyTotallyBounded_def (p : SeminormFamily ℝ X I) :
    IsLocallyTotallyBounded p =
      ∀ B : Set X, IsQBounded p B → ∃ K : Set X, B ⊆ K ∧ IsQTotallyBounded p K := by
  rfl

/-- Logical equivalence for `IsLocallyTotallyBounded`. -/
@[simp, grind =]
theorem isLocallyTotallyBounded_iff :
    IsLocallyTotallyBounded p ↔
      ∀ B : Set X, IsQBounded p B → ∃ K : Set X, B ⊆ K ∧ IsQTotallyBounded p K := by
  rfl

/-- A subset `K ⊆ X` is q-compact with respect to `p` if it is both q-totally bounded and
q-complete. -/
def IsQCompact (p : SeminormFamily ℝ X I) (K : Set X) : Prop :=
  IsQTotallyBounded p K ∧ IsQCompleteSet p K

/-- Unfolding identity for `IsQCompact`. -/
theorem isQCompact_def (p : SeminormFamily ℝ X I) (K : Set X) :
    IsQCompact p K = (IsQTotallyBounded p K ∧ IsQCompleteSet p K) := by
  rfl

/-- Logical equivalence for `IsQCompact`. -/
@[simp, grind =]
theorem isQCompact_iff {K : Set X} :
    IsQCompact p K ↔ IsQTotallyBounded p K ∧ IsQCompleteSet p K := by
  rfl

/-- Every q-compact set is q-totally bounded. -/
theorem IsQCompact.isQTotallyBounded {K : Set X} (hK : IsQCompact p K) :
    IsQTotallyBounded p K :=
  hK.1

/-- Every q-compact set is q-complete. -/
theorem IsQCompact.isQCompleteSet {K : Set X} (hK : IsQCompact p K) :
    IsQCompleteSet p K :=
  hK.2

/-- Every q-compact set is nonempty. -/
theorem IsQCompact.nonempty {K : Set X} (hK : IsQCompact p K) : K.Nonempty :=
  hK.1.nonempty

/-- Every q-compact subset of a q-normed space is q-bounded. -/
theorem IsQCompact.isQBounded [IsQNorm p] {K : Set X} (hK : IsQCompact p K) :
    IsQBounded p K :=
  hK.1.isQBounded

/-- Every singleton `{a}` is q-compact. -/
theorem isQCompact_singleton (p : SeminormFamily ℝ X I) (a : X) : IsQCompact p {a} := by
  refine ⟨isQTotallyBounded_singleton p a, isQCompleteSet_iff.mpr fun xseq hmem _ ↦ ?_⟩
  refine ⟨a, Set.mem_singleton a, isQConvergent_iff.mpr fun ε hε ↦ ⟨0, fun n _ i ↦ ?_⟩⟩
  rw [Set.mem_singleton_iff.mp (hmem n), sub_self, map_zero]
  exact hε

/-- A space `(X, p)` is locally q-compact if every q-bounded subset of `X` is contained in some
q-compact subset of `X`. -/
def IsQLocallyCompact (p : SeminormFamily ℝ X I) : Prop :=
  ∀ B : Set X, IsQBounded p B → ∃ K : Set X, B ⊆ K ∧ IsQCompact p K

/-- Unfolding identity for `IsQLocallyCompact`. -/
theorem isQLocallyCompact_def (p : SeminormFamily ℝ X I) :
    IsQLocallyCompact p =
      ∀ B : Set X, IsQBounded p B → ∃ K : Set X, B ⊆ K ∧ IsQCompact p K := by
  rfl

/-- Logical equivalence for `IsQLocallyCompact`. -/
@[simp, grind =]
theorem isQLocallyCompact_iff :
    IsQLocallyCompact p ↔
      ∀ B : Set X, IsQBounded p B → ∃ K : Set X, B ⊆ K ∧ IsQCompact p K := by
  rfl

/-- Every locally q-compact space is locally totally bounded. -/
theorem IsQLocallyCompact.isLocallyTotallyBounded (h : IsQLocallyCompact p) :
    IsLocallyTotallyBounded p :=
  fun B hB ↦ let ⟨K, hBK, hK⟩ := h B hB; ⟨K, hBK, hK.1⟩

/-- The range of any q-Cauchy sequence in a q-normed space is q-bounded. -/
theorem IsQCauchy.isQBounded_range [IsQNorm p] {xseq : ℕ → X} (hx : IsQCauchy p xseq) :
    IsQBounded p (Set.range xseq) := by
  obtain ⟨N, hN⟩ := (isQCauchy_iff.mp hx) 1 one_pos
  let r : ℝ := 1 + qnorm p (xseq N) + ∑ k ∈ Finset.range N, qnorm p (xseq k)
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, qnorm p (xseq k) :=
    Finset.sum_nonneg fun k _ ↦ qnorm_nonneg p (xseq k)
  have hr : 0 < r := by
    dsimp [r]
    linarith [qnorm_nonneg p (xseq N)]
  refine isQBounded_iff.mpr ⟨r, hr, ?_⟩
  rintro _ ⟨n, rfl⟩ i
  by_cases hn : N ≤ n
  · have hdiff : p i (xseq n - xseq N) < 1 := hN n hn N le_rfl i
    calc p i (xseq n) = p i ((xseq n - xseq N) + xseq N) := by rw [sub_add_cancel]
      _ ≤ p i (xseq n - xseq N) + p i (xseq N) := map_add_le_add (p i) _ _
      _ < 1 + qnorm p (xseq N) :=
          add_lt_add_of_lt_of_le hdiff (apply_le_qnorm (p := p) (xseq N) i)
      _ ≤ r := by dsimp [r]; linarith
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hn)
    have hle : qnorm p (xseq n) ≤ ∑ k ∈ Finset.range N, qnorm p (xseq k) :=
      Finset.single_le_sum (fun k _ ↦ qnorm_nonneg p (xseq k)) hmem
    calc p i (xseq n) ≤ qnorm p (xseq n) := apply_le_qnorm (p := p) (xseq n) i
      _ < r := by dsimp [r]; linarith [qnorm_nonneg p (xseq N)]

/-- Every locally q-compact q-normed space is q-complete. -/
theorem IsQLocallyCompact.isQComplete [IsQNorm p] (h : IsQLocallyCompact p) :
    IsQComplete p := by
  refine ⟨isQCompleteSet_iff.mpr fun xseq _ hcauchy ↦ ?_⟩
  obtain ⟨K, hrangeK, hK⟩ := (isQLocallyCompact_iff.mp h) (Set.range xseq) hcauchy.isQBounded_range
  obtain ⟨x, _, hx⟩ := (isQCompleteSet_iff.mp hK.2) xseq (fun n ↦ hrangeK ⟨n, rfl⟩) hcauchy
  exact ⟨x, Set.mem_univ x, hx⟩

/-- On any real normed space `E`, `IsQCompleteSet (normQNormFamily E) S` is equivalent to metric
completeness `IsComplete S`. -/
theorem isQCompleteSet_normQNormFamily_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} :
    IsQCompleteSet (normQNormFamily E) S ↔ IsComplete S := by
  rw [isQCompleteSet_iff, ← completeSpace_coe_iff_isComplete]
  constructor
  · intro hS
    refine Metric.complete_of_cauchySeq_tendsto fun useq hcauchy ↦ ?_
    have hqc : IsQCauchy (normQNormFamily E) (fun n ↦ (useq n).1) := by
      rw [isQCauchy_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy ε hε
      refine ⟨N, fun m hm n hn _ ↦ ?_⟩
      simpa only [normQNormFamily_apply, ← dist_eq_norm, ← Subtype.dist_eq] using hN m hm n hn
    obtain ⟨x, hxS, hxconv⟩ := hS (fun n ↦ (useq n).1) (fun n ↦ (useq n).2) hqc
    refine ⟨⟨x, hxS⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := (isQConvergent_iff.mp hxconv) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Subtype.dist_eq, dist_comm, dist_eq_norm]
    simpa only [normQNormFamily_apply] using hN n hn ()
  · intro _ xseq hmem hqc
    let useq : ℕ → S := fun n ↦ ⟨xseq n, hmem n⟩
    have hcauchy : CauchySeq useq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := (isQCauchy_iff.mp hqc) ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [Subtype.dist_eq, dist_eq_norm]
      simpa only [normQNormFamily_apply] using hN m hm n hn ()
    obtain ⟨u, hutend⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨u.1, u.2, isQConvergent_iff.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hutend ε hε
    refine ⟨N, fun n hn _ ↦ ?_⟩
    have hdist : dist (useq n) u < ε := hN n hn
    rw [Subtype.dist_eq, dist_comm, dist_eq_norm] at hdist
    simpa only [normQNormFamily_apply] using hdist

/-- On any real normed space `E`, q-compactness with respect to `normQNormFamily E` is equivalent
to nonemptiness together with topological compactness `IsCompact`. -/
theorem isQCompact_normQNormFamily_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} :
    IsQCompact (normQNormFamily E) K ↔ K.Nonempty ∧ IsCompact K := by
  rw [isQCompact_iff, isQTotallyBounded_normQNormFamily_iff, isQCompleteSet_normQNormFamily_iff,
    isCompact_iff_totallyBounded_isComplete, and_assoc]

/-- Every closed ball `Metric.closedBall 0 R` of nonnegative radius `0 ≤ R` in
`EuclideanSpace ℝ (Fin n)` is q-compact with respect to `normQNormFamily`. -/
theorem isQCompact_normQNormFamily_closedBall {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    IsQCompact (normQNormFamily (EuclideanSpace ℝ (Fin n))) (Metric.closedBall 0 R) :=
  isQCompact_normQNormFamily_iff.mpr
    ⟨⟨0, Metric.mem_closedBall_self hR⟩, isCompact_closedBall 0 R⟩

/-- Every finite-dimensional real q-normed space is locally q-compact: every q-bounded subset is
contained in the inverse image under `canonicalCoordEquiv (Module.finBasis ℝ X)` of a closed ball
in `EuclideanSpace ℝ (Fin (Module.finrank ℝ X))`, which is q-totally bounded and q-complete. -/
theorem isQLocallyCompact_of_finiteDimensional [IsQNorm p] [FiniteDimensional ℝ X] :
    IsQLocallyCompact p := by
  rw [isQLocallyCompact_iff]
  intro B hB
  let n : ℕ := Module.finrank ℝ X
  let b : Module.Basis (Fin n) ℝ X := Module.finBasis ℝ X
  let fX : X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := canonicalCoordEquiv b
  obtain ⟨r, hr, hBr⟩ := isQBounded_iff.mp hB
  obtain ⟨c, hcf⟩ := isQBoundedLinear_iff.mp (isQBoundedLinear_canonicalCoordEquiv (p := p) b)
  obtain ⟨hc, hbound⟩ := isQBoundFor_iff.mp hcf
  let R : ℝ := c * r + 1
  have hR : 0 ≤ R := by
    dsimp [R]
    positivity
  let K₀ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
  have hfXB : ∀ x ∈ B, fX x ∈ K₀ := by
    intro x hxB
    obtain ⟨i, hi⟩ := hbound x () one_pos
    rw [normQNormFamily_apply] at hi
    change ‖fX x‖ - 1 < c * p i x at hi
    have hlt : ‖fX x‖ < R := by
      have hmul : c * p i x < c * r := mul_lt_mul_of_pos_left (hBr x hxB i) hc
      dsimp [R]
      linarith
    simpa only [K₀, Metric.mem_closedBall, dist_zero_right] using hlt.le
  have hK₀ : IsQCompact (normQNormFamily (EuclideanSpace ℝ (Fin n))) K₀ :=
    isQCompact_normQNormFamily_closedBall hR
  let K : Set X := fX.symm '' K₀
  have hBK : B ⊆ K := by
    intro x hxB
    exact ⟨fX x, hfXB x hxB, fX.symm_apply_apply x⟩
  have hK_tb : IsQTotallyBounded p K :=
    hK₀.isQTotallyBounded.image_of_isQUniformContinuousUniv
      (isQUniformContinuousUniv_canonicalCoordEquiv_symm b)
  have hbi : IsQBiUniformContinuousOn (normQNormFamily (EuclideanSpace ℝ (Fin n))) p
      (K₀.domRestrict fX.symm) :=
    isQBiUniformContinuousOn_domRestrict_of_equiv fX.symm.toEquiv
      (isQUniformContinuousUniv_canonicalCoordEquiv_symm b)
      (isQUniformContinuousUniv_canonicalCoordEquiv b) K₀
  have hK_comp : IsQCompleteSet p K := by
    have hrange : Set.range (K₀.domRestrict fX.symm) = K := Set.range_domRestrict fX.symm K₀
    rw [← hrange]
    exact hbi.isQCompleteSet_range hK₀.isQCompleteSet
  exact ⟨K, hBK, isQCompact_iff.mpr ⟨hK_tb, hK_comp⟩⟩

/-- Every finite-dimensional real q-normed space is locally totally bounded. -/
theorem isLocallyTotallyBounded_of_finiteDimensional [IsQNorm p] [FiniteDimensional ℝ X] :
    IsLocallyTotallyBounded p :=
  (isQLocallyCompact_of_finiteDimensional (p := p)).isLocallyTotallyBounded

/-- Every finite-dimensional real q-normed space is q-complete. -/
theorem isQComplete_of_finiteDimensional [IsQNorm p] [FiniteDimensional ℝ X] :
    IsQComplete p :=
  (isQLocallyCompact_of_finiteDimensional (p := p)).isQComplete

end LocalCompactness

end Papers.arxiv_2606_25236
