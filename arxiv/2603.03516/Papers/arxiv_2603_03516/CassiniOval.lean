module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornel Pintea, "Convex and quasiconvex
   truncations of nonconvex functions", arXiv:2603.03516 (v1), https://arxiv.org/abs/2603.03516v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03516.HessianRegion
public import Papers.arxiv_2603_03516.GradientInjectivity
public import TauCeti.Analysis.Calculus.Morse.Index
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# The Cassini--Bernoulli Quartic Family and Maximal Overlevel Gradient Injectivity

This module formalizes the Cassini--Bernoulli quartic family `cassiniFun a` on
`EuclideanSpace ℝ (Fin 2)` from Sections 3 and 4 of Cornel Pintea, "Convex and quasiconvex
truncations of nonconvex functions" (`arXiv:2603.03516v1`), under standard Lean axioms.

For `a : ℝ`, `cassiniFun a (x, y) = (x ^ 2 + y ^ 2) ^ 2 - 2 * a ^ 2 * (x ^ 2 - y ^ 2)` equals
`‖p - cassiniFocus a‖ ^ 2 * ‖p + cassiniFocus a‖ ^ 2 - a ^ 4`, whose critical zero level set (for
`a ≠ 0`) is the Bernoulli lemniscate and whose nonempty level sets are Cassini ovals. We compute
its gradient, critical set, global minima, Hessian operator, `2 × 2` Hessian matrix and
determinant, Morse nondegeneracy and Morse indices (`0` at `cassiniFocus (±a)` and `1` at `0`),
positive-definite Hessian region `hessPosSet (cassiniFun a)` and its boundary via `cassiniAux`,
and maximum `hMax (cassiniFun a) = 3 * a ^ 4` outside `hessPosSet (cassiniFun a)`.

We then formalize the `3 × 3` bordered Hessian determinant `borderedHessianDet`, prove its exact
factorization on `cassiniFun a`, characterize regular values, sublevel disconnectedness on
`(-a ^ 4, 0)`, and constant-sign level-curve curvature on `(-a ^ 4, 0) ∪ [3 * a ^ 4, +∞)`, show
nonconvexity of all nonempty sublevel sets strictly below `3 * a ^ 4`, and apply `HessianRegion`
to establish `IsTruncatedConvex (cassiniFun a)` and
`sql (cassiniFun a) = scl (cassiniFun a) = hMax (cassiniFun a) = 3 * a ^ 4`. Finally, we apply
`GradientInjectivity` to prove injectivity of `∇ (cassiniFun a)` on
`{p | 3 * a ^ 4 < cassiniFun a p}`, construct explicit gradient-collision pairs showing that
`{p | 3 * a ^ 4 < cassiniFun a p}` is the largest open overlevel set on which `∇ (cassiniFun a)`
is injective (`a ≠ 0`), and verify failure of gradient injectivity on `hessPosSet (cassiniFun a)`.

## Main declarations

* `Papers.arxiv_2603_03516.planePoint`, `Papers.arxiv_2603_03516.cassiniFocus`,
  `Papers.arxiv_2603_03516.cassiniFun`, `Papers.arxiv_2603_03516.cassiniAux`,
  `Papers.arxiv_2603_03516.cassiniFun_eq_dist_sq_mul_sub`,
  `Papers.arxiv_2603_03516.contDiff_cassiniFun`,
  `Papers.arxiv_2603_03516.isNormCoercive_cassiniFun`.
* `Papers.arxiv_2603_03516.gradient_cassiniFun`,
  `Papers.arxiv_2603_03516.criticalSet_cassiniFun`,
  `Papers.arxiv_2603_03516.infVal_cassiniFun`,
  `Papers.arxiv_2603_03516.nuMax_cassiniFun`,
  `Papers.arxiv_2603_03516.det_hessianMatrix_cassiniFun`,
  `Papers.arxiv_2603_03516.hasNondegenerateCriticalPointsOn_cassiniFun`,
  `Papers.arxiv_2603_03516.morseIndex_cassiniFun_focus`,
  `Papers.arxiv_2603_03516.morseIndex_cassiniFun_zero`.
* `Papers.arxiv_2603_03516.hessPosSet_cassiniFun`,
  `Papers.arxiv_2603_03516.frontier_hessPosSet_cassiniFun`,
  `Papers.arxiv_2603_03516.isBounded_compl_hessPosSet_cassiniFun`,
  `Papers.arxiv_2603_03516.not_convex_hessPosSet_cassiniFun`,
  `Papers.arxiv_2603_03516.not_convexOn_cassiniFun`,
  `Papers.arxiv_2603_03516.hMax_cassiniFun`.
* `Papers.arxiv_2603_03516.borderedHessianMatrix`,
  `Papers.arxiv_2603_03516.borderedHessianDet`,
  `Papers.arxiv_2603_03516.borderedHessianDet_cassiniFun`,
  `Papers.arxiv_2603_03516.isRegularValue_cassiniFun_iff`,
  `Papers.arxiv_2603_03516.not_convex_sublevel_cassiniFun_of_lt`,
  `Papers.arxiv_2603_03516.isTruncatedConvex_cassiniFun`,
  `Papers.arxiv_2603_03516.sql_cassiniFun`,
  `Papers.arxiv_2603_03516.scl_cassiniFun`,
  `Papers.arxiv_2603_03516.sql_eq_scl_eq_hMax_cassiniFun`,
  `Papers.arxiv_2603_03516.isCompact_and_convex_sublevel_three_pow_four`.
* `Papers.arxiv_2603_03516.overlevel_scl_cassiniFun_subset_hessPosSet`,
  `Papers.arxiv_2603_03516.injOn_gradient_cassiniFun_overlevel`,
  `Papers.arxiv_2603_03516.cassiniCollisionPoint`,
  `Papers.arxiv_2603_03516.not_injOn_gradient_cassiniFun_of_lt`,
  `Papers.arxiv_2603_03516.injOn_gradient_cassiniFun_setOf_lt_iff`,
  `Papers.arxiv_2603_03516.not_injOn_gradient_hessPosSet_cassiniFun`.

## Source correspondence

* Section 3, Example 3.1 (including equation `curvature`): `cassiniFun`, `cassiniFocus`,
  `cassiniAux`, `cassiniFun_eq_dist_sq_mul_sub`, `gradient_cassiniFun`, `criticalSet_cassiniFun`,
  `infVal_cassiniFun`, `nuMax_cassiniFun`, `det_hessianMatrix_cassiniFun`,
  `hasNondegenerateCriticalPointsOn_cassiniFun`, `morseIndex_cassiniFun_focus`,
  `morseIndex_cassiniFun_zero`, `hessPosSet_cassiniFun`, `hessPosSet_cassiniFun_eq_cassiniAux`,
  `frontier_hessPosSet_cassiniFun`, `isBounded_compl_hessPosSet_cassiniFun`,
  `not_convex_hessPosSet_cassiniFun`, `hMax_cassiniFun`, `borderedHessianDet_cassiniFun`,
  `isRegularValue_cassiniFun_iff`, `not_isPreconnected_sublevel_cassiniFun`,
  `regular_nonempty_constSign_borderedHessianDet_iff`, `not_convex_sublevel_cassiniFun_of_lt`,
  `isTruncatedConvex_cassiniFun`, `sql_cassiniFun`, `scl_cassiniFun`,
  `sql_eq_scl_eq_hMax_cassiniFun`, `isCompact_and_convex_sublevel_three_pow_four`.
* Section 4, Remark 4.2 (Cassini specialization): `overlevel_scl_cassiniFun_subset_hessPosSet`,
  `not_injOn_gradient_hessPosSet_cassiniFun`.
* Section 4, Example 4.1 (`ex05.02.2026.1`): `injOn_gradient_cassiniFun_overlevel`,
  `cassiniCollisionPoint`, `cassiniFun_cassiniCollisionPoint`,
  `gradient_cassiniCollisionPoint`, `not_injOn_gradient_cassiniFun_of_lt`,
  `injOn_gradient_cassiniFun_setOf_lt_iff`.

## Formalization Notes

None (for `a = 0`, `cassiniFun 0 p = ‖p‖ ^ 4` is strictly convex with unique critical point `0` and
`sql = scl = hMax = 0 = 3 * 0 ^ 4`; statements depending on distinct foci `(-a, 0) ≠ (a, 0)` make
the nonzero parameter assumption `a ≠ 0` explicit).
-/

public section

namespace Papers.arxiv_2603_03516

open Filter InnerProductSpace Set Topology
open scoped Gradient Matrix

/-! ### Plane coordinates and the Cassini--Bernoulli quartic family -/

section PlaneAndCassiniDefs

/-- Coordinate constructor `(x, y) ↦ WithLp.toLp 2 ![x, y]` in `EuclideanSpace ℝ (Fin 2)`. -/
def planePoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

theorem planePoint_def (x y : ℝ) : planePoint x y = WithLp.toLp 2 ![x, y] := (rfl)

@[simp, grind =]
theorem planePoint_apply_zero (x y : ℝ) : planePoint x y 0 = x := (rfl)

@[simp, grind =]
theorem planePoint_apply_one (x y : ℝ) : planePoint x y 1 = y := (rfl)

@[simp, grind =]
theorem planePoint_zero_zero : planePoint 0 0 = 0 := by ext i; fin_cases i <;> rfl

/-- Reconstructing any point `p : EuclideanSpace ℝ (Fin 2)` from its two coordinates. -/
theorem planePoint_eta (p : EuclideanSpace ℝ (Fin 2)) : planePoint (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl

/-- Coordinate equality criterion for `planePoint`. -/
theorem planePoint_eq_iff {x₁ y₁ x₂ y₂ : ℝ} :
    planePoint x₁ y₁ = planePoint x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h,
    by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; rfl

theorem planePoint_add (x₁ y₁ x₂ y₂ : ℝ) :
    planePoint x₁ y₁ + planePoint x₂ y₂ = planePoint (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> rfl

theorem planePoint_sub (x₁ y₁ x₂ y₂ : ℝ) :
    planePoint x₁ y₁ - planePoint x₂ y₂ = planePoint (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> rfl

theorem planePoint_neg (x y : ℝ) : -planePoint x y = planePoint (-x) (-y) := by
  ext i; fin_cases i <;> rfl

theorem planePoint_smul (t x y : ℝ) : t • planePoint x y = planePoint (t * x) (t * y) := by
  ext i; fin_cases i <;> rfl

private lemma norm_sq_euclidean_two (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

/-- Squared Euclidean norm formula `‖planePoint x y‖ ^ 2 = x ^ 2 + y ^ 2`. -/
theorem norm_sq_planePoint (x y : ℝ) : ‖planePoint x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_euclidean_two, planePoint_apply_zero, planePoint_apply_one]

/-- Euclidean inner product of two `planePoint` vectors. -/
theorem inner_planePoint (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪planePoint x₁ y₁, planePoint x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  change x₂ * x₁ + y₂ * y₁ = x₁ * x₂ + y₁ * y₂; ring

/-- The focal point `(a, 0)` of the Cassini--Bernoulli family in `EuclideanSpace ℝ (Fin 2)`. -/
def cassiniFocus (a : ℝ) : EuclideanSpace ℝ (Fin 2) := planePoint a 0

theorem cassiniFocus_def (a : ℝ) : cassiniFocus a = planePoint a 0 := (rfl)

@[simp, grind =]
theorem cassiniFocus_apply_zero (a : ℝ) : cassiniFocus a 0 = a := (rfl)

@[simp, grind =]
theorem cassiniFocus_apply_one (a : ℝ) : cassiniFocus a 1 = 0 := (rfl)

@[simp, grind =]
theorem cassiniFocus_zero : cassiniFocus 0 = 0 := planePoint_zero_zero

theorem neg_cassiniFocus (a : ℝ) : -cassiniFocus a = cassiniFocus (-a) := by
  rw [cassiniFocus_def, cassiniFocus_def, planePoint_neg, neg_zero]

/-- The Cassini--Bernoulli quartic polynomial
`f_a(x, y) = (x ^ 2 + y ^ 2) ^ 2 - 2 * a ^ 2 * (x ^ 2 - y ^ 2)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def cassiniFun (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 - 2 * a ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2)

theorem cassiniFun_def (a : ℝ) :
    cassiniFun a = fun p : EuclideanSpace ℝ (Fin 2) ↦
      ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 - 2 * a ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2) := (rfl)

@[simp, grind =]
theorem cassiniFun_apply (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    cassiniFun a p = ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 - 2 * a ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2) := (rfl)

/-- Formula for `cassiniFun a` on `planePoint x y`. -/
theorem cassiniFun_planePoint (a x y : ℝ) :
    cassiniFun a (planePoint x y) = (x ^ 2 + y ^ 2) ^ 2 - 2 * a ^ 2 * (x ^ 2 - y ^ 2) := (rfl)

/-- The auxiliary quartic polynomial
`g_b(x, y) = (x ^ 2 + y ^ 2) ^ 2 + 2 * b ^ 2 * (x ^ 2 - y ^ 2)` parameterizing the Hessian
positivity locus of `cassiniFun a` at `b = a / √3`. -/
noncomputable def cassiniAux (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 + 2 * b ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2)

theorem cassiniAux_def (b : ℝ) :
    cassiniAux b = fun p : EuclideanSpace ℝ (Fin 2) ↦
      ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 + 2 * b ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2) := (rfl)

@[simp, grind =]
theorem cassiniAux_apply (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    cassiniAux b p = ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 + 2 * b ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2) := (rfl)

theorem cassiniAux_planePoint (b x y : ℝ) :
    cassiniAux b (planePoint x y) = (x ^ 2 + y ^ 2) ^ 2 + 2 * b ^ 2 * (x ^ 2 - y ^ 2) := (rfl)

/-- Squared-distance factorization of the Cassini--Bernoulli polynomial in terms of the foci
`cassiniFocus a = (a, 0)` and `-cassiniFocus a = (-a, 0)`. -/
theorem cassiniFun_eq_dist_sq_mul_sub (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    cassiniFun a p = ‖p - cassiniFocus a‖ ^ 2 * ‖p + cassiniFocus a‖ ^ 2 - a ^ 4 := by
  rw [norm_sq_euclidean_two, norm_sq_euclidean_two]
  simp only [cassiniFun_apply, PiLp.sub_apply, PiLp.add_apply, cassiniFocus_apply_zero,
    cassiniFocus_apply_one]; ring

/-- Sum-of-squares decomposition showing `cassiniFun a p ≥ -a ^ 4` with equality at `(±a, 0)`. -/
theorem cassiniFun_eq_sq_add_sq_sub (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    cassiniFun a p = ((p 0) ^ 2 + (p 1) ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * (p 1) ^ 2 - a ^ 4 := by
  rw [cassiniFun_apply]; ring

theorem cassiniFun_neg_param (a : ℝ) : cassiniFun (-a) = cassiniFun a := by
  ext p; simp [cassiniFun_apply]

theorem cassiniFun_neg (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    cassiniFun a (-p) = cassiniFun a p := by simp [cassiniFun_apply]

theorem cassiniFun_zero_point (a : ℝ) : cassiniFun a 0 = 0 := by simp [cassiniFun_apply]

theorem cassiniFun_cassiniFocus (a : ℝ) : cassiniFun a (cassiniFocus a) = -a ^ 4 := by
  simp [cassiniFun_apply]; ring

theorem cassiniFun_cassiniFocus_neg (a : ℝ) : cassiniFun a (cassiniFocus (-a)) = -a ^ 4 := by
  simp [cassiniFun_apply]; ring

theorem cassiniFun_zero_param (p : EuclideanSpace ℝ (Fin 2)) : cassiniFun 0 p = ‖p‖ ^ 4 := by
  rw [cassiniFun_apply, show ‖p‖ ^ 4 = (‖p‖ ^ 2) ^ 2 by ring, norm_sq_euclidean_two]; ring

/-- Smoothness (`C^∞`) of `cassiniFun a` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_cassiniFun (a : ℝ) : ContDiff ℝ ⊤ (cassiniFun a) := by
  let ℓ₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let ℓ₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hfun : cassiniFun a = fun p ↦
      ((ℓ₀ p) ^ 2 + (ℓ₁ p) ^ 2) ^ 2 - 2 * a ^ 2 * ((ℓ₀ p) ^ 2 - (ℓ₁ p) ^ 2) := rfl
  rw [hfun]
  exact (((ℓ₀.contDiff.pow 2).add (ℓ₁.contDiff.pow 2)).pow 2).sub
    (contDiff_const.mul ((ℓ₀.contDiff.pow 2).sub (ℓ₁.contDiff.pow 2)))

/-- Norm coercivity `cassiniFun a p → +∞` as `‖p‖ → +∞`. -/
theorem isNormCoercive_cassiniFun (a : ℝ) : IsNormCoercive (cassiniFun a) := by
  rw [isNormCoercive_iff]; intro M
  let K : ℝ := max 0 (M + a ^ 4)
  refine ⟨max 1 (a ^ 2 + K + 1), fun p hp ↦ ?_⟩
  have hp1 : 1 ≤ ‖p‖ := (le_max_left _ _).trans hp
  have hpR : a ^ 2 + K + 1 ≤ ‖p‖ := (le_max_right _ _).trans hp
  have hr2 : a ^ 2 + K + 1 ≤ (p 0) ^ 2 + (p 1) ^ 2 := by
    rw [← norm_sq_euclidean_two]; nlinarith
  rw [cassiniFun_eq_sq_add_sq_sub]
  nlinarith [le_max_left 0 (M + a ^ 4), le_max_right 0 (M + a ^ 4), sq_nonneg (a * p 1)]

/-- The supremum of `cassiniFun a` over `EuclideanSpace ℝ (Fin 2)` is `⊤`. -/
theorem supVal_cassiniFun (a : ℝ) : supVal (cassiniFun a) = ⊤ := by
  refine supVal_eq_top_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
  obtain ⟨R, hR⟩ := isNormCoercive_iff.1 (isNormCoercive_cassiniFun a) (M + 1)
  let t : ℝ := max R 0 + 1
  have ht_pos : 0 < t := by positivity
  have ht_norm : R ≤ ‖planePoint t 0‖ := by
    have hnsq : ‖planePoint t 0‖ ^ 2 = t ^ 2 := by rw [norm_sq_planePoint]; ring
    have hnorm : ‖planePoint t 0‖ = t := by nlinarith [norm_nonneg (planePoint t 0)]
    rw [hnorm]; linarith [le_max_left R 0]
  linarith [hR (planePoint t 0) ht_norm, hM ⟨planePoint t 0, rfl⟩]

end PlaneAndCassiniDefs

/-! ### Gradient, critical set, global minima, Hessian matrix, and Morse indices -/

section GradientHessianAndMorse

private lemma proj_apply_two (i : Fin 2) (q : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) q = q i := rfl

/-- Pointwise `HasGradientAt` formula for `cassiniFun a`. -/
theorem hasGradientAt_cassiniFun (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (cassiniFun a)
      (planePoint (4 * p 0 * ((p 0) ^ 2 + (p 1) ^ 2 - a ^ 2))
        (4 * p 1 * ((p 0) ^ 2 + (p 1) ^ 2 + a ^ 2))) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let ℓ₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let ℓ₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hx := ℓ₀.hasFDerivAt (x := p)
  have hy := ℓ₁.hasFDerivAt (x := p)
  have hx2 := hx.mul hx
  have hy2 := hy.mul hy
  have hsum := hx2.add hy2
  have hdiff := hx2.sub hy2
  have htot := (hsum.mul hsum).sub (hdiff.const_mul (2 * a ^ 2))
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)).congr_fderiv ?_
  · simp only [cassiniFun_apply, Pi.sub_apply, Pi.mul_apply, Pi.add_apply,
      proj_apply_two, ℓ₀, ℓ₁]; ring
  · ext v
    rw [toDual_apply_apply, ← planePoint_eta v, inner_planePoint]
    simp only [sub_apply, add_apply, smul_apply, Pi.add_apply, Pi.mul_apply, proj_apply_two,
      planePoint_apply_zero, planePoint_apply_one, smul_eq_mul, ℓ₀, ℓ₁]
    ring

/-- Explicit gradient formula for `cassiniFun a` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem gradient_cassiniFun (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ∇ (cassiniFun a) p =
      planePoint (4 * p 0 * ((p 0) ^ 2 + (p 1) ^ 2 - a ^ 2))
        (4 * p 1 * ((p 0) ^ 2 + (p 1) ^ 2 + a ^ 2)) :=
  (hasGradientAt_cassiniFun a p).gradient

/-- At `a = 0`, the critical set of `cassiniFun 0` is `{0}`. -/
theorem criticalSet_cassiniFun_zero : criticalSet (cassiniFun 0) = {0} := by
  ext p
  rw [mem_criticalSet_iff, gradient_cassiniFun, ← planePoint_zero_zero, planePoint_eq_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun hp ↦ by subst hp; simp⟩
  have hsum_sq : ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 = 0 := by
    linear_combination (p 0 * h0 + p 1 * h1) / 4
  have hr0 : (p 0) ^ 2 + (p 1) ^ 2 = 0 := sq_eq_zero_iff.1 hsum_sq
  have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  rw [← planePoint_eta p, hp0, hp1, planePoint_zero_zero]

/-- For `a ≠ 0`, `criticalSet (cassiniFun a)` consists of `(-a, 0)`, `(0, 0)`, and `(a, 0)`. -/
theorem criticalSet_cassiniFun {a : ℝ} (ha : a ≠ 0) :
    criticalSet (cassiniFun a) = {cassiniFocus (-a), 0, cassiniFocus a} := by
  ext p
  rw [mem_criticalSet_iff, gradient_cassiniFun, ← planePoint_zero_zero, planePoint_eq_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hy⟩ ↦ ?_, ?_⟩
  · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    have hpos : 0 < (p 0) ^ 2 + (p 1) ^ 2 + a ^ 2 := by positivity
    have hp1 : p 1 = 0 := by nlinarith
    rw [hp1] at hx
    have hfac : p 0 * (p 0 + a) * (p 0 - a) = 0 := by nlinarith
    rcases mul_eq_zero.1 hfac with h0a | hpa
    · rcases mul_eq_zero.1 h0a with hp0 | hna
      · right; left; rw [← planePoint_eta p, hp0, hp1, planePoint_zero_zero]
      · left; rw [← planePoint_eta p, show p 0 = -a by linarith, hp1, cassiniFocus_def]
    · right; right; rw [← planePoint_eta p, show p 0 = a by linarith, hp1, cassiniFocus_def]
  · rintro (rfl | rfl | rfl) <;> simp [cassiniFocus_def, planePoint_zero_zero]

/-- For every `a : ℝ`, `criticalSet (cassiniFun a)` is bounded. -/
theorem isBounded_criticalSet_cassiniFun (a : ℝ) :
    Bornology.IsBounded (criticalSet (cassiniFun a)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [criticalSet_cassiniFun_zero]; exact Bornology.isBounded_singleton
  · rw [criticalSet_cassiniFun ha]; exact ((Set.finite_singleton _).insert _ |>.insert _).isBounded

/-- Global lower bound `-a ^ 4 ≤ cassiniFun a p` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem neg_pow_four_le_cassiniFun (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    -a ^ 4 ≤ cassiniFun a p := by
  rw [cassiniFun_eq_sq_add_sq_sub]
  nlinarith [sq_nonneg ((p 0) ^ 2 + (p 1) ^ 2 - a ^ 2), sq_nonneg (a * p 1)]

/-- Both focal points `cassiniFocus (-a)` and `cassiniFocus a` are global minimizers of
`cassiniFun a`. -/
theorem isMinOn_cassiniFocus (a : ℝ) :
    IsMinOn (cassiniFun a) Set.univ (cassiniFocus (-a)) ∧
      IsMinOn (cassiniFun a) Set.univ (cassiniFocus a) :=
  ⟨fun p _ ↦ by
      change _ ≤ _; rw [cassiniFun_cassiniFocus_neg]; exact neg_pow_four_le_cassiniFun a p,
    fun p _ ↦ by
      change _ ≤ _; rw [cassiniFun_cassiniFocus]; exact neg_pow_four_le_cassiniFun a p⟩

/-- For `a ≠ 0`, `cassiniFun a p = -a ^ 4` if and only if `p` is one of the two foci `(±a, 0)`. -/
theorem cassiniFun_eq_neg_pow_four_iff {a : ℝ} (ha : a ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    cassiniFun a p = -a ^ 4 ↔ p = cassiniFocus (-a) ∨ p = cassiniFocus a := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [cassiniFun_eq_sq_add_sq_sub] at h
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    have hp1 : p 1 = 0 := sq_eq_zero_iff.1
      (by nlinarith [sq_nonneg ((p 0) ^ 2 + (p 1) ^ 2 - a ^ 2), sq_nonneg (p 1)])
    have hp0_sq : (p 0) ^ 2 = a ^ 2 := by
      nlinarith [sq_nonneg ((p 0) ^ 2 + (p 1) ^ 2 - a ^ 2)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hp0_sq with hp0 | hp0
    · right; rw [← planePoint_eta p, hp0, hp1, cassiniFocus_def]
    · left; rw [← planePoint_eta p, hp0, hp1, cassiniFocus_def]
  · rintro (rfl | rfl)
    · exact cassiniFun_cassiniFocus_neg a
    · exact cassiniFun_cassiniFocus a

/-- Extended-real global infimum `infVal (cassiniFun a) = -a ^ 4`. -/
theorem infVal_cassiniFun (a : ℝ) : infVal (cassiniFun a) = ((-a ^ 4 : ℝ) : EReal) := by
  rw [(infVal_eq_coe_of_isMinOn (isMinOn_cassiniFocus a).2).2, cassiniFun_cassiniFocus]

/-- Extended-real critical-set maximum `nuMax (cassiniFun a) = 0` for all `a : ℝ`. -/
theorem nuMax_cassiniFun (a : ℝ) : nuMax (cassiniFun a) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [nuMax_def, criticalSet_cassiniFun_zero]; simp
  · refine le_antisymm ?_ ?_
    · rw [nuMax_def, criticalSet_cassiniFun ha]; refine sSup_le ?_
      rintro _ ⟨p, hp, rfl⟩
      rcases hp with rfl | rfl | rfl
      · dsimp only; rw [cassiniFun_cassiniFocus_neg]
        exact EReal.coe_le_coe_iff.2 (by nlinarith [sq_nonneg (a ^ 2)])
      · simp
      · dsimp only; rw [cassiniFun_cassiniFocus]
        exact EReal.coe_le_coe_iff.2 (by nlinarith [sq_nonneg (a ^ 2)])
    · have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ criticalSet (cassiniFun a) := by
        rw [criticalSet_cassiniFun ha]; simp
      simpa using coe_le_nuMax_of_mem_criticalSet h0

/-- Explicit formula for `TauCeti.hessianOperator (cassiniFun a) p v` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem hessianOperator_cassiniFun_apply (a : ℝ) (p v : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.hessianOperator (cassiniFun a) p v =
      planePoint ((12 * (p 0) ^ 2 + 4 * (p 1) ^ 2 - 4 * a ^ 2) * v 0 + 8 * p 0 * p 1 * v 1)
        (8 * p 0 * p 1 * v 0 + (4 * (p 0) ^ 2 + 12 * (p 1) ^ 2 + 4 * a ^ 2) * v 1) := by
  let ℓ₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let ℓ₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := planePoint 1 0
  let e₁ : EuclideanSpace ℝ (Fin 2) := planePoint 0 1
  let d₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (12 * (p 0) ^ 2 + 4 * (p 1) ^ 2 - 4 * a ^ 2) • ℓ₀ + (8 * p 0 * p 1) • ℓ₁
  let d₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (8 * p 0 * p 1) • ℓ₀ + (4 * (p 0) ^ 2 + 12 * (p 1) ^ 2 + 4 * a ^ 2) • ℓ₁
  let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    d₀.smulRight e₀ + d₁.smulRight e₁
  have hx := ℓ₀.hasFDerivAt (x := p)
  have hy := ℓ₁.hasFDerivAt (x := p)
  have hx2 := hx.mul hx
  have hy2 := hy.mul hy
  have hg₀ : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ 4 * q 0 * ((q 0) ^ 2 + (q 1) ^ 2 - a ^ 2)) d₀ p := by
    have hraw := (((hx2.mul hx).const_mul 4).add ((hx.mul hy2).const_mul 4)).sub
      (hx.const_mul (4 * a ^ 2))
    refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)).congr_fderiv ?_
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, proj_apply_two, ℓ₀, ℓ₁]; ring
    · ext w
      simp only [d₀, ℓ₀, ℓ₁, sub_apply, add_apply, smul_apply, Pi.mul_apply,
        proj_apply_two, smul_eq_mul]; ring
  have hg₁ : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ 4 * q 1 * ((q 0) ^ 2 + (q 1) ^ 2 + a ^ 2)) d₁ p := by
    have hraw := (((hx2.mul hy).const_mul 4).add ((hy2.mul hy).const_mul 4)).add
      (hy.const_mul (4 * a ^ 2))
    refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)).congr_fderiv ?_
    · simp only [Pi.add_apply, Pi.mul_apply, proj_apply_two, ℓ₀, ℓ₁]; ring
    · ext w
      simp only [d₁, ℓ₀, ℓ₁, add_apply, smul_apply, Pi.mul_apply,
        proj_apply_two, smul_eq_mul]; ring
  have hgrad_fd : HasFDerivAt (∇ (cassiniFun a)) H p := by
    refine ((hg₀.smul_const e₀).add (hg₁.smul_const e₁)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ ?_)
    rw [gradient_cassiniFun]; ext i; fin_cases i <;> simp [e₀, e₁]
  have hH_eq : TauCeti.hessianOperator (cassiniFun a) p = H :=
    (((contDiff_cassiniFun a).of_le le_top).contDiffAt (x := p)).hasFDerivAt_gradient.unique
      hgrad_fd
  rw [hH_eq]; ext i; fin_cases i <;> simp [H, d₀, d₁, e₀, e₁, ℓ₀, ℓ₁]

/-- Explicit Hessian quadratic form of `cassiniFun a` at `p`. -/
theorem inner_hessianOperator_cassiniFun (a : ℝ) (p v : EuclideanSpace ℝ (Fin 2)) :
    ⟪TauCeti.hessianOperator (cassiniFun a) p v, v⟫_ℝ =
      (12 * (p 0) ^ 2 + 4 * (p 1) ^ 2 - 4 * a ^ 2) * (v 0) ^ 2 +
        16 * p 0 * p 1 * v 0 * v 1 +
        (4 * (p 0) ^ 2 + 12 * (p 1) ^ 2 + 4 * a ^ 2) * (v 1) ^ 2 := by
  conv_lhs => rw [hessianOperator_cassiniFun_apply, ← planePoint_eta v, inner_planePoint]
  simp only [planePoint_apply_zero, planePoint_apply_one]; ring

@[simp]
theorem hessianMatrix_cassiniFun_zero_zero (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix (cassiniFun a) p 0 0 = 12 * (p 0) ^ 2 + 4 * (p 1) ^ 2 - 4 * a ^ 2 := by
  rw [hessianMatrix_def, LinearMap.toMatrix_apply]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
    hessianOperator_cassiniFun_apply]

@[simp]
theorem hessianMatrix_cassiniFun_zero_one (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix (cassiniFun a) p 0 1 = 8 * p 0 * p 1 := by
  rw [hessianMatrix_def, LinearMap.toMatrix_apply]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
    hessianOperator_cassiniFun_apply]

@[simp]
theorem hessianMatrix_cassiniFun_one_zero (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix (cassiniFun a) p 1 0 = 8 * p 0 * p 1 := by
  rw [hessianMatrix_def, LinearMap.toMatrix_apply]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
    hessianOperator_cassiniFun_apply]

@[simp]
theorem hessianMatrix_cassiniFun_one_one (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix (cassiniFun a) p 1 1 = 4 * (p 0) ^ 2 + 12 * (p 1) ^ 2 + 4 * a ^ 2 := by
  rw [hessianMatrix_def, LinearMap.toMatrix_apply]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
    hessianOperator_cassiniFun_apply]

/-- Determinant formula for the `2 × 2` Hessian matrix of `cassiniFun a` at `p`. -/
theorem det_hessianMatrix_cassiniFun (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (hessianMatrix (cassiniFun a) p).det =
      16 * (3 * ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 + 2 * a ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2) - a ^ 4) := by
  rw [Matrix.det_fin_two, hessianMatrix_cassiniFun_zero_zero, hessianMatrix_cassiniFun_zero_one,
    hessianMatrix_cassiniFun_one_zero, hessianMatrix_cassiniFun_one_one]; ring

/-- At both foci `cassiniFocus (-a)` and `cassiniFocus a`, the `2 × 2` Hessian matrix of
`cassiniFun a` is `(8 * a ^ 2) • 1`. -/
theorem hessianMatrix_cassiniFun_focus (a : ℝ) :
    hessianMatrix (cassiniFun a) (cassiniFocus (-a)) = (8 * a ^ 2) • 1 ∧
      hessianMatrix (cassiniFun a) (cassiniFocus a) = (8 * a ^ 2) • 1 := by
  refine ⟨?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring)

/-- For `a ≠ 0`, both foci `cassiniFocus (-a)` and `cassiniFocus a` belong to
`hessPosSet (cassiniFun a) ∩ criticalSet (cassiniFun a)`. -/
theorem cassiniFocus_mem_hessPosSet_inter_criticalSet {a : ℝ} (ha : a ≠ 0) :
    cassiniFocus (-a) ∈ hessPosSet (cassiniFun a) ∩ criticalSet (cassiniFun a) ∧
      cassiniFocus a ∈ hessPosSet (cassiniFun a) ∩ criticalSet (cassiniFun a) := by
  have hmem : ∀ s : ℝ, s ^ 2 = 1 →
      cassiniFocus (s * a) ∈ hessPosSet (cassiniFun a) ∩ criticalSet (cassiniFun a) := by
    intro s hs
    have hsa_sq : (s * a) ^ 2 = a ^ 2 := by rw [mul_pow, hs, one_mul]
    refine ⟨mem_hessPosSet_iff.2 fun v hv ↦ ?_, ?_⟩
    · rw [inner_hessianOperator_cassiniFun]
      simp only [cassiniFocus_apply_zero, cassiniFocus_apply_one, hsa_sq]
      have hv_pos : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by
        rw [← norm_sq_euclidean_two]; exact pow_pos (norm_pos_iff.2 hv) 2
      nlinarith [sq_pos_of_ne_zero ha]
    · rw [mem_criticalSet_iff, gradient_cassiniFun]; simp [hsa_sq, planePoint_zero_zero]
  exact ⟨by simpa using hmem (-1) (by norm_num), by simpa using hmem 1 (by norm_num)⟩

/-- At the origin `0` (`a ≠ 0`), `(hessianMatrix (cassiniFun a) 0).det = -16 * a ^ 4 < 0` and
`0 ∉ hessNonnegSet (cassiniFun a)`. -/
theorem zero_notMem_hessNonnegSet_cassiniFun {a : ℝ} (ha : a ≠ 0) :
    (hessianMatrix (cassiniFun a) 0).det = -16 * a ^ 4 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ hessNonnegSet (cassiniFun a) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ hessPosSet (cassiniFun a) := by
  have hdet : (hessianMatrix (cassiniFun a) 0).det = -16 * a ^ 4 := by
    rw [det_hessianMatrix_cassiniFun]; simp
  have hnot_nn : (0 : EuclideanSpace ℝ (Fin 2)) ∉ hessNonnegSet (cassiniFun a) := by
    rw [mem_hessNonnegSet_iff]; intro h
    have h1 := h (planePoint 1 0)
    rw [inner_hessianOperator_cassiniFun] at h1
    simp only [PiLp.zero_apply, planePoint_apply_zero, planePoint_apply_one] at h1
    linarith [sq_pos_of_ne_zero ha]
  exact ⟨hdet, hnot_nn, fun hp ↦ hnot_nn (hessPosSet_subset_hessNonnegSet _ hp)⟩

/-- For `a ≠ 0`, the origin `0` is a nondegenerate critical point of `cassiniFun a`. -/
theorem isNondegenerateCriticalPoint_cassiniFun_zero {a : ℝ} (ha : a ≠ 0) :
    TauCeti.IsNondegenerateCriticalPoint (cassiniFun a) 0 := by
  rw [TauCeti.isNondegenerateCriticalPoint_iff_separatingLeft]
  have hf2 : ContDiff ℝ 2 (cassiniFun a) := (contDiff_cassiniFun a).of_le le_top
  have h0_crit : fderiv ℝ (cassiniFun a) 0 = 0 := by
    rw [← mem_criticalSet_iff_fderiv_eq_zero, criticalSet_cassiniFun ha]; simp
  refine ⟨hf2.contDiffAt, h0_crit, fun v hv ↦ ?_⟩
  have hH0 : TauCeti.hessianOperator (cassiniFun a) 0 v = 0 :=
    inner_self_eq_zero.1 (by rw [TauCeti.inner_hessianOperator_left]; exact hv _)
  rw [hessianOperator_cassiniFun_apply, ← planePoint_zero_zero, planePoint_eq_iff] at hH0
  simp only [planePoint_apply_zero, planePoint_apply_one] at hH0
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hv0 : v 0 = 0 := by nlinarith [hH0.1]
  have hv1 : v 1 = 0 := by nlinarith [hH0.2]
  rw [← planePoint_eta v, hv0, hv1, planePoint_zero_zero]

/-- For `a ≠ 0`, `cassiniFun a` has nondegenerate critical points throughout `Set.univ`. -/
theorem hasNondegenerateCriticalPointsOn_cassiniFun {a : ℝ} (ha : a ≠ 0) :
    TauCeti.HasNondegenerateCriticalPointsOn (cassiniFun a) Set.univ := by
  rw [TauCeti.hasNondegenerateCriticalPointsOn_iff]
  intro p _ hp_fd
  have hf2 : ContDiff ℝ 2 (cassiniFun a) := (contDiff_cassiniFun a).of_le le_top
  have hH_nd := TauCeti.hasNondegenerateCriticalPointsOn_iff.1
    (hasNondegenerateCriticalPointsOn_hessPosSet hf2)
  have hp_crit : p ∈ criticalSet (cassiniFun a) := mem_criticalSet_iff_fderiv_eq_zero.2 hp_fd
  rw [criticalSet_cassiniFun ha] at hp_crit
  rcases hp_crit with rfl | rfl | rfl
  · exact hH_nd (cassiniFocus_mem_hessPosSet_inter_criticalSet ha).1.1 hp_fd
  · exact isNondegenerateCriticalPoint_cassiniFun_zero ha
  · exact hH_nd (cassiniFocus_mem_hessPosSet_inter_criticalSet ha).2.1 hp_fd

/-- For `a ≠ 0`, both foci `cassiniFocus (-a)` and `cassiniFocus a` have Morse index `0` and are
strict local minima of `cassiniFun a`. -/
theorem morseIndex_cassiniFun_focus {a : ℝ} (ha : a ≠ 0) :
    TauCeti.morseIndex (cassiniFun a) (cassiniFocus (-a)) = 0 ∧
      TauCeti.morseIndex (cassiniFun a) (cassiniFocus a) = 0 ∧
      IsStrictLocalMin (cassiniFun a) (cassiniFocus (-a)) ∧
      IsStrictLocalMin (cassiniFun a) (cassiniFocus a) := by
  have hf2 : ContDiff ℝ 2 (cassiniFun a) := (contDiff_cassiniFun a).of_le le_top
  obtain ⟨hL, hR⟩ := cassiniFocus_mem_hessPosSet_inter_criticalSet ha
  have hposDef : ∀ q : EuclideanSpace ℝ (Fin 2), q ∈ hessPosSet (cassiniFun a) →
      (TauCeti.hessianQuadraticForm (cassiniFun a) q).PosDef := fun q hq v hv ↦ by
    rw [TauCeti.hessianQuadraticForm_apply, ← TauCeti.inner_hessianOperator_left]
    exact mem_hessPosSet_iff.1 hq v hv
  exact ⟨TauCeti.morseIndex_eq_zero_of_posDef (hposDef _ hL.1),
    TauCeti.morseIndex_eq_zero_of_posDef (hposDef _ hR.1),
    (isStrictLocalMin_and_isolated_of_mem_criticalSet_inter_hessPosSet hf2 ⟨hL.2, hL.1⟩).1,
    (isStrictLocalMin_and_isolated_of_mem_criticalSet_inter_hessPosSet hf2 ⟨hR.2, hR.1⟩).1⟩

/-- For `a ≠ 0`, the saddle critical point `0` of `cassiniFun a` has Morse index `1`. -/
theorem morseIndex_cassiniFun_zero {a : ℝ} (ha : a ≠ 0) :
    TauCeti.morseIndex (cassiniFun a) 0 = 1 := by
  have hsum :=
    (isNondegenerateCriticalPoint_cassiniFun_zero ha).morseIndex_neg_add_morseIndex_eq_finrank
  rw [finrank_euclideanSpace_fin] at hsum
  let swapLin : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ planePoint (v 1) (v 0)
      map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> rfl
      invFun := fun v ↦ planePoint (v 1) (v 0)
      left_inv := fun v ↦ by simp [planePoint_eta]
      right_inv := fun v ↦ by simp [planePoint_eta] }
  have hQ_eq : TauCeti.hessianQuadraticForm (-(cassiniFun a)) 0 =
      (TauCeti.hessianQuadraticForm (cassiniFun a) 0).comp swapLin.toLinearMap := by
    ext v
    rw [TauCeti.hessianQuadraticForm_neg, neg_apply, QuadraticMap.comp_apply,
      TauCeti.hessianQuadraticForm_apply, TauCeti.hessianQuadraticForm_apply,
      ← TauCeti.inner_hessianOperator_left, ← TauCeti.inner_hessianOperator_left,
      inner_hessianOperator_cassiniFun, inner_hessianOperator_cassiniFun]
    change -((12 * (0 : ℝ) ^ 2 + 4 * 0 ^ 2 - 4 * a ^ 2) * (v 0) ^ 2 + 16 * 0 * 0 * v 0 * v 1 +
        (4 * 0 ^ 2 + 12 * 0 ^ 2 + 4 * a ^ 2) * (v 1) ^ 2) =
      (12 * (0 : ℝ) ^ 2 + 4 * 0 ^ 2 - 4 * a ^ 2) * (v 1) ^ 2 + 16 * 0 * 0 * v 1 * v 0 +
        (4 * 0 ^ 2 + 12 * 0 ^ 2 + 4 * a ^ 2) * (v 0) ^ 2
    ring
  have hequiv : QuadraticMap.Equivalent (TauCeti.hessianQuadraticForm (-(cassiniFun a)) 0)
      (TauCeti.hessianQuadraticForm (cassiniFun a) 0) := by
    rw [hQ_eq]; exact ⟨(QuadraticMap.isometryEquivOfCompLinearEquiv _ swapLin).symm⟩
  have hind_eq : TauCeti.morseIndex (-(cassiniFun a)) 0 = TauCeti.morseIndex (cassiniFun a) 0 := by
    rw [TauCeti.morseIndex_def, TauCeti.morseIndex_def]; exact hequiv.sigNeg_eq
  omega

end GradientHessianAndMorse

/-! ### Characterization of `hessPosSet (cassiniFun a)`, nonconvexity, and `hMax = 3 * a ^ 4` -/

section HessianRegionAndHMax

/-- At `a = 0`, `hessPosSet (cassiniFun 0) = {p | p ≠ 0}`. -/
theorem hessPosSet_cassiniFun_zero :
    hessPosSet (cassiniFun 0) = {p : EuclideanSpace ℝ (Fin 2) | p ≠ 0} := by
  ext p; rw [mem_hessPosSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun hp hp0 ↦ ?_, fun hp v hv ↦ ?_⟩
  · subst hp0
    have h1 := hp (planePoint 1 0) (fun h ↦ by simpa using congrArg (fun z ↦ z 0) h)
    rw [inner_hessianOperator_cassiniFun] at h1; simp at h1
  · rw [inner_hessianOperator_cassiniFun]
    have hp_pos : 0 < (p 0) ^ 2 + (p 1) ^ 2 := by
      rw [← norm_sq_euclidean_two]; exact pow_pos (norm_pos_iff.2 hp) 2
    have hv_pos : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [← norm_sq_euclidean_two]; exact pow_pos (norm_pos_iff.2 hv) 2
    have hid : (12 * (p 0) ^ 2 + 4 * (p 1) ^ 2 - 4 * (0 : ℝ) ^ 2) * (v 0) ^ 2 +
        16 * p 0 * p 1 * v 0 * v 1 +
        (4 * (p 0) ^ 2 + 12 * (p 1) ^ 2 + 4 * (0 : ℝ) ^ 2) * (v 1) ^ 2 =
        4 * (((p 0) ^ 2 + (p 1) ^ 2) * ((v 0) ^ 2 + (v 1) ^ 2) +
          2 * (p 0 * v 0 + p 1 * v 1) ^ 2) := by ring
    rw [hid]; nlinarith [sq_nonneg (p 0 * v 0 + p 1 * v 1)]

/-- For `a ≠ 0`, `hessPosSet (cassiniFun a)` is the locus where
`a ^ 4 < 3 * ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 + 2 * a ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2)`. -/
theorem hessPosSet_cassiniFun {a : ℝ} (ha : a ≠ 0) :
    hessPosSet (cassiniFun a) =
      {p : EuclideanSpace ℝ (Fin 2) |
        a ^ 4 < 3 * ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 + 2 * a ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2)} := by
  ext p; rw [mem_hessPosSet_iff, Set.mem_ofPred_eq]
  let C : ℝ := 4 * (p 0) ^ 2 + 12 * (p 1) ^ 2 + 4 * a ^ 2
  let B : ℝ := 8 * p 0 * p 1
  let D : ℝ := 16 * (3 * ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 + 2 * a ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2) - a ^ 4)
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hsq_id : ∀ v : EuclideanSpace ℝ (Fin 2),
      C * ⟪TauCeti.hessianOperator (cassiniFun a) p v, v⟫_ℝ =
        (C * v 1 + B * v 0) ^ 2 + D * (v 0) ^ 2 := fun v ↦ by
    rw [inner_hessianOperator_cassiniFun]; dsimp [C, B, D]; ring
  refine ⟨fun hp ↦ ?_, fun hgt v hv ↦ ?_⟩
  · let w : EuclideanSpace ℝ (Fin 2) := planePoint C (-B)
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have hc0 : C = 0 := by simpa [w] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
      linarith
    have hpos := hp w hw_ne
    have hid := hsq_id w
    simp only [w, planePoint_apply_zero, planePoint_apply_one] at hid
    have hD_pos : 0 < D := by nlinarith
    dsimp [D] at hD_pos; linarith
  · have hD_pos : 0 < D := by dsimp [D]; linarith
    have hid := hsq_id v
    rcases eq_or_ne (v 0) 0 with hv0 | hv0
    · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv (by
        rw [← planePoint_eta v, hv0, hv1, planePoint_zero_zero])
      have hv1_sq : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero hv1
      rw [hv0] at hid
      have hC2 : 0 < (C * v 1 + B * 0) ^ 2 := by rw [mul_zero, add_zero, mul_pow]; positivity
      nlinarith
    · have hv0_sq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hv0
      nlinarith [sq_nonneg (C * v 1 + B * v 0)]

/-- Relation between `cassiniAux (a / √3) p` and the Hessian determinant polynomial of
`cassiniFun a`. -/
theorem three_mul_cassiniAux_div_sqrt_three (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    3 * cassiniAux (a / √3) p =
      3 * ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 + 2 * a ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2) := by
  rw [cassiniAux_apply, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring

/-- Description of `hessPosSet (cassiniFun a)` (`a ≠ 0`) as the strict `(a ^ 4 / 3)`-overlevel set
of `cassiniAux (a / √3)`. -/
theorem hessPosSet_cassiniFun_eq_cassiniAux {a : ℝ} (ha : a ≠ 0) :
    hessPosSet (cassiniFun a) =
      {p : EuclideanSpace ℝ (Fin 2) | a ^ 4 / 3 < cassiniAux (a / √3) p} := by
  rw [hessPosSet_cassiniFun ha]; ext p
  simp only [Set.mem_ofPred_eq, ← three_mul_cassiniAux_div_sqrt_three]
  constructor <;> intro h <;> linarith

/-- For `a ≠ 0`, the boundary `frontier (hessPosSet (cassiniFun a))` is the smooth quartic curve
`3 * ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 + 2 * a ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2) = a ^ 4`. -/
theorem frontier_hessPosSet_cassiniFun {a : ℝ} (ha : a ≠ 0) :
    frontier (hessPosSet (cassiniFun a)) =
      {p : EuclideanSpace ℝ (Fin 2) |
        3 * ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 + 2 * a ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2) = a ^ 4} := by
  have hopen : IsOpen (hessPosSet (cassiniFun a)) :=
    isOpen_hessPosSet ((contDiff_cassiniFun a).of_le le_top)
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    3 * ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 + 2 * a ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2)
  have hG_cont : Continuous G := by
    let ℓ₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let ℓ₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    exact (continuous_const.mul (((ℓ₀.continuous.pow 2).add (ℓ₁.continuous.pow 2)).pow 2)).add
      (continuous_const.mul ((ℓ₀.continuous.pow 2).sub (ℓ₁.continuous.pow 2)))
  rw [frontier, hopen.interior_eq, hessPosSet_cassiniFun ha]
  change closure {p | a ^ 4 < G p} \ {p | a ^ 4 < G p} = {p | G p = a ^ 4}
  ext p; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hp_cl, hp_not⟩ ↦ ?_, fun hp_eq ↦ ?_⟩
  · have hclosed : IsClosed {q : EuclideanSpace ℝ (Fin 2) | a ^ 4 ≤ G q} :=
      isClosed_le continuous_const hG_cont
    have hsub : {q : EuclideanSpace ℝ (Fin 2) | a ^ 4 < G q} ⊆ {q | a ^ 4 ≤ G q} := fun _ hq ↦ by
      rw [Set.mem_ofPred_eq] at hq ⊢; exact hq.le
    have hge : a ^ 4 ≤ G p := closure_minimal hsub hclosed hp_cl
    linarith [not_lt.1 hp_not]
  · refine ⟨mem_closure_iff_seq_limit.2 ⟨fun n : ℕ ↦ (1 + 1 / (n + 1 : ℝ)) • p, fun n ↦ ?_, ?_⟩,
      by linarith⟩
    · let t : ℝ := 1 + 1 / (n + 1 : ℝ)
      have ht_gt : 1 < t := by dsimp [t]; linarith [show 0 < 1 / (n + 1 : ℝ) by positivity]
      have hid : G (t • p) - a ^ 4 =
          (t ^ 2 - 1) * (3 * t ^ 2 * ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 + a ^ 4) := by
        change 3 * ((t * p 0) ^ 2 + (t * p 1) ^ 2) ^ 2 +
            2 * a ^ 2 * ((t * p 0) ^ 2 - (t * p 1) ^ 2) - a ^ 4 = _
        linear_combination (t ^ 2) * hp_eq
      have ha4 : 0 < a ^ 4 := by have := sq_pos_of_ne_zero ha; positivity
      have hprod : 0 < (t ^ 2 - 1) * (3 * t ^ 2 * ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 + a ^ 4) :=
        mul_pos (by nlinarith) (by positivity)
      change a ^ 4 < G (t • p); linarith
    · have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n + 1 : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using htend.smul_const p

/-- Equivalent `cassiniAux` description of `frontier (hessPosSet (cassiniFun a))` (`a ≠ 0`). -/
theorem frontier_hessPosSet_cassiniFun_eq_cassiniAux {a : ℝ} (ha : a ≠ 0) :
    frontier (hessPosSet (cassiniFun a)) =
      {p : EuclideanSpace ℝ (Fin 2) | cassiniAux (a / √3) p = a ^ 4 / 3} := by
  rw [frontier_hessPosSet_cassiniFun ha]; ext p
  simp only [Set.mem_ofPred_eq, ← three_mul_cassiniAux_div_sqrt_three]
  constructor <;> intro h <;> linarith

/-- Every point outside `hessPosSet (cassiniFun a)` satisfies `‖p‖ ≤ |a|` and
`cassiniFun a p ≤ 3 * a ^ 4` (for all `a : ℝ`). -/
theorem norm_le_and_cassiniFun_le_of_notMem_hessPosSet {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ hessPosSet (cassiniFun a)) :
    ‖p‖ ≤ |a| ∧ cassiniFun a p ≤ 3 * a ^ 4 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [hessPosSet_cassiniFun_zero, Set.mem_ofPred_eq, not_not] at hp; subst hp; simp
  · rw [hessPosSet_cassiniFun ha, Set.mem_ofPred_eq, not_lt] at hp
    let r2 : ℝ := (p 0) ^ 2 + (p 1) ^ 2
    have hr2_nn : 0 ≤ r2 := by dsimp [r2]; positivity
    have hdiff : -r2 ≤ (p 0) ^ 2 - (p 1) ^ 2 := by dsimp [r2]; nlinarith [sq_nonneg (p 0)]
    have hpoly : (3 * r2 + a ^ 2) * (r2 - a ^ 2) ≤ 0 := by
      have h1 : 3 * r2 ^ 2 - 2 * a ^ 2 * r2 ≤
          3 * r2 ^ 2 + 2 * a ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2) := by nlinarith [sq_nonneg a]
      nlinarith
    have hpos_fac : 0 < 3 * r2 + a ^ 2 := by have := sq_pos_of_ne_zero ha; positivity
    have hr2_le : r2 ≤ a ^ 2 := by nlinarith
    have hnsq : ‖p‖ ^ 2 ≤ |a| ^ 2 := by rwa [norm_sq_euclidean_two, sq_abs]
    refine ⟨by nlinarith [norm_nonneg p, abs_nonneg a], ?_⟩
    rw [cassiniFun_apply]
    change r2 ^ 2 - 2 * a ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2) ≤ 3 * a ^ 4
    have hstep1 : r2 ^ 2 - 2 * a ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2) ≤ r2 ^ 2 + 2 * a ^ 2 * r2 := by
      nlinarith [sq_nonneg a]
    have hstep2 : r2 ^ 2 ≤ a ^ 4 := by nlinarith
    nlinarith [sq_nonneg a]

/-- For every `a : ℝ`, `Set.univ \ hessPosSet (cassiniFun a)` is bounded. -/
theorem isBounded_compl_hessPosSet_cassiniFun (a : ℝ) :
    Bornology.IsBounded (Set.univ \ hessPosSet (cassiniFun a)) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨|a|, fun p ⟨_, hp⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_and_cassiniFun_le_of_notMem_hessPosSet hp).1

/-- For every `a : ℝ`, `Set.univ \ hessPosSet (cassiniFun a)` is nonempty (containing `0`). -/
theorem compl_hessPosSet_cassiniFun_nonempty (a : ℝ) :
    (Set.univ \ hessPosSet (cassiniFun a)).Nonempty := by
  refine ⟨0, Set.mem_univ 0, ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · rw [hessPosSet_cassiniFun_zero]; simp
  · exact (zero_notMem_hessNonnegSet_cassiniFun ha).2.2

/-- For `a ≠ 0`, `hessPosSet (cassiniFun a)` is nonconvex: it contains both `cassiniFocus (-a)`
and `cassiniFocus a`, while their midpoint `0` lies outside `hessPosSet (cassiniFun a)`. -/
theorem not_convex_hessPosSet_cassiniFun {a : ℝ} (ha : a ≠ 0) :
    ¬ Convex ℝ (hessPosSet (cassiniFun a)) := by
  intro hconv
  obtain ⟨hL, hR⟩ := cassiniFocus_mem_hessPosSet_inter_criticalSet ha
  have hmid := hconv hL.1 hR.1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) • cassiniFocus (-a) + (1 / 2 : ℝ) • cassiniFocus a = 0 := by
    rw [← neg_cassiniFocus, smul_neg, neg_add_cancel]
  rw [hzero] at hmid
  exact (zero_notMem_hessNonnegSet_cassiniFun ha).2.2 hmid

/-- For `a ≠ 0`, `cassiniFun a` is not globally convex. -/
theorem not_convexOn_cassiniFun {a : ℝ} (ha : a ≠ 0) :
    ¬ ConvexOn ℝ Set.univ (cassiniFun a) := by
  intro hconv
  have hmid := hconv.2 (Set.mem_univ (cassiniFocus (-a))) (Set.mem_univ (cassiniFocus a))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) • cassiniFocus (-a) + (1 / 2 : ℝ) • cassiniFocus a = 0 := by
    rw [← neg_cassiniFocus, smul_neg, neg_add_cancel]
  rw [hzero, cassiniFun_zero_point, cassiniFun_cassiniFocus_neg, cassiniFun_cassiniFocus] at hmid
  simp only [smul_eq_mul] at hmid
  have ha4 : 0 < a ^ 4 := by have := sq_pos_of_ne_zero ha; positivity
  linarith

/-- At `(0, a)`, `cassiniFun a` attains `3 * a ^ 4` and lies outside `hessPosSet (cassiniFun a)`. -/
theorem cassiniFun_planePoint_zero_param (a : ℝ) :
    cassiniFun a (planePoint 0 a) = 3 * a ^ 4 ∧
      planePoint 0 a ∉ hessPosSet (cassiniFun a) := by
  refine ⟨by rw [cassiniFun_planePoint]; ring, ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · rw [planePoint_zero_zero, hessPosSet_cassiniFun_zero]; simp
  · rw [hessPosSet_cassiniFun ha, Set.mem_ofPred_eq, planePoint_apply_zero, planePoint_apply_one]
    linarith

/-- For `a ≠ 0`, `planePoint 0 a` lies on `frontier (hessPosSet (cassiniFun a))` and maximizes
`cassiniFun a` over `frontier (hessPosSet (cassiniFun a))` with maximum value `3 * a ^ 4`. -/
theorem isMaxOn_frontier_hessPosSet_cassiniFun {a : ℝ} (ha : a ≠ 0) :
    planePoint 0 a ∈ frontier (hessPosSet (cassiniFun a)) ∧
      IsMaxOn (cassiniFun a) (frontier (hessPosSet (cassiniFun a))) (planePoint 0 a) := by
  have hmem : planePoint 0 a ∈ frontier (hessPosSet (cassiniFun a)) := by
    rw [frontier_hessPosSet_cassiniFun ha, Set.mem_ofPred_eq, planePoint_apply_zero,
      planePoint_apply_one]; ring
  refine ⟨hmem, fun p hp ↦ ?_⟩
  rw [frontier_hessPosSet_cassiniFun ha, Set.mem_ofPred_eq] at hp
  have hp_not : p ∉ hessPosSet (cassiniFun a) := by
    rw [hessPosSet_cassiniFun ha, Set.mem_ofPred_eq]; linarith
  change cassiniFun a p ≤ cassiniFun a (planePoint 0 a)
  rw [(cassiniFun_planePoint_zero_param a).1]
  exact (norm_le_and_cassiniFun_le_of_notMem_hessPosSet hp_not).2

/-- Extended-real Hessian complement supremum `hMax (cassiniFun a) = 3 * a ^ 4` for all `a : ℝ`. -/
theorem hMax_cassiniFun (a : ℝ) : hMax (cassiniFun a) = ((3 * a ^ 4 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [hMax_def]; refine sSup_le ?_
    rintro _ ⟨p, ⟨_, hp⟩, rfl⟩
    exact EReal.coe_le_coe_iff.2 (norm_le_and_cassiniFun_le_of_notMem_hessPosSet hp).2
  · obtain ⟨hval, hnot⟩ := cassiniFun_planePoint_zero_param a
    rw [← hval]; exact coe_le_hMax_of_notMem_hessPosSet hnot

/-- Verification of `nuMax ≤ hMax` on `cassiniFun a` via `nuMax_le_hMax`, with strict inequality
`nuMax (cassiniFun a) < hMax (cassiniFun a)` whenever `a ≠ 0`. -/
theorem nuMax_le_and_lt_hMax_cassiniFun (a : ℝ) :
    nuMax (cassiniFun a) ≤ hMax (cassiniFun a) ∧
      (a ≠ 0 → nuMax (cassiniFun a) < hMax (cassiniFun a)) := by
  refine ⟨nuMax_le_hMax ((contDiff_cassiniFun a).of_le le_top) (isNormCoercive_cassiniFun a)
    (isBounded_compl_hessPosSet_cassiniFun a) (isBounded_criticalSet_cassiniFun a)
    (compl_hessPosSet_cassiniFun_nonempty a), fun ha ↦ ?_⟩
  rw [nuMax_cassiniFun, hMax_cassiniFun]
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  exact EReal.coe_pos.2 (by positivity)

end HessianRegionAndHMax

/-! ### Bordered Hessian curvature, sublevel nonconvexity, and `sql = scl = hMax = 3 * a ^ 4` -/

section BorderedHessianAndThresholds

/-- The `3 × 3` bordered Hessian matrix of `f : EuclideanSpace ℝ (Fin 2) → ℝ` at `p`, bordering
`hessianMatrix f p` by `∇ f p` in the last row and column with bottom-right entry `0`. -/
noncomputable def borderedHessianMatrix (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 then
      if j = 0 then hessianMatrix f p 0 0
      else if j = 1 then hessianMatrix f p 0 1 else (∇ f p) 0
    else if i = 1 then
      if j = 0 then hessianMatrix f p 1 0
      else if j = 1 then hessianMatrix f p 1 1 else (∇ f p) 1
    else
      if j = 0 then (∇ f p) 0 else if j = 1 then (∇ f p) 1 else 0

theorem borderedHessianMatrix_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    borderedHessianMatrix f p = Matrix.of fun i j : Fin 3 ↦
      if i = 0 then
        if j = 0 then hessianMatrix f p 0 0
        else if j = 1 then hessianMatrix f p 0 1 else (∇ f p) 0
      else if i = 1 then
        if j = 0 then hessianMatrix f p 1 0
        else if j = 1 then hessianMatrix f p 1 1 else (∇ f p) 1
      else
        if j = 0 then (∇ f p) 0 else if j = 1 then (∇ f p) 1 else 0 := (rfl)

/-- Determinant of the `3 × 3` bordered Hessian matrix of `f : EuclideanSpace ℝ (Fin 2) → ℝ` at
`p`, governing the signed curvature sign of regular level curves of `f`. -/
noncomputable def borderedHessianDet (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (borderedHessianMatrix f p).det

theorem borderedHessianDet_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    borderedHessianDet f p = (borderedHessianMatrix f p).det := (rfl)

/-- Expansion of `borderedHessianDet f p` in terms of `hessianMatrix f p` and `∇ f p`. -/
theorem borderedHessianDet_eq (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    borderedHessianDet f p =
      -(hessianMatrix f p 1 1 * ((∇ f p) 0) ^ 2 -
        (hessianMatrix f p 0 1 + hessianMatrix f p 1 0) * (∇ f p) 0 * (∇ f p) 1 +
        hessianMatrix f p 0 0 * ((∇ f p) 1) ^ 2) := by
  rw [borderedHessianDet_def, Matrix.det_fin_three]; simp [borderedHessianMatrix]; ring

/-- Exact algebraic factorization of the `3 × 3` bordered Hessian determinant of `cassiniFun a`. -/
theorem borderedHessianDet_cassiniFun (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    borderedHessianDet (cassiniFun a) p =
      -32 * (cassiniFun a p + a ^ 4) *
        (3 * ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 - cassiniFun a p) := by
  rw [borderedHessianDet_eq, hessianMatrix_cassiniFun_zero_zero, hessianMatrix_cassiniFun_zero_one,
    hessianMatrix_cassiniFun_one_zero, hessianMatrix_cassiniFun_one_one, gradient_cassiniFun,
    planePoint_apply_zero, planePoint_apply_one, cassiniFun_apply]; ring

/-- For `a ≠ 0`, `c` is a regular value of `cassiniFun a` iff `c ≠ -a ^ 4` and `c ≠ 0`. -/
theorem isRegularValue_cassiniFun_iff {a : ℝ} (ha : a ≠ 0) {c : ℝ} :
    IsRegularValue (cassiniFun a) c ↔ c ≠ -a ^ 4 ∧ c ≠ 0 := by
  rw [isRegularValue_iff, criticalSet_cassiniFun ha, Set.disjoint_right]
  refine ⟨fun h ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩, fun ⟨hc1, hc0⟩ p hp hpc ↦ ?_⟩
  · have hmem : cassiniFocus a ∈ cassiniFun a ⁻¹' {c} := by
      rw [Set.mem_preimage, Set.mem_singleton_iff, hc, cassiniFun_cassiniFocus]
    exact h (by simp) hmem
  · have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ cassiniFun a ⁻¹' {c} := by
      rw [Set.mem_preimage, Set.mem_singleton_iff, hc, cassiniFun_zero_point]
    exact h (by simp) hmem
  · rcases hp with rfl | rfl | rfl
    · exact hc1 (hpc.symm.trans (cassiniFun_cassiniFocus_neg a))
    · exact hc0 (hpc.symm.trans (cassiniFun_zero_point a))
    · exact hc1 (hpc.symm.trans (cassiniFun_cassiniFocus a))

/-- For `a ≠ 0` and `c ∈ (-a ^ 4, 0)`, `{p | cassiniFun a p ≤ c}` is not preconnected. -/
theorem not_isPreconnected_sublevel_cassiniFun {a : ℝ} (ha : a ≠ 0) {c : ℝ}
    (hc : c ∈ Set.Ioo (-a ^ 4) 0) :
    ¬ IsPreconnected {p : EuclideanSpace ℝ (Fin 2) | cassiniFun a p ≤ c} := by
  intro hpre
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 < 0}
  let V : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 0}
  have hU_open : IsOpen U :=
    isOpen_lt (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous continuous_const
  have hV_open : IsOpen V :=
    isOpen_lt continuous_const (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  have hsub : {p : EuclideanSpace ℝ (Fin 2) | cassiniFun a p ≤ c} ⊆ U ∪ V := by
    intro p (hp : cassiniFun a p ≤ c)
    rcases lt_trichotomy (p 0) 0 with hlt | hp0 | hgt
    · exact Or.inl hlt
    · exfalso; rw [cassiniFun_apply, hp0] at hp
      have hid : ((0 : ℝ) ^ 2 + (p 1) ^ 2) ^ 2 - 2 * a ^ 2 * (0 ^ 2 - (p 1) ^ 2) =
          (p 1) ^ 4 + 2 * a ^ 2 * (p 1) ^ 2 := by ring
      rw [hid] at hp; linarith [hc.2, show 0 ≤ (p 1) ^ 4 + 2 * a ^ 2 * (p 1) ^ 2 by positivity]
    · exact Or.inr hgt
  have ha_pos : 0 < |a| := abs_pos.2 ha
  have hfocus_abs : ∀ s : ℝ, s ^ 2 = 1 → cassiniFun a (cassiniFocus (s * |a|)) ≤ c := by
    intro s hs
    have hsq : (s * |a|) ^ 2 = a ^ 2 := by rw [mul_pow, hs, one_mul, sq_abs]
    rw [cassiniFun_apply, cassiniFocus_apply_zero, cassiniFocus_apply_one, hsq]; linarith [hc.1]
  have hU_ne : ({p | cassiniFun a p ≤ c} ∩ U).Nonempty :=
    ⟨cassiniFocus (-1 * |a|), hfocus_abs (-1) (by norm_num), by simp [U, ha_pos]⟩
  have hV_ne : ({p | cassiniFun a p ≤ c} ∩ V).Nonempty :=
    ⟨cassiniFocus (1 * |a|), hfocus_abs 1 (by norm_num), by simp [V, ha_pos]⟩
  obtain ⟨p, -, hpU, hpV⟩ := hpre U V hU_open hV_open hsub hU_ne hV_ne
  change p 0 < 0 at hpU; change 0 < p 0 at hpV; linarith

private lemma horizontal_level_witness {a c : ℝ} (hc : -a ^ 4 ≤ c) :
    let q := planePoint (√(a ^ 2 + √(a ^ 4 + c))) 0
    cassiniFun a q = c ∧ ((q 0) ^ 2 + (q 1) ^ 2) ^ 2 = (a ^ 2 + √(a ^ 4 + c)) ^ 2 := by
  intro q
  have hc_nn : 0 ≤ a ^ 4 + c := by linarith
  have houter_nn : 0 ≤ a ^ 2 + √(a ^ 4 + c) := add_nonneg (sq_nonneg a) (Real.sqrt_nonneg _)
  have hqx2 : (q 0) ^ 2 = a ^ 2 + √(a ^ 4 + c) := by
    dsimp [q]; rw [planePoint_apply_zero, Real.sq_sqrt houter_nn]
  have hqy : q 1 = 0 := rfl
  refine ⟨?_, by rw [hqx2, hqy]; ring⟩
  rw [cassiniFun_eq_sq_add_sq_sub, hqx2, hqy]
  have hsub : a ^ 2 + √(a ^ 4 + c) + 0 ^ 2 - a ^ 2 = √(a ^ 4 + c) := by ring
  rw [hsub, Real.sq_sqrt hc_nn]; ring

/-- Curvature sign of `borderedHessianDet (cassiniFun a)` on `{p | cassiniFun a p = c}` (`a ≠ 0`):
strictly negative on `(-a ^ 4, 0)`, nonpositive for `c ≥ 3 * a ^ 4` (strictly negative for
`c > 3 * a ^ 4`), and sign-changing on `(0, 3 * a ^ 4)`. -/
theorem borderedHessianDet_sign_on_level {a : ℝ} (ha : a ≠ 0) :
    (∀ c ∈ Set.Ioo (-a ^ 4) 0, ∀ p : EuclideanSpace ℝ (Fin 2),
      cassiniFun a p = c → borderedHessianDet (cassiniFun a) p < 0) ∧
    (∀ c : ℝ, 3 * a ^ 4 ≤ c → ∀ p : EuclideanSpace ℝ (Fin 2),
      cassiniFun a p = c → borderedHessianDet (cassiniFun a) p ≤ 0) ∧
    (∀ c : ℝ, 3 * a ^ 4 < c → ∀ p : EuclideanSpace ℝ (Fin 2),
      cassiniFun a p = c → borderedHessianDet (cassiniFun a) p < 0) ∧
    (∀ c ∈ Set.Ioo 0 (3 * a ^ 4),
      ∃ p₁ p₂ : EuclideanSpace ℝ (Fin 2),
        cassiniFun a p₁ = c ∧ cassiniFun a p₂ = c ∧
          borderedHessianDet (cassiniFun a) p₁ < 0 ∧
          0 < borderedHessianDet (cassiniFun a) p₂) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have ha4 : 0 < a ^ 4 := by positivity
  refine ⟨fun c hc p hp ↦ ?_, fun c hc p hp ↦ ?_, fun c hc p hp ↦ ?_, fun c hc ↦ ?_⟩
  · rw [borderedHessianDet_cassiniFun, hp]
    have h1 : 0 < c + a ^ 4 := by linarith [hc.1]
    have h2 : 0 < 3 * ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 - c := by
      nlinarith [hc.2, sq_nonneg ((p 0) ^ 2 + (p 1) ^ 2)]
    nlinarith
  · rw [borderedHessianDet_cassiniFun, hp]
    let u : ℝ := (p 0) ^ 2 + (p 1) ^ 2
    have hu_nn : 0 ≤ u := by positivity
    have hquad_ge : c ≤ u ^ 2 + 2 * a ^ 2 * u := by
      rw [← hp, cassiniFun_apply]; dsimp [u]; nlinarith [sq_nonneg a, sq_nonneg (p 0)]
    have h3u2 : c ≤ 3 * u ^ 2 := by
      by_contra! hlt
      have hsq_lt : (9 * a ^ 2 * u) ^ 2 < (3 * c) ^ 2 := by
        calc (9 * a ^ 2 * u) ^ 2 = 9 * (3 * a ^ 4) * (3 * u ^ 2) := by ring
          _ < 9 * (3 * a ^ 4) * c := by nlinarith
          _ ≤ (3 * c) ^ 2 := by nlinarith
      have hprod_lt : 9 * a ^ 2 * u < 3 * c := by nlinarith [mul_nonneg ha2.le hu_nn]
      nlinarith
    change -32 * (c + a ^ 4) * (3 * u ^ 2 - c) ≤ 0
    nlinarith [show 0 < c + a ^ 4 by linarith]
  · rw [borderedHessianDet_cassiniFun, hp]
    let u : ℝ := (p 0) ^ 2 + (p 1) ^ 2
    have hu_nn : 0 ≤ u := by positivity
    have hquad_ge : c ≤ u ^ 2 + 2 * a ^ 2 * u := by
      rw [← hp, cassiniFun_apply]; dsimp [u]; nlinarith [sq_nonneg a, sq_nonneg (p 0)]
    have h3u2 : c < 3 * u ^ 2 := by
      by_contra! hle
      rcases hu_nn.eq_or_lt with hu0 | hu_pos
      · rw [← hu0] at hquad_ge; linarith
      · have hu2_pos : 0 < 3 * u ^ 2 := by positivity
        have hsq_lt : (9 * a ^ 2 * u) ^ 2 < (3 * c) ^ 2 := by
          calc (9 * a ^ 2 * u) ^ 2 = 9 * (3 * a ^ 4) * (3 * u ^ 2) := by ring
            _ < 9 * c * (3 * u ^ 2) := by nlinarith
            _ ≤ (3 * c) ^ 2 := by nlinarith
        have hprod_lt : 9 * a ^ 2 * u < 3 * c := by nlinarith [mul_nonneg ha2.le hu_nn]
        nlinarith
    change -32 * (c + a ^ 4) * (3 * u ^ 2 - c) < 0
    nlinarith [show 0 < c + a ^ 4 by linarith]
  · obtain ⟨hp₁_eq, hp₁_r⟩ := horizontal_level_witness (a := a) (c := c) (by linarith [hc.1])
    let p₁ := planePoint (√(a ^ 2 + √(a ^ 4 + c))) 0
    let s : ℝ := √(a ^ 4 + c)
    have hs_sq : s ^ 2 = a ^ 4 + c := Real.sq_sqrt (by linarith [hc.1])
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_gt_a2 : a ^ 2 < s := by
      have : (a ^ 2) ^ 2 < s ^ 2 := by rw [hs_sq]; linarith [hc.1]
      nlinarith
    have hs_lt_2a2 : s < 2 * a ^ 2 := by
      have : s ^ 2 < (2 * a ^ 2) ^ 2 := by rw [hs_sq]; linarith [hc.2]
      nlinarith
    let p₂ := planePoint 0 (√(s - a ^ 2))
    have hp₂_y2 : (p₂ 1) ^ 2 = s - a ^ 2 := by
      dsimp [p₂]; rw [planePoint_apply_one, Real.sq_sqrt (by linarith)]
    have hp₂_eq : cassiniFun a p₂ = c := by
      rw [cassiniFun_apply, show p₂ 0 = 0 from rfl, hp₂_y2]; linear_combination hs_sq
    refine ⟨p₁, p₂, hp₁_eq, hp₂_eq, ?_, ?_⟩
    · rw [borderedHessianDet_cassiniFun, hp₁_eq, hp₁_r]
      have hpos2 : 0 < 3 * (a ^ 2 + s) ^ 2 - c := by
        have : s ^ 2 ≤ (a ^ 2 + s) ^ 2 := by nlinarith
        linarith [hs_sq, hc.1]
      nlinarith [show 0 < c + a ^ 4 by linarith [hc.1]]
    · rw [borderedHessianDet_cassiniFun, hp₂_eq, show p₂ 0 = 0 from rfl, hp₂_y2]
      have hneg2 : 3 * (0 ^ 2 + (s - a ^ 2)) ^ 2 - c < 0 := by
        have hid : 3 * (0 ^ 2 + (s - a ^ 2)) ^ 2 - c =
            2 * (s - a ^ 2) * (s - 2 * a ^ 2) + (s ^ 2 - a ^ 4 - c) := by ring
        rw [hid, show s ^ 2 - a ^ 4 - c = 0 by linarith [hs_sq], add_zero]; nlinarith
      nlinarith [show 0 < c + a ^ 4 by linarith [hc.1]]

/-- Exact characterization of the regular nonempty Cassini level curves whose curvature does not
change sign (`a ≠ 0`): `c ∈ (-a ^ 4, 0) ∪ [3 * a ^ 4, +∞)`. -/
theorem regular_nonempty_constSign_borderedHessianDet_iff {a : ℝ} (ha : a ≠ 0) {c : ℝ} :
    (IsRegularValue (cassiniFun a) c ∧ (cassiniFun a ⁻¹' {c}).Nonempty ∧
      ¬ ∃ p₁ ∈ cassiniFun a ⁻¹' {c}, ∃ p₂ ∈ cassiniFun a ⁻¹' {c},
        borderedHessianDet (cassiniFun a) p₁ < 0 ∧
        0 < borderedHessianDet (cassiniFun a) p₂) ↔
      c ∈ Set.Ioo (-a ^ 4) 0 ∪ Set.Ici (3 * a ^ 4) := by
  have ha4 : 0 < a ^ 4 := by have := sq_pos_of_ne_zero ha; positivity
  obtain ⟨hneg_Ioo, hnonpos_Ici, -, hchange_Ioo⟩ := borderedHessianDet_sign_on_level ha
  rw [isRegularValue_cassiniFun_iff ha]
  simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
  refine ⟨fun ⟨⟨hc_ne_min, hc_ne0⟩, ⟨p₀, hp₀⟩, hno_change⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · have hc_ge : -a ^ 4 ≤ c := by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hp₀
      linarith [neg_pow_four_le_cassiniFun a p₀]
    have hc_gt : -a ^ 4 < c := lt_of_le_of_ne hc_ge hc_ne_min.symm
    rcases lt_or_gt_of_ne hc_ne0 with hc_lt0 | hc_gt0
    · exact Or.inl ⟨hc_gt, hc_lt0⟩
    · refine Or.inr ?_; by_contra! hlt_3a4
      obtain ⟨p₁, p₂, hp₁, hp₂, hdet₁, hdet₂⟩ := hchange_Ioo c ⟨hc_gt0, hlt_3a4⟩
      exact hno_change ⟨p₁, hp₁, p₂, hp₂, hdet₁, hdet₂⟩
  · rcases hmem with ⟨hc_gt, hc_lt0⟩ | hc_ge3
    · obtain ⟨hp_eq, -⟩ := horizontal_level_witness (a := a) (c := c) hc_gt.le
      refine ⟨⟨hc_gt.ne', hc_lt0.ne⟩, ⟨_, hp_eq⟩, ?_⟩
      rintro ⟨p₁, -, p₂, hp₂, -, hpos₂⟩
      linarith [hneg_Ioo c ⟨hc_gt, hc_lt0⟩ p₂ hp₂]
    · have hc_gt_min : -a ^ 4 < c := by linarith
      obtain ⟨hp_eq, -⟩ := horizontal_level_witness (a := a) (c := c) hc_gt_min.le
      refine ⟨⟨hc_gt_min.ne', by linarith⟩, ⟨_, hp_eq⟩, ?_⟩
      rintro ⟨p₁, -, p₂, hp₂, -, hpos₂⟩
      linarith [hnonpos_Ici c hc_ge3 p₂ hp₂]

/-- Planar collision and nonconvexity test point
`((s * √(3 * a ^ 4 - c)) / (2 * a), √(c + a ^ 4) / (2 * a))` associated with `a` and `c`. -/
noncomputable def cassiniCollisionPoint (a c s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planePoint (s * √(3 * a ^ 4 - c) / (2 * a)) (√(c + a ^ 4) / (2 * a))

theorem cassiniCollisionPoint_def (a c s : ℝ) :
    cassiniCollisionPoint a c s =
      planePoint (s * √(3 * a ^ 4 - c) / (2 * a)) (√(c + a ^ 4) / (2 * a)) := (rfl)

@[simp, grind =]
theorem cassiniCollisionPoint_apply_zero (a c s : ℝ) :
    cassiniCollisionPoint a c s 0 = s * √(3 * a ^ 4 - c) / (2 * a) := (rfl)

@[simp, grind =]
theorem cassiniCollisionPoint_apply_one (a c s : ℝ) :
    cassiniCollisionPoint a c s 1 = √(c + a ^ 4) / (2 * a) := (rfl)

/-- Value of `cassiniFun a` at `cassiniCollisionPoint a c s` for `a ≠ 0` and
`c ∈ [-a ^ 4, 3 * a ^ 4]`. -/
theorem cassiniFun_cassiniCollisionPoint_general {a c : ℝ} (ha : a ≠ 0)
    (hc : c ∈ Set.Icc (-a ^ 4) (3 * a ^ 4)) (s : ℝ) :
    cassiniFun a (cassiniCollisionPoint a c s) =
      c + (1 - s ^ 2) ^ 2 * (3 * a ^ 4 - c) ^ 2 / (16 * a ^ 4) := by
  have hx2 : (cassiniCollisionPoint a c s 0) ^ 2 = s ^ 2 * (3 * a ^ 4 - c) / (4 * a ^ 2) := by
    rw [cassiniCollisionPoint_apply_zero, div_pow, mul_pow, Real.sq_sqrt (sub_nonneg.2 hc.2)]; ring
  have hy2 : (cassiniCollisionPoint a c s 1) ^ 2 = (c + a ^ 4) / (4 * a ^ 2) := by
    rw [cassiniCollisionPoint_apply_one, div_pow, Real.sq_sqrt (by linarith [hc.1])]; ring
  rw [cassiniFun_eq_sq_add_sq_sub, hx2, hy2]; field_simp [ha]; ring

/-- For `a ≠ 0` and every `r ∈ [-a ^ 4, 3 * a ^ 4)`, `{p | cassiniFun a p ≤ r}` is not convex. -/
theorem not_convex_sublevel_cassiniFun_of_lt {a : ℝ} (ha : a ≠ 0) {r : ℝ}
    (hr : r ∈ Set.Icc (-a ^ 4) (3 * a ^ 4)) (hlt : r < 3 * a ^ 4) :
    ¬ Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | cassiniFun a p ≤ r} := by
  intro hconv
  have hp_mem : cassiniCollisionPoint a r 1 ∈ {p | cassiniFun a p ≤ r} := by
    change cassiniFun a (cassiniCollisionPoint a r 1) ≤ r
    rw [cassiniFun_cassiniCollisionPoint_general ha hr 1]; norm_num
  have hm_mem : cassiniCollisionPoint a r (-1) ∈ {p | cassiniFun a p ≤ r} := by
    change cassiniFun a (cassiniCollisionPoint a r (-1)) ≤ r
    rw [cassiniFun_cassiniCollisionPoint_general ha hr (-1)]; norm_num
  have hmid := hconv hp_mem hm_mem (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • cassiniCollisionPoint a r 1 +
      (1 / 2 : ℝ) • cassiniCollisionPoint a r (-1) = cassiniCollisionPoint a r 0 := by
    ext i; fin_cases i <;> simp [cassiniCollisionPoint_def] <;> ring
  rw [hmid_eq] at hmid
  change cassiniFun a (cassiniCollisionPoint a r 0) ≤ r at hmid
  rw [cassiniFun_cassiniCollisionPoint_general ha hr 0] at hmid
  have ha4 : 0 < a ^ 4 := by have := sq_pos_of_ne_zero ha; positivity
  have hdiff : 0 < 3 * a ^ 4 - r := sub_pos.2 hlt
  have hpos : 0 < (1 - (0 : ℝ) ^ 2) ^ 2 * (3 * a ^ 4 - r) ^ 2 / (16 * a ^ 4) := by positivity
  linarith

/-- Lower bound `hMax (cassiniFun a) ≤ sql (cassiniFun a)` for all `a : ℝ`. -/
theorem hMax_le_sql_cassiniFun (a : ℝ) : hMax (cassiniFun a) ≤ sql (cassiniFun a) := by
  rw [hMax_cassiniFun]
  rcases eq_or_ne a 0 with rfl | ha
  · simpa [infVal_cassiniFun] using infVal_le_sql (cassiniFun 0)
  · by_contra! hlt
    obtain ⟨q, hq_gt, hq_lt⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have ha4 : 0 < a ^ 4 := by have := sq_pos_of_ne_zero ha; positivity
    let r : ℝ := max q (-a ^ 4)
    have hr_lt : r < 3 * a ^ 4 := max_lt (EReal.coe_lt_coe_iff.1 hq_lt) (by linarith)
    have hr_Icc : r ∈ Set.Icc (-a ^ 4) (3 * a ^ 4) := ⟨le_max_right _ _, hr_lt.le⟩
    have hsql_lt : sql (cassiniFun a) < (r : EReal) :=
      hq_gt.trans_le (EReal.coe_le_coe_iff.2 (le_max_left _ _))
    exact not_convex_sublevel_cassiniFun_of_lt ha hr_Icc hr_lt (convex_sublevel_of_sql_lt hsql_lt)

/-- For every `a : ℝ`, `cassiniFun a` is truncated convex (proved directly via
`isTruncatedConvex_and_scl_le_hMax`). -/
theorem isTruncatedConvex_cassiniFun (a : ℝ) : IsTruncatedConvex (cassiniFun a) :=
  (isTruncatedConvex_and_scl_le_hMax ((contDiff_cassiniFun a).of_le le_top)
    (isBounded_compl_hessPosSet_cassiniFun a) (compl_hessPosSet_cassiniFun_nonempty a)).1

/-- Complete threshold identity `sql = scl = hMax = 3 * a ^ 4` and overlevel inclusion into
`hessPosSet` for `cassiniFun a`, deduced directly from `sql_eq_scl_eq_hMax_of_hMax_le_sql`. -/
theorem sql_eq_scl_eq_hMax_cassiniFun (a : ℝ) :
    sql (cassiniFun a) = scl (cassiniFun a) ∧
      scl (cassiniFun a) = hMax (cassiniFun a) ∧
      hMax (cassiniFun a) = ((3 * a ^ 4 : ℝ) : EReal) ∧
      {p : EuclideanSpace ℝ (Fin 2) | scl (cassiniFun a) < (cassiniFun a p : EReal)} ⊆
        hessPosSet (cassiniFun a) := by
  obtain ⟨hsql_scl, hscl_hMax, hsub⟩ :=
    sql_eq_scl_eq_hMax_of_hMax_le_sql ((contDiff_cassiniFun a).of_le le_top)
      (compl_hessPosSet_cassiniFun_nonempty a) (hMax_le_sql_cassiniFun a)
  exact ⟨hsql_scl, hscl_hMax, hMax_cassiniFun a, hsub⟩

/-- Smallest quasiconvexity level `sql (cassiniFun a) = 3 * a ^ 4`. -/
theorem sql_cassiniFun (a : ℝ) : sql (cassiniFun a) = ((3 * a ^ 4 : ℝ) : EReal) :=
  (sql_eq_scl_eq_hMax_cassiniFun a).1.trans
    ((sql_eq_scl_eq_hMax_cassiniFun a).2.1.trans (hMax_cassiniFun a))

/-- Smallest convexity level `scl (cassiniFun a) = 3 * a ^ 4`. -/
theorem scl_cassiniFun (a : ℝ) : scl (cassiniFun a) = ((3 * a ^ 4 : ℝ) : EReal) :=
  (sql_eq_scl_eq_hMax_cassiniFun a).2.1.trans (hMax_cassiniFun a)

/-- For every `a : ℝ`, `{p | cassiniFun a p ≤ 3 * a ^ 4}` is compact and convex, `3 * a ^ 4` lies
in `Set.range (cassiniFun a)`, `truncation (3 * a ^ 4) (cassiniFun a)` is globally convex, and
(when `a ≠ 0`) `3 * a ^ 4` is a regular value with nontrivial truncation subdifferential. -/
theorem isCompact_and_convex_sublevel_three_pow_four (a : ℝ) :
    IsCompact {p : EuclideanSpace ℝ (Fin 2) | cassiniFun a p ≤ 3 * a ^ 4} ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | cassiniFun a p ≤ 3 * a ^ 4} ∧
      (3 * a ^ 4 : ℝ) ∈ Set.range (cassiniFun a) ∧
      ConvexOn ℝ Set.univ (truncation (3 * a ^ 4) (cassiniFun a)) ∧
      (a ≠ 0 → IsRegularValue (cassiniFun a) (3 * a ^ 4) ∧
        (realSubdifferential (truncation (3 * a ^ 4) (cassiniFun a)) (planePoint 0 a)).Nontrivial ∧
        ¬ DifferentiableAt ℝ (truncation (3 * a ^ 4) (cassiniFun a)) (planePoint 0 a)) := by
  have hcont : Continuous (cassiniFun a) := (contDiff_cassiniFun a).continuous
  refine ⟨(isNormCoercive_cassiniFun a).isCompact_sublevel hcont.lowerSemicontinuous (3 * a ^ 4),
    convex_sublevel_of_sql_le (sql_cassiniFun a).le,
    ⟨planePoint 0 a, (cassiniFun_planePoint_zero_param a).1⟩,
    convexOn_truncation_of_scl_eq_coe hcont.lowerSemicontinuous (scl_cassiniFun a), fun ha ↦ ?_⟩
  have ha4 : 0 < a ^ 4 := by have := sq_pos_of_ne_zero ha; positivity
  have hreg : IsRegularValue (cassiniFun a) (3 * a ^ 4) :=
    (isRegularValue_cassiniFun_iff ha).2 ⟨by linarith, by linarith⟩
  exact ⟨hreg, subdifferential_truncation_nontrivial_of_isRegularValue
    ((contDiff_cassiniFun a).of_le le_top) (scl_cassiniFun a) hreg
    (cassiniFun_planePoint_zero_param a).1⟩

end BorderedHessianAndThresholds

/-! ### Maximal overlevel gradient injectivity and failure on `hessPosSet` -/

section OverlevelGradientInjectivity

/-- Inclusion `{p | 3 * a ^ 4 < cassiniFun a p} ⊆ hessPosSet (cassiniFun a)` for all `a : ℝ`. -/
theorem overlevel_scl_cassiniFun_subset_hessPosSet (a : ℝ) :
    {p : EuclideanSpace ℝ (Fin 2) | 3 * a ^ 4 < cassiniFun a p} ⊆ hessPosSet (cassiniFun a) := by
  intro p (hp : 3 * a ^ 4 < cassiniFun a p)
  exact (sql_eq_scl_eq_hMax_cassiniFun a).2.2.2
    ((scl_cassiniFun a).trans_lt (EReal.coe_lt_coe_iff.2 hp))

/-- Injectivity of `∇ (cassiniFun a)` on `{p | 3 * a ^ 4 < cassiniFun a p}` for all `a : ℝ`,
deduced directly from `injOn_gradient_setOf_scl_lt`. -/
theorem injOn_gradient_cassiniFun_overlevel (a : ℝ) :
    Set.InjOn (∇ (cassiniFun a)) {p : EuclideanSpace ℝ (Fin 2) | 3 * a ^ 4 < cassiniFun a p} := by
  have hinj := injOn_gradient_setOf_scl_lt ((contDiff_cassiniFun a).of_le le_top)
    (isTruncatedConvex_cassiniFun a) (sql_eq_scl_eq_hMax_cassiniFun a).2.2.2
  have hEq : {p : EuclideanSpace ℝ (Fin 2) | scl (cassiniFun a) < (cassiniFun a p : EReal)} =
      {p : EuclideanSpace ℝ (Fin 2) | 3 * a ^ 4 < cassiniFun a p} := by
    ext p; simp only [Set.mem_ofPred_eq, scl_cassiniFun, EReal.coe_lt_coe_iff]
  rwa [hEq] at hinj

/-- Monotonicity of `∇ (cassiniFun a)` on `{p | 3 * a ^ 4 ≤ cassiniFun a p}` and variational
inequality against points strictly below `3 * a ^ 4`, deduced from `GradientInjectivity`. -/
theorem monotoneOn_gradient_cassiniFun_overlevel (a : ℝ) :
    (∀ ⦃p q : EuclideanSpace ℝ (Fin 2)⦄, 3 * a ^ 4 ≤ cassiniFun a p →
      3 * a ^ 4 ≤ cassiniFun a q → 0 ≤ ⟪∇ (cassiniFun a) p - ∇ (cassiniFun a) q, p - q⟫_ℝ) ∧
    (∀ ⦃p q : EuclideanSpace ℝ (Fin 2)⦄, 3 * a ^ 4 ≤ cassiniFun a p →
      cassiniFun a q < 3 * a ^ 4 → 0 ≤ ⟪∇ (cassiniFun a) p, p - q⟫_ℝ) := by
  have hf1 : ContDiff ℝ 1 (cassiniFun a) := (contDiff_cassiniFun a).of_le le_top
  have htc := isTruncatedConvex_cassiniFun a
  refine ⟨fun p q hp hq ↦ monotoneOn_gradient_setOf_scl_le hf1 htc
      (by rw [scl_cassiniFun]; exact EReal.coe_le_coe_iff.2 hp)
      (by rw [scl_cassiniFun]; exact EReal.coe_le_coe_iff.2 hq),
    fun p q hp hq ↦ inner_gradient_sub_nonneg_of_lt_scl_le hf1 htc
      (by rw [scl_cassiniFun]; exact EReal.coe_le_coe_iff.2 hp)
      (by rw [scl_cassiniFun]; exact EReal.coe_lt_coe_iff.2 hq)⟩

/-- For `a ≠ 0` and `c ∈ [-a ^ 4, 3 * a ^ 4)`, `cassiniCollisionPoint a c 1` and
`cassiniCollisionPoint a c (-1)` lie on `{p | cassiniFun a p = c}`, are distinct, and share the
gradient `planePoint 0 (4 * a * √(c + a ^ 4))`. -/
theorem cassiniCollisionPoint_spec {a c : ℝ} (ha : a ≠ 0)
    (hc : c ∈ Set.Ico (-a ^ 4) (3 * a ^ 4)) :
    cassiniFun a (cassiniCollisionPoint a c 1) = c ∧
      cassiniFun a (cassiniCollisionPoint a c (-1)) = c ∧
      cassiniCollisionPoint a c 1 ≠ cassiniCollisionPoint a c (-1) ∧
      ∇ (cassiniFun a) (cassiniCollisionPoint a c 1) =
        planePoint 0 (4 * a * √(c + a ^ 4)) ∧
      ∇ (cassiniFun a) (cassiniCollisionPoint a c (-1)) =
        planePoint 0 (4 * a * √(c + a ^ 4)) := by
  have hc_Icc : c ∈ Set.Icc (-a ^ 4) (3 * a ^ 4) := Set.Ico_subset_Icc_self hc
  have hval_pos : cassiniFun a (cassiniCollisionPoint a c 1) = c := by
    rw [cassiniFun_cassiniCollisionPoint_general ha hc_Icc 1]; norm_num
  have hval_neg : cassiniFun a (cassiniCollisionPoint a c (-1)) = c := by
    rw [cassiniFun_cassiniCollisionPoint_general ha hc_Icc (-1)]; norm_num
  have hne : cassiniCollisionPoint a c 1 ≠ cassiniCollisionPoint a c (-1) := by
    intro heq
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    simp only [cassiniCollisionPoint_apply_zero, one_mul, neg_mul] at h0
    have hsqrt_pos : 0 < √(3 * a ^ 4 - c) := Real.sqrt_pos.2 (sub_pos.2 hc.2)
    have hdiv_ne : √(3 * a ^ 4 - c) / (2 * a) ≠ 0 :=
      div_ne_zero hsqrt_pos.ne' (mul_ne_zero two_ne_zero ha)
    have hneg_eq : √(3 * a ^ 4 - c) / (2 * a) = -(√(3 * a ^ 4 - c) / (2 * a)) := by
      rwa [neg_div] at h0
    exact hdiv_ne (by linarith)
  have hgrad : ∀ s : ℝ, s ^ 2 = 1 →
      ∇ (cassiniFun a) (cassiniCollisionPoint a c s) = planePoint 0 (4 * a * √(c + a ^ 4)) := by
    intro s hs
    have hsum_sq : (cassiniCollisionPoint a c s 0) ^ 2 + (cassiniCollisionPoint a c s 1) ^ 2 =
        a ^ 2 := by
      rw [cassiniCollisionPoint_apply_zero, cassiniCollisionPoint_apply_one, div_pow, div_pow,
        mul_pow, hs, one_mul, Real.sq_sqrt (sub_nonneg.2 hc.2.le),
        Real.sq_sqrt (by linarith [hc.1])]
      field_simp [ha]; ring
    rw [gradient_cassiniFun, hsum_sq, sub_self, mul_zero, cassiniCollisionPoint_apply_one]
    congr 1; field_simp [ha]; ring
  exact ⟨hval_pos, hval_neg, hne, hgrad 1 (by norm_num), hgrad (-1) (by norm_num)⟩

/-- Level-value identity `cassiniFun a (cassiniCollisionPoint a c (±1)) = c` for `0 < a` and
`c ∈ [-a ^ 4, 3 * a ^ 4)`. -/
theorem cassiniFun_cassiniCollisionPoint {a c : ℝ} (ha : 0 < a)
    (hc : c ∈ Set.Ico (-a ^ 4) (3 * a ^ 4)) :
    cassiniFun a (cassiniCollisionPoint a c 1) = c ∧
      cassiniFun a (cassiniCollisionPoint a c (-1)) = c :=
  ⟨(cassiniCollisionPoint_spec ha.ne' hc).1, (cassiniCollisionPoint_spec ha.ne' hc).2.1⟩

/-- Distinctness and equal gradients of `cassiniCollisionPoint a c (±1)` for `0 < a` and
`c ∈ [-a ^ 4, 3 * a ^ 4)`. -/
theorem gradient_cassiniCollisionPoint {a c : ℝ} (ha : 0 < a)
    (hc : c ∈ Set.Ico (-a ^ 4) (3 * a ^ 4)) :
    cassiniCollisionPoint a c 1 ≠ cassiniCollisionPoint a c (-1) ∧
      ∇ (cassiniFun a) (cassiniCollisionPoint a c 1) = planePoint 0 (4 * a * √(c + a ^ 4)) ∧
      ∇ (cassiniFun a) (cassiniCollisionPoint a c (-1)) = planePoint 0 (4 * a * √(c + a ^ 4)) :=
  (cassiniCollisionPoint_spec ha.ne' hc).2.2

/-- For `a ≠ 0` and every `k < 3 * a ^ 4`, `∇ (cassiniFun a)` is not injective on
`{p | k < cassiniFun a p}`. -/
theorem not_injOn_gradient_cassiniFun_of_lt {a : ℝ} (ha : a ≠ 0) {k : ℝ}
    (hk : k < 3 * a ^ 4) :
    ¬ Set.InjOn (∇ (cassiniFun a)) {p : EuclideanSpace ℝ (Fin 2) | k < cassiniFun a p} := by
  intro hinj
  have ha4 : 0 < a ^ 4 := by have := sq_pos_of_ne_zero ha; positivity
  let c : ℝ := (max k (-a ^ 4) + 3 * a ^ 4) / 2
  have hmax_lt : max k (-a ^ 4) < 3 * a ^ 4 := max_lt hk (by linarith)
  have hc_Ico : c ∈ Set.Ico (-a ^ 4) (3 * a ^ 4) :=
    ⟨by dsimp [c]; linarith [le_max_right k (-a ^ 4)], by dsimp [c]; linarith⟩
  have hkc : k < c := by dsimp [c]; linarith [le_max_left k (-a ^ 4)]
  obtain ⟨hv1, hv2, hne, hg1, hg2⟩ := cassiniCollisionPoint_spec ha hc_Ico
  exact hne (hinj (by change k < _; linarith) (by change k < _; linarith) (hg1.trans hg2.symm))

/-- Exact maximality of `{p | 3 * a ^ 4 < cassiniFun a p}` (`a ≠ 0`): `∇ (cassiniFun a)` is
injective on `{p | k < cassiniFun a p}` if and only if `3 * a ^ 4 ≤ k`. -/
theorem injOn_gradient_cassiniFun_setOf_lt_iff {a : ℝ} (ha : a ≠ 0) {k : ℝ} :
    Set.InjOn (∇ (cassiniFun a)) {p : EuclideanSpace ℝ (Fin 2) | k < cassiniFun a p} ↔
      3 * a ^ 4 ≤ k := by
  refine ⟨fun hinj ↦ ?_, fun hle ↦ (injOn_gradient_cassiniFun_overlevel a).mono fun p hp ↦
    hle.trans_lt hp⟩
  by_contra! hlt
  exact not_injOn_gradient_cassiniFun_of_lt ha hlt hinj

/-- For `a ≠ 0`, `∇ (cassiniFun a)` is not injective on `hessPosSet (cassiniFun a)` (deduced
directly from `not_injOn_gradient_hessPosSet_of_two_criticalPoints` on `cassiniFocus (±a)`). -/
theorem not_injOn_gradient_hessPosSet_cassiniFun {a : ℝ} (ha : a ≠ 0) :
    ¬ Set.InjOn (∇ (cassiniFun a)) (hessPosSet (cassiniFun a)) := by
  obtain ⟨hL, hR⟩ := cassiniFocus_mem_hessPosSet_inter_criticalSet ha
  have hne : cassiniFocus (-a) ≠ cassiniFocus a := fun h ↦ by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp only [cassiniFocus_apply_zero] at h0; exact ha (by linarith)
  exact not_injOn_gradient_hessPosSet_of_two_criticalPoints hL hR hne

/-- For `a ≠ 0`, `∇ (cassiniFun a)` is not globally injective (deduced from
`not_injective_gradient_of_one_lt_encard_criticalSet`). -/
theorem not_injective_gradient_cassiniFun {a : ℝ} (ha : a ≠ 0) :
    ¬ Function.Injective (∇ (cassiniFun a)) := by
  refine not_injective_gradient_of_one_lt_encard_criticalSet ?_
  rw [Set.one_lt_encard_iff]
  refine ⟨0, cassiniFocus a, ?_, ?_, fun h ↦ ?_⟩
  · rw [criticalSet_cassiniFun ha]; simp
  · rw [criticalSet_cassiniFun ha]; simp
  · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp only [PiLp.zero_apply, cassiniFocus_apply_zero] at h0; exact ha h0.symm

end OverlevelGradientInjectivity

end Papers.arxiv_2603_03516
