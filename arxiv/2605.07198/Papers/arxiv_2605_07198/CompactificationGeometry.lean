module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Ichida, "Minimal speed of unbounded
   traveling wave solutions for a 1D reaction-diffusion equation and their relationship with the
   dynamics at infinity", arXiv:2605.07198v1, https://arxiv.org/abs/2605.07198v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_07198/README.md.
-/

public import PaperLib.Dynamics.PlanarPolynomial.PoincareCompactification
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Poincaré-Type Compactification Geometry (`arXiv:2605.07198v1`)

Formalizes the polynomial representation of the desingularized traveling-wave vector field and
the Poincaré-type sphere compactification geometry (sphere `S²`, equator `S¹`, hemispheres
`H_±`, directional chart domains `U_k`, `V_k`, chart planes `\overline{U}_k`, `\overline{V}_k`,
central lifting maps `f^±`, central projections `g_k^±`, and Euclidean bridges) from
Subsection 3.2 of Yu Ichida's preprint `arXiv:2605.07198v1` under standard Lean axioms.

## Main declarations

* `desingPolyP`, `desingPolyQ`, `totalDegree_desingPolyP_le`, `totalDegree_desingPolyQ_le`,
  `isOddBivariate_desingPolyP`, `isOddBivariate_desingPolyQ`: polynomial representation, degree
  bounds, and odd bivariate symmetry of the desingularized vector field.
* `coord3`, `toEuclidean3`, `toEuclidean3_injective`, `toEuclidean3_surjective`,
  `norm_sq_toEuclidean3`: Euclidean embedding of `ℝ × ℝ × ℝ` into `EuclideanSpace ℝ (Fin 3)`.
* `unitSphere2`, `equatorS1`, `upperHemisphere`, `lowerHemisphere`, `chartUk`, `chartVk`,
  `chartPlaneUk`, `chartPlaneVk`, `unitSphere2_partition`: Poincaré sphere subsets and
  Euclidean sphere bridges.
* `poincareDelta`, `poincareLiftPlus`, `poincareLiftMinus`, `poincareProjPlus`,
  `poincareProjMinus`: central lifting and projection maps together with chart inverse identities.

## Source correspondence

Corresponds to `arXiv-ichidayu.tex`, Subsection 3.2.

## Formalization Notes

None in this module (the sign convention discrepancy between `\label{sub:UBTW-dyn2}` and
`\label{sub:UBTW-dyn3}` for `g_1^-` is documented and witnessed in `PoincareChartU1.lean`).
-/

public section

open Set

namespace Papers.arxiv_2605_07198

/-! ### 1. Polynomial Representation of the Desingularized Vector Field -/

section PolynomialField

/-- First polynomial component `P(φ, ψ) = ψ + s φ² ψ` of the desingularized system. -/
noncomputable def desingPolyP (s : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 1 + MvPolynomial.C s * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1

/-- Second polynomial component `Q(φ, ψ) = -c ψ - c s φ² ψ - φ³` of the desingularized
system. -/
noncomputable def desingPolyQ (c s : ℝ) : MvPolynomial (Fin 2) ℝ :=
  -(MvPolynomial.C c * MvPolynomial.X 1) -
    MvPolynomial.C (c * s) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3

theorem desingPolyP_def (s : ℝ) : desingPolyP s =
    MvPolynomial.X 1 + MvPolynomial.C s * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 := (rfl)

theorem desingPolyQ_def (c s : ℝ) : desingPolyQ c s = -(MvPolynomial.C c * MvPolynomial.X 1) -
    MvPolynomial.C (c * s) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3 :=
  (rfl)

@[simp, grind =] theorem eval_desingPolyP (s a b : ℝ) :
    MvPolynomial.eval ![a, b] (desingPolyP s) = b + s * a ^ 2 * b := by simp [desingPolyP_def]

@[simp, grind =] theorem eval_desingPolyQ (c s a b : ℝ) :
    MvPolynomial.eval ![a, b] (desingPolyQ c s) = -c * b - c * s * a ^ 2 * b - a ^ 3 := by
  simp [desingPolyQ_def]

private lemma totalDegree_neg_le (p : MvPolynomial (Fin 2) ℝ) :
    (-p).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_le_of_support_subset fun x hx ↦ by simpa using hx

private lemma totalDegree_C_mul_X0_sq_mul_X1 (a : ℝ) :
    (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X 1).totalDegree ≤ 3 := by
  have hX0 : (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
  have h0 : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2).totalDegree ≤ 2 := by
    have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C a) (MvPolynomial.X (0 : Fin 2) ^ 2)
    rw [MvPolynomial.totalDegree_C, zero_add] at hmul; exact hmul.trans hX0
  have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
  exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

/-- Total degree bound `(desingPolyP s).totalDegree ≤ 3`. -/
theorem totalDegree_desingPolyP_le (s : ℝ) : (desingPolyP s).totalDegree ≤ 3 :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (totalDegree_C_mul_X0_sq_mul_X1 s))

/-- Total degree bound `(desingPolyQ c s).totalDegree ≤ 3`. -/
theorem totalDegree_desingPolyQ_le (c s : ℝ) : (desingPolyQ c s).totalDegree ≤ 3 := by
  rw [desingPolyQ_def, sub_eq_add_neg, sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_neg_le _).trans ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
    · exact (totalDegree_neg_le _).trans (totalDegree_C_mul_X0_sq_mul_X1 _)
  · exact (totalDegree_neg_le _).trans <| (MvPolynomial.totalDegree_pow
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) 3).trans (by simp)

/-- Odd bivariate symmetry of `desingPolyP s` under `(φ, ψ) ↦ (-φ, -ψ)`. -/
theorem isOddBivariate_desingPolyP (s : ℝ) : MvPolynomial.IsOddBivariate (desingPolyP s) := by
  rw [MvPolynomial.isOddBivariate_iff, desingPolyP_def, map_add, map_mul, map_mul, map_pow,
    MvPolynomial.negCoordSubst_X, MvPolynomial.negCoordSubst_X, MvPolynomial.algHom_C,
    MvPolynomial.algebraMap_eq]; ring

/-- Odd bivariate symmetry of `desingPolyQ c s` under `(φ, ψ) ↦ (-φ, -ψ)`. -/
theorem isOddBivariate_desingPolyQ (c s : ℝ) :
    MvPolynomial.IsOddBivariate (desingPolyQ c s) := by
  rw [MvPolynomial.isOddBivariate_iff, desingPolyQ_def, map_sub, map_sub, map_neg, map_mul,
    map_mul, map_mul, map_pow, map_pow, MvPolynomial.negCoordSubst_X,
    MvPolynomial.negCoordSubst_X, MvPolynomial.algHom_C, MvPolynomial.algHom_C,
    MvPolynomial.algebraMap_eq]; ring

end PolynomialField

/-! ### 2. Sphere Partition and Euclidean Space Bridges -/

section SphereAndEuclidean

/-- The `k`-th coordinate (`k ∈ {0, 1, 2}`) of `(y₁, y₂, y₃) : ℝ × ℝ × ℝ`. -/
def coord3 (k : Fin 3) (y : ℝ × ℝ × ℝ) : ℝ := Fin.cases y.1 (Fin.cases y.2.1 (fun _ ↦ y.2.2)) k

theorem coord3_def (k : Fin 3) (y : ℝ × ℝ × ℝ) :
    coord3 k y = Fin.cases y.1 (Fin.cases y.2.1 (fun _ ↦ y.2.2)) k := (rfl)

@[simp, grind =] theorem coord3_zero (y : ℝ × ℝ × ℝ) : coord3 0 y = y.1 := (rfl)
@[simp, grind =] theorem coord3_one (y : ℝ × ℝ × ℝ) : coord3 1 y = y.2.1 := (rfl)
@[simp, grind =] theorem coord3_two (y : ℝ × ℝ × ℝ) : coord3 2 y = y.2.2 := (rfl)

/-- Embedding of `ℝ × ℝ × ℝ` into the canonical `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def toEuclidean3 (y : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![y.1, y.2.1, y.2.2]

theorem toEuclidean3_def (y : ℝ × ℝ × ℝ) :
    toEuclidean3 y = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![y.1, y.2.1, y.2.2] := (rfl)

@[simp, grind =] theorem toEuclidean3_apply (y : ℝ × ℝ × ℝ) (k : Fin 3) :
    toEuclidean3 y k = coord3 k y := by fin_cases k <;> rfl

/-- Squared Euclidean norm of `toEuclidean3 y` in terms of coordinates of `y`. -/
theorem norm_sq_toEuclidean3 (y : ℝ × ℝ × ℝ) :
    ‖toEuclidean3 y‖ ^ 2 = y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [add_assoc]

/-- Injectivity of the Euclidean space embedding `toEuclidean3`. -/
theorem toEuclidean3_injective : Function.Injective toEuclidean3 := by
  intro y₁ y₂ h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  simp only [toEuclidean3_apply, coord3_zero, coord3_one, coord3_two] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Surjectivity of the Euclidean space embedding `toEuclidean3`. -/
theorem toEuclidean3_surjective : Function.Surjective toEuclidean3 := by
  intro v; refine ⟨(v 0, v 1, v 2), ?_⟩
  ext k; fin_cases k <;> simp

/-- Negation equivariance of `toEuclidean3`. -/
theorem toEuclidean3_neg (y : ℝ × ℝ × ℝ) : toEuclidean3 (-y) = -toEuclidean3 y := by
  ext k; fin_cases k <;> simp

/-- Unit sphere `S² = {y ∈ ℝ³ | y₁² + y₂² + y₃² = 1}`. -/
def unitSphere2 : Set (ℝ × ℝ × ℝ) := {y | y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 = 1}

/-- Equator `S¹ = {y ∈ S² | y₃ = 0}` representing infinity in the Poincaré compactification. -/
def equatorS1 : Set (ℝ × ℝ × ℝ) := {y ∈ unitSphere2 | y.2.2 = 0}

/-- Open upper hemisphere `H_+ = {y ∈ S² | 0 < y₃}`. -/
def upperHemisphere : Set (ℝ × ℝ × ℝ) := {y ∈ unitSphere2 | 0 < y.2.2}

/-- Open lower hemisphere `H_- = {y ∈ S² | y₃ < 0}`. -/
def lowerHemisphere : Set (ℝ × ℝ × ℝ) := {y ∈ unitSphere2 | y.2.2 < 0}

/-- Positive coordinate hemisphere chart domain `U_k = {y ∈ S² | 0 < y_k}`. -/
def chartUk (k : Fin 3) : Set (ℝ × ℝ × ℝ) := {y ∈ unitSphere2 | 0 < coord3 k y}

/-- Negative coordinate hemisphere chart domain `V_k = {y ∈ S² | y_k < 0}`. -/
def chartVk (k : Fin 3) : Set (ℝ × ℝ × ℝ) := {y ∈ unitSphere2 | coord3 k y < 0}

/-- Tangent chart plane `\overline{U}_k = {y ∈ ℝ³ | y_k = 1}`. -/
def chartPlaneUk (k : Fin 3) : Set (ℝ × ℝ × ℝ) := {y | coord3 k y = 1}

/-- Tangent chart plane `\overline{V}_k = {y ∈ ℝ³ | y_k = -1}`. -/
def chartPlaneVk (k : Fin 3) : Set (ℝ × ℝ × ℝ) := {y | coord3 k y = -1}

theorem unitSphere2_def : unitSphere2 = {y : ℝ × ℝ × ℝ | y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 = 1} :=
  (rfl)

theorem equatorS1_def : equatorS1 = {y ∈ unitSphere2 | y.2.2 = 0} := (rfl)
theorem upperHemisphere_def : upperHemisphere = {y ∈ unitSphere2 | 0 < y.2.2} := (rfl)
theorem lowerHemisphere_def : lowerHemisphere = {y ∈ unitSphere2 | y.2.2 < 0} := (rfl)
theorem chartUk_def (k : Fin 3) : chartUk k = {y ∈ unitSphere2 | 0 < coord3 k y} := (rfl)
theorem chartVk_def (k : Fin 3) : chartVk k = {y ∈ unitSphere2 | coord3 k y < 0} := (rfl)
theorem chartPlaneUk_def (k : Fin 3) : chartPlaneUk k = {y | coord3 k y = 1} := (rfl)
theorem chartPlaneVk_def (k : Fin 3) : chartPlaneVk k = {y | coord3 k y = -1} := (rfl)

@[simp, grind =] theorem mem_unitSphere2_iff (y : ℝ × ℝ × ℝ) :
    y ∈ unitSphere2 ↔ y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 = 1 := Iff.rfl

@[simp, grind =] theorem mem_equatorS1_iff (y : ℝ × ℝ × ℝ) :
    y ∈ equatorS1 ↔ y ∈ unitSphere2 ∧ y.2.2 = 0 := Iff.rfl

@[simp, grind =] theorem mem_upperHemisphere_iff (y : ℝ × ℝ × ℝ) :
    y ∈ upperHemisphere ↔ y ∈ unitSphere2 ∧ 0 < y.2.2 := Iff.rfl

@[simp, grind =] theorem mem_lowerHemisphere_iff (y : ℝ × ℝ × ℝ) :
    y ∈ lowerHemisphere ↔ y ∈ unitSphere2 ∧ y.2.2 < 0 := Iff.rfl

@[simp, grind =] theorem mem_chartUk_iff (k : Fin 3) (y : ℝ × ℝ × ℝ) :
    y ∈ chartUk k ↔ y ∈ unitSphere2 ∧ 0 < coord3 k y := Iff.rfl

@[simp, grind =] theorem mem_chartVk_iff (k : Fin 3) (y : ℝ × ℝ × ℝ) :
    y ∈ chartVk k ↔ y ∈ unitSphere2 ∧ coord3 k y < 0 := Iff.rfl

@[simp, grind =] theorem mem_chartPlaneUk_iff (k : Fin 3) (y : ℝ × ℝ × ℝ) :
    y ∈ chartPlaneUk k ↔ coord3 k y = 1 := Iff.rfl

@[simp, grind =] theorem mem_chartPlaneVk_iff (k : Fin 3) (y : ℝ × ℝ × ℝ) :
    y ∈ chartPlaneVk k ↔ coord3 k y = -1 := Iff.rfl

/-- Membership in `unitSphere2` corresponds via `toEuclidean3` to the canonical unit sphere
in `EuclideanSpace ℝ (Fin 3)`. -/
theorem mem_unitSphere2_iff_mem_euclideanSphere (y : ℝ × ℝ × ℝ) :
    y ∈ unitSphere2 ↔ toEuclidean3 y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_unitSphere2_iff, Metric.mem_sphere, dist_zero_right, ← norm_sq_toEuclidean3]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (toEuclidean3 y)], fun h ↦ by rw [h, one_pow]⟩

/-- Membership in `equatorS1` in terms of `Metric.sphere` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem mem_equatorS1_iff_mem_euclideanSphere (y : ℝ × ℝ × ℝ) :
    y ∈ equatorS1 ↔
      toEuclidean3 y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ toEuclidean3 y 2 = 0 := by
  rw [mem_equatorS1_iff, mem_unitSphere2_iff_mem_euclideanSphere, toEuclidean3_apply, coord3_two]

/-- Membership in `upperHemisphere` in terms of `Metric.sphere` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem mem_upperHemisphere_iff_mem_euclideanSphere (y : ℝ × ℝ × ℝ) :
    y ∈ upperHemisphere ↔
      toEuclidean3 y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ 0 < toEuclidean3 y 2 := by
  rw [mem_upperHemisphere_iff, mem_unitSphere2_iff_mem_euclideanSphere, toEuclidean3_apply,
    coord3_two]

/-- Membership in `lowerHemisphere` in terms of `Metric.sphere` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem mem_lowerHemisphere_iff_mem_euclideanSphere (y : ℝ × ℝ × ℝ) :
    y ∈ lowerHemisphere ↔
      toEuclidean3 y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ toEuclidean3 y 2 < 0 := by
  rw [mem_lowerHemisphere_iff, mem_unitSphere2_iff_mem_euclideanSphere, toEuclidean3_apply,
    coord3_two]

/-- Membership in `chartUk k` in terms of `Metric.sphere` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem mem_chartUk_iff_mem_euclideanSphere (k : Fin 3) (y : ℝ × ℝ × ℝ) :
    y ∈ chartUk k ↔
      toEuclidean3 y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ 0 < toEuclidean3 y k := by
  rw [mem_chartUk_iff, mem_unitSphere2_iff_mem_euclideanSphere, toEuclidean3_apply]

/-- Membership in `chartVk k` in terms of `Metric.sphere` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem mem_chartVk_iff_mem_euclideanSphere (k : Fin 3) (y : ℝ × ℝ × ℝ) :
    y ∈ chartVk k ↔
      toEuclidean3 y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ toEuclidean3 y k < 0 := by
  rw [mem_chartVk_iff, mem_unitSphere2_iff_mem_euclideanSphere, toEuclidean3_apply]

/-- Partition of `unitSphere2` into `upperHemisphere`, `equatorS1`, and `lowerHemisphere`. -/
theorem unitSphere2_partition : unitSphere2 = upperHemisphere ∪ equatorS1 ∪ lowerHemisphere := by
  ext y
  simp only [mem_union, mem_upperHemisphere_iff, mem_equatorS1_iff, mem_lowerHemisphere_iff]
  constructor
  · intro hy; rcases lt_trichotomy y.2.2 0 with hlt | heq | hgt
    · exact Or.inr ⟨hy, hlt⟩
    · exact Or.inl (Or.inr ⟨hy, heq⟩)
    · exact Or.inl (Or.inl ⟨hy, hgt⟩)
  · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy

/-- Identification `chartUk 2 = upperHemisphere`. -/
theorem chartUk_two_eq : chartUk 2 = upperHemisphere := (rfl)

/-- Identification `chartVk 2 = lowerHemisphere`. -/
theorem chartVk_two_eq : chartVk 2 = lowerHemisphere := (rfl)

end SphereAndEuclidean

/-! ### 3. Poincaré Central Lifting and Projection Maps -/

section LiftAndProjection

/-- Poincaré compactification denominator `Δ(φ, ψ) = √(φ² + ψ² + 1)`. -/
noncomputable def poincareDelta (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1)

theorem poincareDelta_def (p : ℝ × ℝ) : poincareDelta p = Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1) :=
  (rfl)

/-- Strict positivity `0 < poincareDelta p` everywhere on `ℝ × ℝ`. -/
theorem poincareDelta_pos (p : ℝ × ℝ) : 0 < poincareDelta p := by
  rw [poincareDelta_def, Real.sqrt_pos]; nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- Lower bound `1 ≤ poincareDelta p` everywhere on `ℝ × ℝ`. -/
theorem one_le_poincareDelta (p : ℝ × ℝ) : 1 ≤ poincareDelta p := by
  rw [poincareDelta_def]; nth_rw 1 [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])

/-- Quadratic identity `poincareDelta p ^ 2 = p.1 ^ 2 + p.2 ^ 2 + 1`. -/
theorem poincareDelta_sq (p : ℝ × ℝ) : poincareDelta p ^ 2 = p.1 ^ 2 + p.2 ^ 2 + 1 := by
  rw [poincareDelta_def]; exact Real.sq_sqrt (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])

/-- Upper-hemisphere central lifting map `f^+(φ, ψ) = (φ/Δ, ψ/Δ, 1/Δ)`. -/
noncomputable def poincareLiftPlus (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 / poincareDelta p, p.2 / poincareDelta p, 1 / poincareDelta p)

/-- Lower-hemisphere central lifting map `f^-(φ, ψ) = -(φ/Δ, ψ/Δ, 1/Δ)`. -/
noncomputable def poincareLiftMinus (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-(p.1 / poincareDelta p), -(p.2 / poincareDelta p), -(1 / poincareDelta p))

theorem poincareLiftPlus_def (p : ℝ × ℝ) : poincareLiftPlus p =
    (p.1 / poincareDelta p, p.2 / poincareDelta p, 1 / poincareDelta p) := (rfl)

theorem poincareLiftMinus_def (p : ℝ × ℝ) : poincareLiftMinus p =
    (-(p.1 / poincareDelta p), -(p.2 / poincareDelta p), -(1 / poincareDelta p)) := (rfl)

@[simp, grind =] theorem poincareLiftPlus_apply (p : ℝ × ℝ) : poincareLiftPlus p =
    (p.1 / poincareDelta p, p.2 / poincareDelta p, 1 / poincareDelta p) := (rfl)

@[simp, grind =] theorem poincareLiftMinus_apply (p : ℝ × ℝ) : poincareLiftMinus p =
    (-(p.1 / poincareDelta p), -(p.2 / poincareDelta p), -(1 / poincareDelta p)) := (rfl)

/-- The lower-hemisphere lifting map is the antipode of `poincareLiftPlus`. -/
theorem poincareLiftMinus_eq_neg (p : ℝ × ℝ) : poincareLiftMinus p = -poincareLiftPlus p := (rfl)

/-- Under `toEuclidean3`, `poincareLiftMinus` maps to `-toEuclidean3 (poincareLiftPlus p)`. -/
theorem toEuclidean3_poincareLiftMinus (p : ℝ × ℝ) :
    toEuclidean3 (poincareLiftMinus p) = -toEuclidean3 (poincareLiftPlus p) :=
  toEuclidean3_neg (poincareLiftPlus p)

/-- `poincareLiftPlus` lands in `unitSphere2`. -/
theorem poincareLiftPlus_mem_unitSphere2 (p : ℝ × ℝ) : poincareLiftPlus p ∈ unitSphere2 := by
  have hpos : poincareDelta p ≠ 0 := (poincareDelta_pos p).ne'
  rw [mem_unitSphere2_iff, poincareLiftPlus_apply]; dsimp only
  rw [div_pow, div_pow, div_pow, one_pow, ← add_div, ← add_div,
    div_eq_one_iff_eq (pow_ne_zero 2 hpos)]
  exact (poincareDelta_sq p).symm

/-- `poincareLiftPlus` lands in the canonical unit sphere in `EuclideanSpace ℝ (Fin 3)`. -/
theorem poincareLiftPlus_mem_euclideanSphere (p : ℝ × ℝ) :
    toEuclidean3 (poincareLiftPlus p) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (mem_unitSphere2_iff_mem_euclideanSphere _).mp (poincareLiftPlus_mem_unitSphere2 p)

/-- `poincareLiftPlus` lands in `upperHemisphere`. -/
theorem poincareLiftPlus_mem_upperHemisphere (p : ℝ × ℝ) :
    poincareLiftPlus p ∈ upperHemisphere :=
  ⟨poincareLiftPlus_mem_unitSphere2 p, div_pos one_pos (poincareDelta_pos p)⟩

/-- `poincareLiftMinus` lands in `unitSphere2`. -/
theorem poincareLiftMinus_mem_unitSphere2 (p : ℝ × ℝ) : poincareLiftMinus p ∈ unitSphere2 := by
  have hpos : poincareDelta p ≠ 0 := (poincareDelta_pos p).ne'
  rw [mem_unitSphere2_iff, poincareLiftMinus_apply]; dsimp only
  simp only [neg_sq, div_pow, one_pow, ← add_div]
  rw [div_eq_one_iff_eq (pow_ne_zero 2 hpos)]; exact (poincareDelta_sq p).symm

/-- `poincareLiftMinus` lands in the canonical unit sphere in `EuclideanSpace ℝ (Fin 3)`. -/
theorem poincareLiftMinus_mem_euclideanSphere (p : ℝ × ℝ) :
    toEuclidean3 (poincareLiftMinus p) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (mem_unitSphere2_iff_mem_euclideanSphere _).mp (poincareLiftMinus_mem_unitSphere2 p)

/-- `poincareLiftMinus` lands in `lowerHemisphere`. -/
theorem poincareLiftMinus_mem_lowerHemisphere (p : ℝ × ℝ) :
    poincareLiftMinus p ∈ lowerHemisphere :=
  ⟨poincareLiftMinus_mem_unitSphere2 p, neg_lt_zero.mpr (div_pos one_pos (poincareDelta_pos p))⟩

/-- For `0 < φ`, `poincareLiftPlus (φ, ψ)` belongs to `chartUk 0`. -/
theorem poincareLiftPlus_mem_chartUk_zero {φ ψ : ℝ} (hφ : 0 < φ) :
    poincareLiftPlus (φ, ψ) ∈ chartUk 0 :=
  ⟨poincareLiftPlus_mem_unitSphere2 (φ, ψ), div_pos hφ (poincareDelta_pos (φ, ψ))⟩

/-- For `φ < 0`, `poincareLiftPlus (φ, ψ)` belongs to `chartVk 0`. -/
theorem poincareLiftPlus_mem_chartVk_zero {φ ψ : ℝ} (hφ : φ < 0) :
    poincareLiftPlus (φ, ψ) ∈ chartVk 0 :=
  ⟨poincareLiftPlus_mem_unitSphere2 (φ, ψ), div_neg_of_neg_of_pos hφ (poincareDelta_pos (φ, ψ))⟩

/-- For `0 < ψ`, `poincareLiftPlus (φ, ψ)` belongs to `chartUk 1`. -/
theorem poincareLiftPlus_mem_chartUk_one {φ ψ : ℝ} (hψ : 0 < ψ) :
    poincareLiftPlus (φ, ψ) ∈ chartUk 1 :=
  ⟨poincareLiftPlus_mem_unitSphere2 (φ, ψ), div_pos hψ (poincareDelta_pos (φ, ψ))⟩

/-- For `ψ < 0`, `poincareLiftPlus (φ, ψ)` belongs to `chartVk 1`. -/
theorem poincareLiftPlus_mem_chartVk_one {φ ψ : ℝ} (hψ : ψ < 0) :
    poincareLiftPlus (φ, ψ) ∈ chartVk 1 :=
  ⟨poincareLiftPlus_mem_unitSphere2 (φ, ψ), div_neg_of_neg_of_pos hψ (poincareDelta_pos (φ, ψ))⟩

/-- Positive-chart central projection `g_k^+(y) = (y_m / y_k, y_n / y_k)` (`m < n`, `m, n ≠ k`) in
`(λ₂, λ₁)` ordering. -/
noncomputable def poincareProjPlus (k : Fin 3) (y : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  Fin.cases (y.2.1 / y.1, y.2.2 / y.1)
    (Fin.cases (y.1 / y.2.1, y.2.2 / y.2.1) (fun _ ↦ (y.1 / y.2.2, y.2.1 / y.2.2))) k

/-- Negative-chart central projection `g_k^-(y) = -g_k^+(y)`. -/
noncomputable def poincareProjMinus (k : Fin 3) (y : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (-(poincareProjPlus k y).1, -(poincareProjPlus k y).2)

theorem poincareProjPlus_def (k : Fin 3) (y : ℝ × ℝ × ℝ) :
    poincareProjPlus k y = Fin.cases (y.2.1 / y.1, y.2.2 / y.1)
      (Fin.cases (y.1 / y.2.1, y.2.2 / y.2.1) (fun _ ↦ (y.1 / y.2.2, y.2.1 / y.2.2))) k := (rfl)

theorem poincareProjMinus_def (k : Fin 3) (y : ℝ × ℝ × ℝ) :
    poincareProjMinus k y = (-(poincareProjPlus k y).1, -(poincareProjPlus k y).2) := (rfl)

@[simp, grind =] theorem poincareProjPlus_zero (y : ℝ × ℝ × ℝ) :
    poincareProjPlus 0 y = (y.2.1 / y.1, y.2.2 / y.1) := (rfl)

@[simp, grind =] theorem poincareProjPlus_one (y : ℝ × ℝ × ℝ) :
    poincareProjPlus 1 y = (y.1 / y.2.1, y.2.2 / y.2.1) := (rfl)

@[simp, grind =] theorem poincareProjPlus_two (y : ℝ × ℝ × ℝ) :
    poincareProjPlus 2 y = (y.1 / y.2.2, y.2.1 / y.2.2) := (rfl)

@[simp, grind =] theorem poincareProjMinus_eq_neg (k : Fin 3) (y : ℝ × ℝ × ℝ) :
    poincareProjMinus k y = -poincareProjPlus k y := (rfl)

/-- Chart `k = 0` projection of `poincareLiftPlus (φ, ψ)` gives `(ψ / φ, 1 / φ)` for `φ ≠ 0`. -/
theorem poincareProjPlus_zero_comp_liftPlus {φ ψ : ℝ} (hφ : φ ≠ 0) :
    (poincareProjPlus 0 ∘ poincareLiftPlus) (φ, ψ) = (ψ / φ, 1 / φ) := by
  have hΔ : poincareDelta (φ, ψ) ≠ 0 := (poincareDelta_pos (φ, ψ)).ne'
  simp only [Function.comp_apply, poincareLiftPlus_apply, poincareProjPlus_zero]
  ext <;> field_simp [hφ, hΔ]

/-- Chart `k = 1` projection of `poincareLiftPlus (φ, ψ)` gives `(φ / ψ, 1 / ψ)` for `ψ ≠ 0`. -/
theorem poincareProjPlus_one_comp_liftPlus {φ ψ : ℝ} (hψ : ψ ≠ 0) :
    (poincareProjPlus 1 ∘ poincareLiftPlus) (φ, ψ) = (φ / ψ, 1 / ψ) := by
  have hΔ : poincareDelta (φ, ψ) ≠ 0 := (poincareDelta_pos (φ, ψ)).ne'
  simp only [Function.comp_apply, poincareLiftPlus_apply, poincareProjPlus_one]
  ext <;> field_simp [hψ, hΔ]

/-- Left inverse identity `(poincareProjPlus 2 ∘ poincareLiftPlus) p = p`. -/
theorem poincareProjPlus_two_comp_liftPlus (p : ℝ × ℝ) :
    (poincareProjPlus 2 ∘ poincareLiftPlus) p = p := by
  have hΔ : poincareDelta p ≠ 0 := (poincareDelta_pos p).ne'
  simp only [Function.comp_apply, poincareLiftPlus_apply, poincareProjPlus_two]
  ext <;> field_simp [hΔ]

/-- Left inverse identity `(poincareProjPlus 2 ∘ poincareLiftMinus) p = p`. -/
theorem poincareProjPlus_two_comp_liftMinus (p : ℝ × ℝ) :
    (poincareProjPlus 2 ∘ poincareLiftMinus) p = p := by
  have hΔ : poincareDelta p ≠ 0 := (poincareDelta_pos p).ne'
  simp only [Function.comp_apply, poincareLiftMinus_apply, poincareProjPlus_two]
  ext <;> field_simp [hΔ]

/-- Right inverse identity `poincareLiftPlus (poincareProjPlus 2 y) = y` on `upperHemisphere`. -/
theorem poincareLiftPlus_comp_projPlus_two {y : ℝ × ℝ × ℝ} (hy : y ∈ upperHemisphere) :
    poincareLiftPlus (poincareProjPlus 2 y) = y := by
  rcases hy with ⟨hyS, hy3⟩; rw [mem_unitSphere2_iff] at hyS
  have hy3_ne : y.2.2 ≠ 0 := hy3.ne'
  have hΔ_sq : poincareDelta (poincareProjPlus 2 y) ^ 2 = (1 / y.2.2) ^ 2 := by
    rw [poincareDelta_sq, poincareProjPlus_two]; dsimp only; field_simp [hy3_ne]; nlinarith [hyS]
  have hΔ_eq : poincareDelta (poincareProjPlus 2 y) = 1 / y.2.2 := by
    have h1 : 0 < poincareDelta (poincareProjPlus 2 y) := poincareDelta_pos _
    have h2 : 0 < 1 / y.2.2 := div_pos one_pos hy3; nlinarith
  rw [poincareLiftPlus_apply, hΔ_eq, poincareProjPlus_two]; ext <;> field_simp [hy3_ne]

/-- Right inverse identity `poincareLiftMinus (poincareProjPlus 2 y) = y` on `lowerHemisphere`. -/
theorem poincareLiftMinus_comp_projPlus_two {y : ℝ × ℝ × ℝ} (hy : y ∈ lowerHemisphere) :
    poincareLiftMinus (poincareProjPlus 2 y) = y := by
  rcases hy with ⟨hyS, hy3⟩; rw [mem_unitSphere2_iff] at hyS
  have hy3_ne : y.2.2 ≠ 0 := hy3.ne
  have hΔ_sq : poincareDelta (poincareProjPlus 2 y) ^ 2 = (-1 / y.2.2) ^ 2 := by
    rw [poincareDelta_sq, poincareProjPlus_two]; dsimp only; field_simp [hy3_ne]; nlinarith [hyS]
  have hΔ_eq : poincareDelta (poincareProjPlus 2 y) = -1 / y.2.2 := by
    have h1 : 0 < poincareDelta (poincareProjPlus 2 y) := poincareDelta_pos _
    have h2 : 0 < -1 / y.2.2 := div_pos_of_neg_of_neg (by norm_num) hy3
    nlinarith
  rw [poincareLiftMinus_apply, hΔ_eq, poincareProjPlus_two]; ext <;> field_simp [hy3_ne]

end LiftAndProjection

end Papers.arxiv_2605_07198
