module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyin Wang, "Primitive inhomogeneous
   approximation for fixed non-singular frequencies", arXiv:2606.04371,
   https://arxiv.org/abs/2606.04371. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Torus.KroneckerApprox
public import PaperLib.RingTheory.Frobenius.HilbertKunz.LatticeCount
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Function.Floor

/-!
# Foundational Definitions for Primitive Inhomogeneous Approximation

This module sets up the core objects and basic APIs for Xueyin Wang's paper
*"Primitive inhomogeneous approximation for fixed non-singular frequencies"* (`arXiv:2606.04371`,
`arXiv math.DS (2026)`).

## Main declarations

- **Fundamental cube & fractional part**: `unitCube`, `fractVec`, `measurable_fractVec`,
  `torusMk_fractVec`, `fractVec_eq_fractVec_iff_torusMk_eq`.
- **Torus supremum norm**: `torusInfNorm`, `isLeast_torusInfNorm`, `torusInfNorm_eq_norm_round`,
  `torusInfNorm_eq_norm_torusMk`, `torusInfNorm_sub_eq_dist_torusMk`, `continuous_torusInfNorm`,
  `measurable_torusInfNorm`.
- **Non-singular frequencies & separation**: `IsGoodScaleSequence`, `NonSingularFreq`,
  `isNonResonantModZ_of_mem_nonSingularFreq`, `mem_nonSingularFreq_add_intCast_iff`,
  `IsSeparated`.
- **Jordan measurability**: `IsJordanMeasurable`, `isJordanMeasurable_unitCube`,
  `IsJordanMeasurable.nullMeasurableSet`, `IsJordanMeasurable.inter`,
  `IsJordanMeasurable.union`, `IsJordanMeasurable.sdiff`, `isJordanMeasurable_biUnion`.
- **Primitivity & approximation distance**: `gcdVec`, `dvd_gcdVec_iff`,
  `gcdVec_eq_one_iff_forall_prime`, `primitiveSet`, `primApproxDist`,
  `exists_mem_primApproxDist_eq`, `isLeast_primApproxDist`.
- **Shrinking targets & Euler-product constant**: `targetRadius`, `targetBox`, `shrinkingTarget`,
  `measurableSet_shrinkingTarget`, `isJordanMeasurable_shrinkingTarget`, `deltaConst`,
  `deltaConst_pos`, `deltaConst_lt_one`, `tendsto_prod_primesBelow_deltaConst`.

## Source correspondence

- Section 1 (Introduction): `torusInfNorm`, `IsGoodScaleSequence`, `NonSingularFreq`, `gcdVec`,
  `primApproxDist`.
- Section 2 (Preliminaries): `unitCube`, `fractVec`, `IsSeparated`.
- Section 3 (Primitive discrepancy estimates): `primitiveSet`, `IsJordanMeasurable`,
  `deltaConst`.
- Section 4 (Shrinking targets along good scales): `targetRadius`, `targetBox`, `shrinkingTarget`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_04371

open MeasureTheory

/-! ### Half-open unit cube and fractional-part vector -/

section UnitCubeAndFract

/-- The half-open unit cube `[0, 1)^d` in `Fin d → ℝ`, used as the fundamental domain for
`UnitAddTorus (Fin d)`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1

/-- Unfolding lemma for `unitCube`. -/
lemma unitCube_def (d : ℕ) :
    unitCube d = Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1 :=
  rfl

/-- Coordinatewise membership characterization for `unitCube`. -/
@[simp, grind =]
lemma mem_unitCube_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitCube d ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i < 1 := by
  simp [unitCube_def]

/-- The origin `0` belongs to `unitCube d`. -/
lemma zero_mem_unitCube (d : ℕ) : (0 : Fin d → ℝ) ∈ unitCube d := by
  simp

/-- The half-open unit cube `unitCube d` is nonempty. -/
lemma nonempty_unitCube (d : ℕ) : (unitCube d).Nonempty :=
  ⟨0, zero_mem_unitCube d⟩

/-- The half-open unit cube `unitCube d` is convex. -/
theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) :=
  convex_pi fun _ _ ↦ convex_Ico (0 : ℝ) 1

/-- The half-open unit cube `unitCube d` is Borel measurable. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- The half-open unit cube `unitCube d` has Lebesgue measure `1`. -/
theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  rw [unitCube_def, volume_pi_pi]
  simp [Real.volume_Ico]

/-- The half-open unit cube `unitCube d` has real Lebesgue volume `1`. -/
theorem volume_real_unitCube (d : ℕ) : volume.real (unitCube d) = 1 :=
  PaperLib.MeasureTheory.volume_real_pi_Ico_zero_one d

/-- The frontier of `unitCube d` has Lebesgue measure zero. -/
theorem volume_frontier_unitCube (d : ℕ) : volume (frontier (unitCube d)) = 0 :=
  PaperLib.MeasureTheory.volume_frontier_unitCube d

/-- The half-open unit cube `unitCube d` is bounded. -/
theorem isBounded_unitCube (d : ℕ) : Bornology.IsBounded (unitCube d) :=
  PaperLib.MeasureTheory.isBounded_unitCube d

/-- The coordinatewise fractional-part map `{x} = (Int.fract (x i))_i` on `Fin d → ℝ`. -/
def fractVec {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ Int.fract (x i)

/-- Unfolding lemma for `fractVec`. -/
lemma fractVec_def {d : ℕ} (x : Fin d → ℝ) :
    fractVec x = fun i ↦ Int.fract (x i) :=
  rfl

/-- Coordinate evaluation of `fractVec`. -/
@[simp, grind =]
lemma fractVec_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    fractVec x i = Int.fract (x i) :=
  rfl

/-- Expansion of `fractVec x` as `x` minus its coordinatewise integer floor. -/
lemma fractVec_eq_sub_floor {d : ℕ} (x : Fin d → ℝ) :
    fractVec x = x - fun i ↦ (⌊x i⌋ : ℝ) := by
  ext i
  rw [fractVec_apply, Pi.sub_apply, Int.fract]

/-- Decomposition `x = ⌊x⌋ + {x}` in `Fin d → ℝ`. -/
lemma floor_add_fractVec {d : ℕ} (x : Fin d → ℝ) :
    (fun i ↦ (⌊x i⌋ : ℝ)) + fractVec x = x := by
  ext i
  simp [Int.floor_add_fract]

/-- Every fractional-part vector `fractVec x` belongs to `unitCube d`. -/
lemma fractVec_mem_unitCube {d : ℕ} (x : Fin d → ℝ) : fractVec x ∈ unitCube d := by
  simp [Int.fract_nonneg, Int.fract_lt_one]

/-- On `unitCube d`, `fractVec` acts as the identity. -/
lemma fractVec_eq_self_of_mem_unitCube {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    fractVec x = x := by
  ext i
  exact Int.fract_eq_self.mpr ((mem_unitCube_iff.mp hx) i)

/-- `fractVec x = x` if and only if `x ∈ unitCube d`. -/
lemma fractVec_eq_self_iff {d : ℕ} {x : Fin d → ℝ} : fractVec x = x ↔ x ∈ unitCube d :=
  ⟨fun h ↦ h ▸ fractVec_mem_unitCube x, fractVec_eq_self_of_mem_unitCube⟩

/-- `fractVec` is idempotent. -/
@[simp]
lemma fractVec_fractVec {d : ℕ} (x : Fin d → ℝ) : fractVec (fractVec x) = fractVec x :=
  fractVec_eq_self_of_mem_unitCube (fractVec_mem_unitCube x)

/-- `fractVec` sends `0` to `0`. -/
@[simp]
lemma fractVec_zero (d : ℕ) : fractVec (0 : Fin d → ℝ) = 0 := by
  ext i
  simp

/-- `fractVec` vanishes on integer coordinate vectors. -/
@[simp]
lemma fractVec_intCast {d : ℕ} (k : Fin d → ℤ) :
    fractVec (fun i ↦ (k i : ℝ)) = 0 := by
  ext i
  simp

/-- `fractVec` is invariant under adding an integer coordinate vector on the right. -/
@[simp]
lemma fractVec_add_intCast {d : ℕ} (x : Fin d → ℝ) (k : Fin d → ℤ) :
    fractVec (x + fun i ↦ (k i : ℝ)) = fractVec x := by
  ext i
  simp [Int.fract_add_intCast]

/-- `fractVec` is invariant under adding an integer coordinate vector on the left. -/
@[simp]
lemma fractVec_intCast_add {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    fractVec ((fun i ↦ (k i : ℝ)) + x) = fractVec x := by
  rw [add_comm, fractVec_add_intCast]

/-- `fractVec` is invariant under subtracting an integer coordinate vector. -/
@[simp]
lemma fractVec_sub_intCast {d : ℕ} (x : Fin d → ℝ) (k : Fin d → ℤ) :
    fractVec (x - fun i ↦ (k i : ℝ)) = fractVec x := by
  ext i
  simp [Int.fract_sub_intCast]

/-- Projecting `fractVec x` to `UnitAddTorus (Fin d)` agrees with projecting `x`. -/
@[simp]
theorem torusMk_fractVec {d : ℕ} (x : Fin d → ℝ) :
    UnitAddTorus.torusMk (fractVec x) = UnitAddTorus.torusMk x := by
  rw [UnitAddTorus.torusMk_eq_iff]
  refine ⟨fun i ↦ ⌊x i⌋, ?_⟩
  ext i
  simp [Int.fract_add_floor]

/-- Two vectors have the same fractional-part vector iff they have the same torus projection. -/
theorem fractVec_eq_fractVec_iff_torusMk_eq {d : ℕ} {x y : Fin d → ℝ} :
    fractVec x = fractVec y ↔ UnitAddTorus.torusMk x = UnitAddTorus.torusMk y := by
  constructor
  · intro h
    rw [← torusMk_fractVec x, ← torusMk_fractVec y, h]
  · intro h
    obtain ⟨k, rfl⟩ := UnitAddTorus.torusMk_eq_iff.mp h
    rw [fractVec_add_intCast]

/-- `fractVec` is Borel measurable. -/
@[fun_prop]
theorem measurable_fractVec {d : ℕ} : Measurable (fractVec (d := d)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_fract.comp (measurable_pi_apply i)

end UnitCubeAndFract

/-! ### Torus supremum norm -/

section TorusInfNorm

/-- The torus supremum norm `‖x‖_{𝕋^d, ∞} = min_{k ∈ ℤ^d} ‖x - k‖_∞` on `Fin d → ℝ`. -/
def torusInfNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ⨅ k : Fin d → ℤ, ‖x - fun i ↦ (k i : ℝ)‖

/-- Unfolding lemma for `torusInfNorm`. -/
lemma torusInfNorm_def {d : ℕ} (x : Fin d → ℝ) :
    torusInfNorm x = ⨅ k : Fin d → ℤ, ‖x - fun i ↦ (k i : ℝ)‖ :=
  rfl

private lemma bddBelow_torusInfNorm_range {d : ℕ} (x : Fin d → ℝ) :
    BddBelow (Set.range fun k : Fin d → ℤ ↦ ‖x - fun i ↦ (k i : ℝ)‖) :=
  ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩

/-- `torusInfNorm x` is always nonnegative. -/
lemma torusInfNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ torusInfNorm x :=
  le_ciInf fun _ ↦ norm_nonneg _

/-- `torusInfNorm x` is bounded above by `‖x - k‖_∞` for every integer vector `k`. -/
lemma torusInfNorm_le_norm_sub_intCast {d : ℕ} (x : Fin d → ℝ) (k : Fin d → ℤ) :
    torusInfNorm x ≤ ‖x - fun i ↦ (k i : ℝ)‖ :=
  ciInf_le (bddBelow_torusInfNorm_range x) k

/-- `torusInfNorm x` is bounded above by `‖x‖_∞`. -/
lemma torusInfNorm_le_norm {d : ℕ} (x : Fin d → ℝ) : torusInfNorm x ≤ ‖x‖ := by
  have h := torusInfNorm_le_norm_sub_intCast x 0
  have hz : (x - fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = x := by
    ext i
    simp
  rwa [hz] at h

/-- `torusInfNorm x` is attained at the coordinatewise rounded integer vector `i ↦ round (x i)`. -/
theorem torusInfNorm_eq_norm_round {d : ℕ} (x : Fin d → ℝ) :
    torusInfNorm x = ‖x - fun i ↦ (round (x i) : ℝ)‖ := by
  refine le_antisymm (torusInfNorm_le_norm_sub_intCast x fun i ↦ round (x i)) ?_
  refine le_ciInf fun k ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  calc
    ‖(x - fun j ↦ (round (x j) : ℝ)) i‖ = |x i - (round (x i) : ℝ)| := by simp [Real.norm_eq_abs]
    _ ≤ |x i - (k i : ℝ)| := round_le (x i) (k i)
    _ = ‖(x - fun j ↦ (k j : ℝ)) i‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖x - fun j ↦ (k j : ℝ)‖ := norm_le_pi_norm (x - fun j ↦ (k j : ℝ)) i

/-- The infimum defining `torusInfNorm x` is attained at some integer vector `k : Fin d → ℤ`. -/
theorem exists_torusInfNorm_eq {d : ℕ} (x : Fin d → ℝ) :
    ∃ k : Fin d → ℤ, torusInfNorm x = ‖x - fun i ↦ (k i : ℝ)‖ :=
  ⟨fun i ↦ round (x i), torusInfNorm_eq_norm_round x⟩

/-- `torusInfNorm x` is the least element of `{‖x - k‖ | k ∈ ℤ^d}`. -/
theorem isLeast_torusInfNorm {d : ℕ} (x : Fin d → ℝ) :
    IsLeast {r : ℝ | ∃ k : Fin d → ℤ, r = ‖x - fun i ↦ (k i : ℝ)‖} (torusInfNorm x) := by
  refine ⟨⟨fun i ↦ round (x i), torusInfNorm_eq_norm_round x⟩, ?_⟩
  rintro r ⟨k, rfl⟩
  exact torusInfNorm_le_norm_sub_intCast x k

/-- `torusInfNorm x` equals the quotient norm `‖UnitAddTorus.torusMk x‖` on `UnitAddTorus (Fin d)`.
-/
theorem torusInfNorm_eq_norm_torusMk {d : ℕ} (x : Fin d → ℝ) :
    torusInfNorm x = ‖UnitAddTorus.torusMk x‖ := by
  rw [torusInfNorm_eq_norm_round, Pi.norm_def, Pi.norm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm, UnitAddTorus.torusMk_apply, UnitAddCircle.norm_eq]
  simp [Real.norm_eq_abs]

/-- `torusInfNorm (x - y)` equals the metric distance between `torusMk x` and `torusMk y`. -/
theorem torusInfNorm_sub_eq_dist_torusMk {d : ℕ} (x y : Fin d → ℝ) :
    torusInfNorm (x - y) = dist (UnitAddTorus.torusMk x) (UnitAddTorus.torusMk y) := by
  rw [dist_eq_norm, ← UnitAddTorus.torusMk_sub, torusInfNorm_eq_norm_torusMk]

/-- `torusInfNorm` is invariant under adding an integer coordinate vector on the right. -/
@[simp]
lemma torusInfNorm_add_intCast {d : ℕ} (x : Fin d → ℝ) (k : Fin d → ℤ) :
    torusInfNorm (x + fun i ↦ (k i : ℝ)) = torusInfNorm x := by
  rw [torusInfNorm_eq_norm_torusMk, torusInfNorm_eq_norm_torusMk, UnitAddTorus.torusMk_add_intCast]

/-- `torusInfNorm` is invariant under adding an integer coordinate vector on the left. -/
@[simp]
lemma torusInfNorm_intCast_add {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    torusInfNorm ((fun i ↦ (k i : ℝ)) + x) = torusInfNorm x := by
  rw [add_comm, torusInfNorm_add_intCast]

/-- `torusInfNorm` is invariant under subtracting an integer coordinate vector. -/
@[simp]
lemma torusInfNorm_sub_intCast {d : ℕ} (x : Fin d → ℝ) (k : Fin d → ℤ) :
    torusInfNorm (x - fun i ↦ (k i : ℝ)) = torusInfNorm x := by
  have heq : (x - fun i ↦ (k i : ℝ)) = x + fun i ↦ ((-k) i : ℝ) := by
    ext i
    simp [sub_eq_add_neg]
  rw [heq, torusInfNorm_add_intCast]

/-- `torusInfNorm` vanishes at `0`. -/
@[simp]
lemma torusInfNorm_zero (d : ℕ) : torusInfNorm (0 : Fin d → ℝ) = 0 := by
  rw [torusInfNorm_eq_norm_torusMk, UnitAddTorus.torusMk_zero, norm_zero]

/-- `torusInfNorm` vanishes on integer coordinate vectors. -/
@[simp]
lemma torusInfNorm_intCast {d : ℕ} (k : Fin d → ℤ) :
    torusInfNorm (fun i ↦ (k i : ℝ)) = 0 := by
  rw [torusInfNorm_eq_norm_torusMk, UnitAddTorus.torusMk_intCast, norm_zero]

/-- `torusInfNorm` is invariant under negation. -/
@[simp]
lemma torusInfNorm_neg {d : ℕ} (x : Fin d → ℝ) : torusInfNorm (-x) = torusInfNorm x := by
  rw [torusInfNorm_eq_norm_torusMk, torusInfNorm_eq_norm_torusMk, UnitAddTorus.torusMk_neg,
    norm_neg]

/-- `torusInfNorm` of `x - y` is symmetric in `x` and `y`. -/
lemma torusInfNorm_sub_comm {d : ℕ} (x y : Fin d → ℝ) :
    torusInfNorm (x - y) = torusInfNorm (y - x) := by
  rw [← torusInfNorm_neg, neg_sub]

/-- `torusInfNorm` agrees on `fractVec x` and `x`. -/
@[simp]
lemma torusInfNorm_fractVec {d : ℕ} (x : Fin d → ℝ) :
    torusInfNorm (fractVec x) = torusInfNorm x := by
  rw [torusInfNorm_eq_norm_torusMk, torusInfNorm_eq_norm_torusMk, torusMk_fractVec]

/-- `torusInfNorm (fractVec x - fractVec y)` equals `torusInfNorm (x - y)`. -/
@[simp]
lemma torusInfNorm_fractVec_sub_fractVec {d : ℕ} (x y : Fin d → ℝ) :
    torusInfNorm (fractVec x - fractVec y) = torusInfNorm (x - y) := by
  rw [torusInfNorm_sub_eq_dist_torusMk, torusMk_fractVec, torusMk_fractVec,
    ← torusInfNorm_sub_eq_dist_torusMk]

/-- `torusInfNorm x` is always at most `1 / 2`. -/
lemma torusInfNorm_le_half {d : ℕ} (x : Fin d → ℝ) : torusInfNorm x ≤ 1 / 2 := by
  rw [torusInfNorm_eq_norm_round, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  simpa [Real.norm_eq_abs] using abs_sub_round (x i)

/-- Triangle inequality for `torusInfNorm`. -/
lemma torusInfNorm_add_le {d : ℕ} (x y : Fin d → ℝ) :
    torusInfNorm (x + y) ≤ torusInfNorm x + torusInfNorm y := by
  simp only [torusInfNorm_eq_norm_torusMk, UnitAddTorus.torusMk_add]
  exact norm_add_le _ _

/-- `torusInfNorm x = 0` if and only if `x` is an integer coordinate vector. -/
theorem torusInfNorm_eq_zero_iff {d : ℕ} {x : Fin d → ℝ} :
    torusInfNorm x = 0 ↔ ∃ k : Fin d → ℤ, x = fun i ↦ (k i : ℝ) := by
  rw [torusInfNorm_eq_norm_torusMk, norm_eq_zero, UnitAddTorus.torusMk_eq_zero_iff]

/-- `torusInfNorm` is continuous on `Fin d → ℝ`. -/
@[fun_prop]
theorem continuous_torusInfNorm {d : ℕ} : Continuous (torusInfNorm (d := d)) := by
  have hfun : (torusInfNorm (d := d)) = fun x ↦ ‖UnitAddTorus.torusMk x‖ :=
    funext torusInfNorm_eq_norm_torusMk
  rw [hfun]
  exact continuous_norm.comp UnitAddTorus.continuous_torusMk

/-- `torusInfNorm` is Borel measurable on `Fin d → ℝ`. -/
@[fun_prop]
theorem measurable_torusInfNorm {d : ℕ} : Measurable (torusInfNorm (d := d)) :=
  continuous_torusInfNorm.measurable

end TorusInfNorm

/-! ### Non-singular frequencies and separated point families -/

section NonSingularAndSeparated

/-- `IsGoodScaleSequence d α c₀ N` means `c₀ > 0`, `N j ≥ 1` diverges to `∞`, and along every
scale `N j` the orbit `{nα : 1 ≤ n ≤ N j}` stays at torus distance at least
`c₀ * (N j) ^ (-1 / d)` from `0`. -/
def IsGoodScaleSequence (d : ℕ) (α : Fin d → ℝ) (c₀ : ℝ) (N : ℕ → ℕ) : Prop :=
  0 < c₀ ∧ (∀ j, 1 ≤ N j) ∧ Filter.Tendsto N Filter.atTop Filter.atTop ∧
    ∀ j n, 1 ≤ n → n ≤ N j → c₀ * (N j : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤ torusInfNorm ((n : ℝ) • α)

/-- Unfolding lemma for `IsGoodScaleSequence`. -/
lemma isGoodScaleSequence_def (d : ℕ) (α : Fin d → ℝ) (c₀ : ℝ) (N : ℕ → ℕ) :
    IsGoodScaleSequence d α c₀ N =
      (0 < c₀ ∧ (∀ j, 1 ≤ N j) ∧ Filter.Tendsto N Filter.atTop Filter.atTop ∧
        ∀ j n, 1 ≤ n → n ≤ N j →
          c₀ * (N j : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤ torusInfNorm ((n : ℝ) • α)) :=
  rfl

/-- Characterization of `IsGoodScaleSequence`. -/
@[grind =]
lemma isGoodScaleSequence_iff {d : ℕ} {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ} :
    IsGoodScaleSequence d α c₀ N ↔
      0 < c₀ ∧ (∀ j, 1 ≤ N j) ∧ Filter.Tendsto N Filter.atTop Filter.atTop ∧
        ∀ j n, 1 ≤ n → n ≤ N j →
          c₀ * (N j : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤ torusInfNorm ((n : ℝ) • α) :=
  Iff.rfl

/-- Positivity of the constant `c₀` in a good scale sequence. -/
lemma IsGoodScaleSequence.pos {d : ℕ} {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ}
    (h : IsGoodScaleSequence d α c₀ N) : 0 < c₀ :=
  h.1

/-- Lower bound `1 ≤ N j` for a good scale sequence. -/
lemma IsGoodScaleSequence.one_le {d : ℕ} {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ}
    (h : IsGoodScaleSequence d α c₀ N) (j : ℕ) : 1 ≤ N j :=
  h.2.1 j

/-- Positivity of `(N j : ℝ)` for a good scale sequence. -/
lemma IsGoodScaleSequence.pos_natCast {d : ℕ} {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ}
    (h : IsGoodScaleSequence d α c₀ N) (j : ℕ) : (0 : ℝ) < (N j : ℝ) :=
  Nat.cast_pos.mpr (h.one_le j)

/-- Divergence `N j → ∞` for a good scale sequence. -/
lemma IsGoodScaleSequence.tendsto {d : ℕ} {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ}
    (h : IsGoodScaleSequence d α c₀ N) : Filter.Tendsto N Filter.atTop Filter.atTop :=
  h.2.2.1

/-- Torus-norm lower bound along a good scale sequence. -/
lemma IsGoodScaleSequence.le_torusInfNorm {d : ℕ} {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ}
    (h : IsGoodScaleSequence d α c₀ N) {j n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N j) :
    c₀ * (N j : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤ torusInfNorm ((n : ℝ) • α) :=
  h.2.2.2 j n hn1 hnN

/-- `IsGoodScaleSequence` is invariant under adding an integer vector to `α`. -/
lemma isGoodScaleSequence_add_intCast_iff {d : ℕ} {α : Fin d → ℝ} (k : Fin d → ℤ)
    {c₀ : ℝ} {N : ℕ → ℕ} :
    IsGoodScaleSequence d (α + fun i ↦ (k i : ℝ)) c₀ N ↔ IsGoodScaleSequence d α c₀ N := by
  have hnorm : ∀ n : ℕ,
      torusInfNorm ((n : ℝ) • (α + fun i ↦ (k i : ℝ))) = torusInfNorm ((n : ℝ) • α) := by
    intro n
    have hvec : (n : ℝ) • (α + fun i ↦ (k i : ℝ)) =
        (n : ℝ) • α + fun i ↦ (((n : ℤ) * k i : ℤ) : ℝ) := by
      ext i
      simp
      ring
    rw [hvec, torusInfNorm_add_intCast]
  simp only [isGoodScaleSequence_iff, hnorm]

/-- The set `Λ^d` of non-singular simultaneous frequencies `α : Fin d → ℝ`: those for which
`1, α_1, …, α_d` are `ℚ`-linearly independent and admit a good scale sequence. -/
def NonSingularFreq (d : ℕ) : Set (Fin d → ℝ) :=
  {α | LinearIndependent ℚ (Fin.cons (1 : ℝ) α) ∧
    ∃ c₀ : ℝ, ∃ N : ℕ → ℕ, IsGoodScaleSequence d α c₀ N}

/-- Unfolding lemma for `NonSingularFreq`. -/
lemma nonSingularFreq_def (d : ℕ) :
    NonSingularFreq d =
      {α | LinearIndependent ℚ (Fin.cons (1 : ℝ) α) ∧
        ∃ c₀ : ℝ, ∃ N : ℕ → ℕ, IsGoodScaleSequence d α c₀ N} :=
  rfl

/-- Membership characterization for `NonSingularFreq`. -/
@[simp, grind =]
lemma mem_nonSingularFreq_iff {d : ℕ} {α : Fin d → ℝ} :
    α ∈ NonSingularFreq d ↔
      LinearIndependent ℚ (Fin.cons (1 : ℝ) α) ∧
        ∃ c₀ : ℝ, ∃ N : ℕ → ℕ, IsGoodScaleSequence d α c₀ N :=
  Iff.rfl

/-- Every frequency in `NonSingularFreq d` is non-resonant modulo `ℤ^d`. -/
theorem isNonResonantModZ_of_mem_nonSingularFreq {d : ℕ} {α : Fin d → ℝ}
    (hα : α ∈ NonSingularFreq d) : UnitAddTorus.IsNonResonantModZ α :=
  UnitAddTorus.isNonResonantModZ_of_linearIndependent_cons_one hα.1

/-- Adding an integer vector preserves modulo-`ℤ` non-resonance. -/
lemma isNonResonantModZ_add_intCast_iff {d : ℕ} {α : Fin d → ℝ} (k : Fin d → ℤ) :
    UnitAddTorus.IsNonResonantModZ (α + fun i ↦ (k i : ℝ)) ↔
      UnitAddTorus.IsNonResonantModZ α := by
  simp only [UnitAddTorus.isNonResonantModZ_iff]
  constructor
  · intro h γ hγ m hm
    refine h γ hγ (m + ∑ j : Fin d, γ j * k j) ?_
    push_cast
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    linarith
  · intro h γ hγ m hm
    refine h γ hγ (m - ∑ j : Fin d, γ j * k j) ?_
    push_cast
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] at hm
    linarith

/-- `NonSingularFreq d` is invariant under translation by `ℤ^d`. -/
theorem mem_nonSingularFreq_add_intCast_iff {d : ℕ} {α : Fin d → ℝ} (k : Fin d → ℤ) :
    (α + fun i ↦ (k i : ℝ)) ∈ NonSingularFreq d ↔ α ∈ NonSingularFreq d := by
  simp only [mem_nonSingularFreq_iff,
    ← UnitAddTorus.isNonResonantModZ_iff_linearIndependent_cons_one,
    isNonResonantModZ_add_intCast_iff, isGoodScaleSequence_add_intCast_iff]

/-- A family `a : ι → X` indexed by `S : Set ι` is `s`-separated if distinct indices in `S` have
images at distance at least `s`. -/
def IsSeparated {X : Type*} [PseudoMetricSpace X] (s : ℝ) {ι : Type*} (S : Set ι)
    (a : ι → X) : Prop :=
  ∀ ⦃n₁⦄, n₁ ∈ S → ∀ ⦃n₂⦄, n₂ ∈ S → n₁ ≠ n₂ → s ≤ dist (a n₁) (a n₂)

/-- Unfolding lemma for `IsSeparated`. -/
lemma isSeparated_def {X : Type*} [PseudoMetricSpace X] (s : ℝ) {ι : Type*} (S : Set ι)
    (a : ι → X) :
    IsSeparated s S a =
      (∀ ⦃n₁⦄, n₁ ∈ S → ∀ ⦃n₂⦄, n₂ ∈ S → n₁ ≠ n₂ → s ≤ dist (a n₁) (a n₂)) :=
  rfl

/-- Characterization of `IsSeparated`. -/
@[simp, grind =]
lemma isSeparated_iff {X : Type*} [PseudoMetricSpace X] {s : ℝ} {ι : Type*} {S : Set ι}
    {a : ι → X} :
    IsSeparated s S a ↔ ∀ ⦃n₁⦄, n₁ ∈ S → ∀ ⦃n₂⦄, n₂ ∈ S → n₁ ≠ n₂ → s ≤ dist (a n₁) (a n₂) :=
  Iff.rfl

/-- Separation is hereditary to subsets of the index set. -/
lemma IsSeparated.mono_set {X : Type*} [PseudoMetricSpace X] {s : ℝ} {ι : Type*} {S S' : Set ι}
    {a : ι → X} (hS : S' ⊆ S) (ha : IsSeparated s S a) : IsSeparated s S' a :=
  fun _ hn₁ _ hn₂ hne ↦ ha (hS hn₁) (hS hn₂) hne

/-- Decreasing the separation threshold preserves `IsSeparated`. -/
lemma IsSeparated.mono_dist {X : Type*} [PseudoMetricSpace X] {s s' : ℝ} {ι : Type*} {S : Set ι}
    {a : ι → X} (hs : s' ≤ s) (ha : IsSeparated s S a) : IsSeparated s' S a :=
  fun _ hn₁ _ hn₂ hne ↦ hs.trans (ha hn₁ hn₂ hne)

/-- Any family on the empty set is `s`-separated. -/
lemma isSeparated_empty {X : Type*} [PseudoMetricSpace X] (s : ℝ) {ι : Type*} (a : ι → X) :
    IsSeparated s (∅ : Set ι) a :=
  fun _ hn₁ ↦ False.elim hn₁

/-- Any family on a singleton set is `s`-separated. -/
lemma isSeparated_singleton {X : Type*} [PseudoMetricSpace X] (s : ℝ) {ι : Type*} (i : ι)
    (a : ι → X) : IsSeparated s ({i} : Set ι) a := by
  intro n₁ hn₁ n₂ hn₂ hne
  rw [Set.mem_singleton_iff] at hn₁ hn₂
  exact False.elim (hne (hn₁.trans hn₂.symm))

/-- An `s`-separated family with `0 < s` is injective on the index set `S`. -/
lemma IsSeparated.injOn_of_pos {X : Type*} [PseudoMetricSpace X] {s : ℝ} (hs : 0 < s)
    {ι : Type*} {S : Set ι} {a : ι → X} (ha : IsSeparated s S a) : Set.InjOn a S := by
  intro n₁ hn₁ n₂ hn₂ heq
  by_contra hne
  have hle : s ≤ dist (a n₁) (a n₂) := ha hn₁ hn₂ hne
  rw [heq, dist_self] at hle
  linarith

end NonSingularAndSeparated

/-! ### Jordan measurability in the unit cube -/

section JordanMeasurable

/-- A subset `A ⊆ unitCube d` is Jordan measurable if its topological frontier has Lebesgue
measure zero. -/
def IsJordanMeasurable {d : ℕ} (A : Set (Fin d → ℝ)) : Prop :=
  A ⊆ unitCube d ∧ volume (frontier A) = 0

/-- Unfolding lemma for `IsJordanMeasurable`. -/
lemma isJordanMeasurable_def {d : ℕ} (A : Set (Fin d → ℝ)) :
    IsJordanMeasurable A = (A ⊆ unitCube d ∧ volume (frontier A) = 0) :=
  rfl

/-- Characterization of `IsJordanMeasurable`. -/
@[simp, grind =]
lemma isJordanMeasurable_iff {d : ℕ} {A : Set (Fin d → ℝ)} :
    IsJordanMeasurable A ↔ A ⊆ unitCube d ∧ volume (frontier A) = 0 :=
  Iff.rfl

/-- A Jordan measurable set is contained in `unitCube d`. -/
lemma IsJordanMeasurable.subset_unitCube {d : ℕ} {A : Set (Fin d → ℝ)}
    (hA : IsJordanMeasurable A) : A ⊆ unitCube d :=
  hA.1

/-- A Jordan measurable set has `volume`-zero frontier. -/
lemma IsJordanMeasurable.volume_frontier {d : ℕ} {A : Set (Fin d → ℝ)}
    (hA : IsJordanMeasurable A) : volume (frontier A) = 0 :=
  hA.2

/-- Every Jordan measurable set in `unitCube d` is bounded. -/
lemma IsJordanMeasurable.isBounded {d : ℕ} {A : Set (Fin d → ℝ)}
    (hA : IsJordanMeasurable A) : Bornology.IsBounded A :=
  (isBounded_unitCube d).subset hA.1

/-- Every Jordan measurable set is `NullMeasurableSet` for `volume`. -/
lemma IsJordanMeasurable.nullMeasurableSet {d : ℕ} {A : Set (Fin d → ℝ)}
    (hA : IsJordanMeasurable A) : NullMeasurableSet A volume :=
  PaperLib.MeasureTheory.nullMeasurableSet_of_volume_frontier_eq_zero hA.2

/-- The unit cube `unitCube d` is Jordan measurable. -/
theorem isJordanMeasurable_unitCube (d : ℕ) : IsJordanMeasurable (unitCube d) :=
  ⟨Set.Subset.rfl, volume_frontier_unitCube d⟩

/-- The empty set is Jordan measurable. -/
theorem isJordanMeasurable_empty (d : ℕ) : IsJordanMeasurable (∅ : Set (Fin d → ℝ)) :=
  ⟨Set.empty_subset _, by simp⟩

/-- The intersection of two Jordan measurable sets is Jordan measurable. -/
theorem IsJordanMeasurable.inter {d : ℕ} {A B : Set (Fin d → ℝ)}
    (hA : IsJordanMeasurable A) (hB : IsJordanMeasurable B) : IsJordanMeasurable (A ∩ B) :=
  ⟨Set.inter_subset_left.trans hA.1,
    PaperLib.MeasureTheory.volume_frontier_inter_eq_zero hA.2 hB.2⟩

/-- The union of two Jordan measurable sets is Jordan measurable. -/
theorem IsJordanMeasurable.union {d : ℕ} {A B : Set (Fin d → ℝ)}
    (hA : IsJordanMeasurable A) (hB : IsJordanMeasurable B) : IsJordanMeasurable (A ∪ B) :=
  ⟨Set.union_subset hA.1 hB.1,
    PaperLib.MeasureTheory.volume_frontier_union_eq_zero hA.2 hB.2⟩

/-- The set difference of two Jordan measurable sets is Jordan measurable. -/
theorem IsJordanMeasurable.sdiff {d : ℕ} {A B : Set (Fin d → ℝ)}
    (hA : IsJordanMeasurable A) (hB : IsJordanMeasurable B) : IsJordanMeasurable (A \ B) :=
  ⟨Set.sdiff_subset.trans hA.1,
    PaperLib.MeasureTheory.volume_frontier_sdiff_eq_zero hA.2 hB.2⟩

/-- A finite union of Jordan measurable sets is Jordan measurable. -/
theorem isJordanMeasurable_biUnion {d : ℕ} {ι : Type*} {s : Set ι} (hs : s.Finite)
    {f : ι → Set (Fin d → ℝ)} (hf : ∀ i ∈ s, IsJordanMeasurable (f i)) :
    IsJordanMeasurable (⋃ i ∈ s, f i) :=
  ⟨Set.iUnion₂_subset fun i hi ↦ (hf i hi).1,
    PaperLib.MeasureTheory.volume_frontier_biUnion_eq_zero hs fun i hi ↦ (hf i hi).2⟩

/-- A `Finset`-indexed union of Jordan measurable sets is Jordan measurable. -/
theorem isJordanMeasurable_finset_biUnion {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → Set (Fin d → ℝ)} (hf : ∀ i ∈ s, IsJordanMeasurable (f i)) :
    IsJordanMeasurable (⋃ i ∈ s, f i) :=
  isJordanMeasurable_biUnion s.finite_toSet fun i hi ↦ hf i (Finset.mem_coe.mp hi)

end JordanMeasurable

/-! ### Joint gcd, primitive sets, and primitive approximation distance -/

section PrimitiveAndApproxDist

/-- The joint greatest common divisor `gcd(n, m₁, …, m_d)` of `n : ℕ` and `m : Fin d → ℤ`. -/
def gcdVec {d : ℕ} (n : ℕ) (m : Fin d → ℤ) : ℕ :=
  Nat.gcd n (Finset.univ.gcd fun i ↦ (m i).natAbs)

/-- Unfolding lemma for `gcdVec`. -/
lemma gcdVec_def {d : ℕ} (n : ℕ) (m : Fin d → ℤ) :
    gcdVec n m = Nat.gcd n (Finset.univ.gcd fun i ↦ (m i).natAbs) :=
  rfl

/-- `gcdVec n m` divides `n`. -/
lemma gcdVec_dvd_left {d : ℕ} (n : ℕ) (m : Fin d → ℤ) : gcdVec n m ∣ n :=
  Nat.gcd_dvd_left n _

/-- `gcdVec n m` divides `(m i).natAbs` for every coordinate `i`. -/
lemma gcdVec_dvd_coord {d : ℕ} (n : ℕ) (m : Fin d → ℤ) (i : Fin d) :
    gcdVec n m ∣ (m i).natAbs :=
  (Nat.gcd_dvd_right n _).trans (Finset.gcd_dvd (Finset.mem_univ i))

/-- `(gcdVec n m : ℤ)` divides `m i` for every coordinate `i`. -/
lemma intCast_gcdVec_dvd_coord {d : ℕ} (n : ℕ) (m : Fin d → ℤ) (i : Fin d) :
    (gcdVec n m : ℤ) ∣ m i :=
  Int.natCast_dvd.mpr (gcdVec_dvd_coord n m i)

/-- Divisibility characterization for `gcdVec`. -/
theorem dvd_gcdVec_iff {d : ℕ} {k n : ℕ} {m : Fin d → ℤ} :
    k ∣ gcdVec n m ↔ k ∣ n ∧ ∀ i : Fin d, k ∣ (m i).natAbs := by
  rw [gcdVec_def, Nat.dvd_gcd_iff, Finset.dvd_gcd_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- Integer-divisibility characterization for `gcdVec`. -/
theorem intCast_dvd_gcdVec_iff {d : ℕ} {k n : ℕ} {m : Fin d → ℤ} :
    k ∣ gcdVec n m ↔ k ∣ n ∧ ∀ i : Fin d, (k : ℤ) ∣ m i := by
  rw [dvd_gcdVec_iff]
  simp only [Int.natCast_dvd]

/-- `gcdVec 1 m = 1` for every `m : Fin d → ℤ`. -/
@[simp]
lemma gcdVec_one_left {d : ℕ} (m : Fin d → ℤ) : gcdVec 1 m = 1 :=
  Nat.gcd_one_left _

/-- Characterization of primitivity `gcdVec n m = 1` by non-existence of a common prime divisor. -/
theorem gcdVec_eq_one_iff_forall_prime {d : ℕ} {n : ℕ} {m : Fin d → ℤ} :
    gcdVec n m = 1 ↔ ∀ p : ℕ, Nat.Prime p → ¬ (p ∣ n ∧ ∀ i : Fin d, p ∣ (m i).natAbs) := by
  simp_rw [← dvd_gcdVec_iff]
  refine ⟨fun h p hp hdvd ↦ hp.not_dvd_one (h ▸ hdvd), fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  exact h p hp hdvd

/-- Integer-coordinate prime-divisor characterization of `gcdVec n m = 1`. -/
theorem gcdVec_eq_one_iff_forall_prime_int {d : ℕ} {n : ℕ} {m : Fin d → ℤ} :
    gcdVec n m = 1 ↔ ∀ p : ℕ, Nat.Prime p → ¬ (p ∣ n ∧ ∀ i : Fin d, (p : ℤ) ∣ m i) := by
  simpa only [Int.natCast_dvd] using (gcdVec_eq_one_iff_forall_prime (n := n) (m := m))

/-- The set `𝒫_b` of primitive positive integers `n ≥ 1` with respect to `α` and `b`. -/
def primitiveSet {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) : Set ℕ :=
  {n | 1 ≤ n ∧ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i) = 1}

/-- Unfolding lemma for `primitiveSet`. -/
lemma primitiveSet_def {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) :
    primitiveSet α b = {n | 1 ≤ n ∧ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i) = 1} :=
  rfl

/-- Membership characterization for `primitiveSet`. -/
@[simp, grind =]
lemma mem_primitiveSet_iff {d : ℕ} {α : Fin d → ℝ} {b : Fin d → ℤ} {n : ℕ} :
    n ∈ primitiveSet α b ↔ 1 ≤ n ∧ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i) = 1 :=
  Iff.rfl

/-- `1` always belongs to `primitiveSet α b`. -/
lemma one_mem_primitiveSet {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) :
    1 ∈ primitiveSet α b := by
  simp

/-- `0` never belongs to `primitiveSet α b`. -/
lemma zero_notMem_primitiveSet {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) :
    0 ∉ primitiveSet α b := by
  simp

/-- The primitive inhomogeneous approximation distance
`min { ‖γ - nα + m‖_∞ : m ∈ ℤ^d, gcd(n, m₁, …, m_d) = 1 }`. -/
def primApproxDist {d : ℕ} (α γ : Fin d → ℝ) (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ m : Fin d → ℤ, gcdVec n m = 1 ∧ r = ‖γ - (n : ℝ) • α + fun i ↦ (m i : ℝ)‖}

/-- Unfolding lemma for `primApproxDist`. -/
lemma primApproxDist_def {d : ℕ} (α γ : Fin d → ℝ) (n : ℕ) :
    primApproxDist α γ n =
      sInf {r : ℝ | ∃ m : Fin d → ℤ, gcdVec n m = 1 ∧ r = ‖γ - (n : ℝ) • α + fun i ↦ (m i : ℝ)‖} :=
  rfl

/-- `primApproxDist α γ n` is always nonnegative. -/
lemma primApproxDist_nonneg {d : ℕ} (α γ : Fin d → ℝ) (n : ℕ) : 0 ≤ primApproxDist α γ n :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Upper bound on `primApproxDist α γ n` from any primitive vector `m : Fin d → ℤ`. -/
lemma primApproxDist_le_of_gcdVec {d : ℕ} (α γ : Fin d → ℝ) {n : ℕ} {m : Fin d → ℤ}
    (hm : gcdVec n m = 1) :
    primApproxDist α γ n ≤ ‖γ - (n : ℝ) • α + fun i ↦ (m i : ℝ)‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨m, hm, rfl⟩

/-- When `1 ≤ d`, the infimum defining `primApproxDist α γ n` is a minimum. -/
theorem isLeast_primApproxDist {d : ℕ} (hd : 1 ≤ d) (α γ : Fin d → ℝ) (n : ℕ) :
    IsLeast
      {r : ℝ | ∃ m : Fin d → ℤ, gcdVec n m = 1 ∧ r = ‖γ - (n : ℝ) • α + fun i ↦ (m i : ℝ)‖}
      (primApproxDist α γ n) := by
  let m₀ : Fin d → ℤ := fun _ ↦ 1
  have hm₀ : gcdVec n m₀ = 1 := by
    rw [gcdVec_def]
    have hdvd : (Finset.univ.gcd fun i : Fin d ↦ (m₀ i).natAbs) ∣ 1 := by
      simpa [m₀] using
        Finset.gcd_dvd (f := fun i : Fin d ↦ (m₀ i).natAbs) (Finset.mem_univ (⟨0, hd⟩ : Fin d))
    rw [Nat.dvd_one.mp hdvd, Nat.gcd_one_right]
  let f : (Fin d → ℤ) → ℝ := fun m ↦ ‖γ - (n : ℝ) • α + fun i ↦ (m i : ℝ)‖
  let B : ℤ := ⌈f m₀ + ‖γ - (n : ℝ) • α‖⌉ + 1
  let box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-B) B
  let F : Finset (Fin d → ℤ) := box.filter (fun m ↦ gcdVec n m = 1)
  have hB1 : (1 : ℤ) ≤ B := by
    have h0 : 0 ≤ f m₀ + ‖γ - (n : ℝ) • α‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have := Int.ceil_nonneg h0
    dsimp [B]
    omega
  have hm₀_mem : m₀ ∈ F := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ?_, hm₀⟩
    dsimp [m₀]
    exact ⟨by omega, hB1⟩
  obtain ⟨m_min, hm_min_mem, hm_min⟩ := F.exists_min_image f ⟨m₀, hm₀_mem⟩
  have hleast : IsLeast
      {r : ℝ | ∃ m : Fin d → ℤ, gcdVec n m = 1 ∧ r = f m} (f m_min) := by
    refine ⟨⟨m_min, (Finset.mem_filter.mp hm_min_mem).2, rfl⟩, ?_⟩
    rintro r ⟨m, hm, rfl⟩
    by_cases hmbox : m ∈ box
    · exact hm_min m (Finset.mem_filter.mpr ⟨hmbox, hm⟩)
    · rw [Fintype.mem_piFinset] at hmbox
      push Not at hmbox
      obtain ⟨i, hi⟩ := hmbox
      rw [Finset.mem_Icc] at hi
      have hB_lt : (B : ℝ) < |(m i : ℝ)| := by
        have hltz : B < |m i| := by
          rcases le_or_gt 0 (m i) with hpos | hneg
          · rw [abs_of_nonneg hpos]; omega
          · rw [abs_of_neg hneg]; omega
        exact_mod_cast hltz
      have hnorm_i : |(γ - (n : ℝ) • α) i + (m i : ℝ)| ≤ f m := by
        simpa [f, Real.norm_eq_abs] using norm_le_pi_norm (γ - (n : ℝ) • α + fun j ↦ (m j : ℝ)) i
      have hγ_i : |(γ - (n : ℝ) • α) i| ≤ ‖γ - (n : ℝ) • α‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (γ - (n : ℝ) • α) i
      have hsub := abs_sub_abs_le_abs_add (m i : ℝ) ((γ - (n : ℝ) • α) i)
      rw [add_comm (m i : ℝ) ((γ - (n : ℝ) • α) i)] at hsub
      have hB_ceil : f m₀ + ‖γ - (n : ℝ) • α‖ < (B : ℝ) := by
        dsimp [B]; push_cast; linarith [Int.le_ceil (f m₀ + ‖γ - (n : ℝ) • α‖)]
      exact (hm_min m₀ hm₀_mem).trans (by linarith)
  simpa [primApproxDist_def, f, hleast.csInf_eq] using hleast

/-- When `1 ≤ d`, `primApproxDist α γ n` is attained at some primitive vector `m : Fin d → ℤ`. -/
theorem exists_mem_primApproxDist_eq {d : ℕ} (hd : 1 ≤ d) (α γ : Fin d → ℝ) (n : ℕ) :
    ∃ m : Fin d → ℤ,
      gcdVec n m = 1 ∧ primApproxDist α γ n = ‖γ - (n : ℝ) • α + fun i ↦ (m i : ℝ)‖ :=
  (isLeast_primApproxDist hd α γ n).1

/-- On `n ∈ primitiveSet α b`, `primApproxDist α (b + η) n ≤ ‖η - fractVec (n • α)‖`. -/
theorem primApproxDist_intCast_add_le_of_mem_primitiveSet {d : ℕ} {α : Fin d → ℝ}
    {b : Fin d → ℤ} {η : Fin d → ℝ} {n : ℕ} (hn : n ∈ primitiveSet α b) :
    primApproxDist α ((fun i ↦ (b i : ℝ)) + η) n ≤ ‖η - fractVec ((n : ℝ) • α)‖ := by
  let m : Fin d → ℤ := fun i ↦ ⌊(n : ℝ) * α i⌋ - b i
  have hm : gcdVec n m = 1 := (mem_primitiveSet_iff.mp hn).2
  have hid : (fun i ↦ (b i : ℝ)) + η - (n : ℝ) • α + (fun i ↦ (m i : ℝ)) =
      η - fractVec ((n : ℝ) • α) := by
    ext i
    simp only [m, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, fractVec_apply]
    rw [Int.fract]
    push_cast
    ring
  rw [← hid]
  exact primApproxDist_le_of_gcdVec α ((fun i ↦ (b i : ℝ)) + η) hm

end PrimitiveAndApproxDist

/-! ### Shrinking targets and the Euler-product constant -/

section TargetsAndDelta

/-- The critical shrinking-target radius `τ * N ^ (-1 / d)`. -/
def targetRadius (d : ℕ) (τ : ℝ) (N : ℕ) : ℝ :=
  τ * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))

/-- Unfolding lemma for `targetRadius`. -/
lemma targetRadius_def (d : ℕ) (τ : ℝ) (N : ℕ) :
    targetRadius d τ N = τ * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) :=
  rfl

/-- `targetRadius d τ N` is nonnegative whenever `0 ≤ τ`. -/
lemma targetRadius_nonneg {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (N : ℕ) : 0 ≤ targetRadius d τ N :=
  mul_nonneg hτ (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-- `targetRadius d τ N` is positive whenever `0 < τ` and `1 ≤ N`. -/
lemma targetRadius_pos {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) :
    0 < targetRadius d τ N :=
  mul_pos hτ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)

/-- Scaling identity `N * (targetRadius d τ N) ^ d = τ ^ d` for `1 ≤ d` and `1 ≤ N`. -/
lemma natCast_mul_targetRadius_pow {d : ℕ} (hd : 1 ≤ d) (τ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * (targetRadius d τ N) ^ d = τ ^ d := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [targetRadius_def, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) d,
    ← Real.rpow_mul hNpos.le]
  have hexp : (-(1 : ℝ) / (d : ℝ)) * (d : ℝ) = -1 := by field_simp [hdne]
  rw [hexp, Real.rpow_neg_one]
  field_simp [hNpos.ne']

/-- The truncated axis-parallel open box `[0, 1)^d ∩ ∏ i, (x_i - r, x_i + r)` around `x`. -/
def targetBox {d : ℕ} (r : ℝ) (x : Fin d → ℝ) : Set (Fin d → ℝ) :=
  unitCube d ∩ Set.univ.pi fun i ↦ Set.Ioo (x i - r) (x i + r)

/-- Unfolding lemma for `targetBox`. -/
lemma targetBox_def {d : ℕ} (r : ℝ) (x : Fin d → ℝ) :
    targetBox r x = unitCube d ∩ Set.univ.pi fun i ↦ Set.Ioo (x i - r) (x i + r) :=
  rfl

/-- Coordinatewise membership characterization for `targetBox`. -/
@[simp, grind =]
lemma mem_targetBox_iff {d : ℕ} {r : ℝ} {x y : Fin d → ℝ} :
    y ∈ targetBox r x ↔
      (∀ i : Fin d, 0 ≤ y i ∧ y i < 1) ∧ ∀ i : Fin d, x i - r < y i ∧ y i < x i + r := by
  simp [targetBox_def]

/-- Membership characterization for `targetBox` in terms of `unitCube d`. -/
lemma mem_targetBox_iff_unitCube {d : ℕ} {r : ℝ} {x y : Fin d → ℝ} :
    y ∈ targetBox r x ↔ y ∈ unitCube d ∧ ∀ i : Fin d, x i - r < y i ∧ y i < x i + r := by
  simp [targetBox_def]

/-- Metric-distance characterization for `targetBox` when `0 < r`. -/
lemma mem_targetBox_iff_dist {d : ℕ} {r : ℝ} (hr : 0 < r) {x y : Fin d → ℝ} :
    y ∈ targetBox r x ↔ y ∈ unitCube d ∧ dist y x < r := by
  rw [mem_targetBox_iff_unitCube, dist_pi_lt_iff hr]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Every `targetBox r x` is Borel measurable. -/
theorem measurableSet_targetBox {d : ℕ} (r : ℝ) (x : Fin d → ℝ) :
    MeasurableSet (targetBox r x) :=
  (measurableSet_unitCube d).inter (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)

/-- The frontier of `targetBox r x` has Lebesgue measure zero. -/
theorem volume_frontier_targetBox {d : ℕ} (r : ℝ) (x : Fin d → ℝ) :
    volume (frontier (targetBox r x)) = 0 :=
  PaperLib.MeasureTheory.volume_frontier_inter_eq_zero (volume_frontier_unitCube d)
    ((convex_pi fun _ _ ↦ convex_Ioo _ _).addHaar_frontier volume)

/-- `targetBox r x` is a subset of `unitCube d`. -/
lemma targetBox_subset_unitCube {d : ℕ} (r : ℝ) (x : Fin d → ℝ) :
    targetBox r x ⊆ unitCube d :=
  Set.inter_subset_left

/-- When `0 < r`, `targetBox r x` is contained in the open `L∞`-ball `Metric.ball x r`. -/
lemma targetBox_subset_ball {d : ℕ} {r : ℝ} (hr : 0 < r) (x : Fin d → ℝ) :
    targetBox r x ⊆ Metric.ball x r := fun _ hy ↦
  Metric.mem_ball.mpr ((mem_targetBox_iff_dist hr).mp hy).2

/-- When `0 ≤ r`, `targetBox r x` is contained in `Metric.closedBall x r`. -/
lemma targetBox_subset_closedBall {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : Fin d → ℝ) :
    targetBox r x ⊆ Metric.closedBall x r := by
  intro y hy
  rw [Metric.mem_closedBall, dist_pi_le_iff hr]
  intro i
  obtain ⟨h1, h2⟩ := ((mem_targetBox_iff.mp hy).2) i
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- `targetBox r x` is monotone in the radius `r`. -/
lemma targetBox_mono {d : ℕ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (x : Fin d → ℝ) :
    targetBox r₁ x ⊆ targetBox r₂ x := by
  intro y hy
  rw [mem_targetBox_iff] at hy ⊢
  exact ⟨hy.1, fun i ↦ ⟨by linarith [(hy.2 i).1], by linarith [(hy.2 i).2]⟩⟩

private lemma volume_real_pi_Ioo {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : Fin d → ℝ) :
    volume.real (Set.univ.pi fun i ↦ Set.Ioo (x i - r) (x i + r)) = (2 * r) ^ d := by
  rw [Measure.real, volume_pi_pi]
  simp only [Real.volume_Ioo]
  have hdiff : ∀ i : Fin d, x i + r - (x i - r) = 2 * r := fun i ↦ by ring
  simp_rw [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * r), ENNReal.toReal_ofReal (by positivity)]

/-- For `0 ≤ r`, the real Lebesgue volume of `targetBox r x` is at most `(2 * r) ^ d`. -/
theorem volume_real_targetBox_le {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : Fin d → ℝ) :
    volume.real (targetBox r x) ≤ (2 * r) ^ d := by
  have hfin : volume (Set.univ.pi fun i : Fin d ↦ Set.Ioo (x i - r) (x i + r)) ≠ ⊤ := by
    rw [volume_pi_pi]
    simp only [Real.volume_Ioo]
    exact ENNReal.prod_ne_top (fun _ _ ↦ ENNReal.ofReal_ne_top)
  calc
    volume.real (targetBox r x)
      ≤ volume.real (Set.univ.pi fun i ↦ Set.Ioo (x i - r) (x i + r)) :=
        measureReal_mono Set.inter_subset_right hfin
    _ = (2 * r) ^ d := volume_real_pi_Ioo hr x

/-- If `r ≤ x i ≤ 1 - r` for all `i`, then `targetBox r x = ∏ i, (x i - r, x i + r)`. -/
lemma targetBox_eq_pi_Ioo_of_interior {d : ℕ} {r : ℝ} {x : Fin d → ℝ}
    (hx : ∀ i : Fin d, r ≤ x i ∧ x i ≤ 1 - r) :
    targetBox r x = Set.univ.pi fun i ↦ Set.Ioo (x i - r) (x i + r) := by
  refine Set.inter_eq_right.mpr fun y hy i _ ↦ ?_
  obtain ⟨hy1, hy2⟩ := hy i (Set.mem_univ i)
  obtain ⟨hx1, hx2⟩ := hx i
  exact ⟨by linarith, by linarith⟩

/-- If `0 ≤ r` and `r ≤ x i ≤ 1 - r` for all `i`, then `targetBox r x` has volume `(2 * r) ^ d`.
-/
theorem volume_real_targetBox_eq_of_interior {d : ℕ} {r : ℝ} (hr : 0 ≤ r) {x : Fin d → ℝ}
    (hx : ∀ i : Fin d, r ≤ x i ∧ x i ≤ 1 - r) :
    volume.real (targetBox r x) = (2 * r) ^ d := by
  rw [targetBox_eq_pi_Ioo_of_interior hx, volume_real_pi_Ioo hr x]

/-- The finite shrinking-target union `E_j^b` of boxes `targetBox r {nα}` over primitive indices
`1 ≤ n ≤ N` in `primitiveSet α b`. -/
def shrinkingTarget {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (N : ℕ) (r : ℝ) :
    Set (Fin d → ℝ) :=
  ⋃ (n ∈ Finset.Icc 1 N) (_ : n ∈ primitiveSet α b), targetBox r (fractVec ((n : ℝ) • α))

/-- Unfolding lemma for `shrinkingTarget`. -/
lemma shrinkingTarget_def {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (N : ℕ) (r : ℝ) :
    shrinkingTarget α b N r =
      ⋃ (n ∈ Finset.Icc 1 N) (_ : n ∈ primitiveSet α b),
        targetBox r (fractVec ((n : ℝ) • α)) :=
  rfl

/-- Membership characterization for `shrinkingTarget`. -/
@[grind =]
lemma mem_shrinkingTarget_iff {d : ℕ} {α : Fin d → ℝ} {b : Fin d → ℤ} {N : ℕ} {r : ℝ}
    {y : Fin d → ℝ} :
    y ∈ shrinkingTarget α b N r ↔
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ n ∈ primitiveSet α b ∧
        y ∈ targetBox r (fractVec ((n : ℝ) • α)) := by
  simp only [shrinkingTarget_def, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
  exact ⟨fun ⟨n, ⟨h1, hN⟩, hP, hy⟩ ↦ ⟨n, h1, hN, hP, hy⟩,
    fun ⟨n, h1, hN, hP, hy⟩ ↦ ⟨n, ⟨h1, hN⟩, hP, hy⟩⟩

/-- Expression of `shrinkingTarget` as a `Finset.filter`-indexed union. -/
lemma shrinkingTarget_eq_biUnion_filter {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (N : ℕ)
    (r : ℝ) [DecidablePred fun n ↦ n ∈ primitiveSet α b] :
    shrinkingTarget α b N r =
      ⋃ n ∈ (Finset.Icc 1 N).filter fun n ↦ n ∈ primitiveSet α b,
        targetBox r (fractVec ((n : ℝ) • α)) := by
  ext y
  simp only [mem_shrinkingTarget_iff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_Icc,
    exists_prop]
  exact ⟨fun ⟨n, h1, hN, hP, hy⟩ ↦ ⟨n, ⟨⟨h1, hN⟩, hP⟩, hy⟩,
    fun ⟨n, ⟨⟨h1, hN⟩, hP⟩, hy⟩ ↦ ⟨n, h1, hN, hP, hy⟩⟩

/-- `shrinkingTarget α b N r` is contained in `unitCube d`. -/
lemma shrinkingTarget_subset_unitCube {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (N : ℕ) (r : ℝ) :
    shrinkingTarget α b N r ⊆ unitCube d := by
  intro y hy
  obtain ⟨_, _, _, _, hybox⟩ := mem_shrinkingTarget_iff.mp hy
  exact targetBox_subset_unitCube _ _ hybox

/-- `shrinkingTarget α b N r` is Borel measurable. -/
theorem measurableSet_shrinkingTarget {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (N : ℕ) (r : ℝ) :
    MeasurableSet (shrinkingTarget α b N r) := by
  classical
  rw [shrinkingTarget_eq_biUnion_filter]
  exact Finset.measurableSet_biUnion _ fun n _ ↦ measurableSet_targetBox r _

/-- `shrinkingTarget α b N r` is Jordan measurable. -/
theorem isJordanMeasurable_shrinkingTarget {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (N : ℕ)
    (r : ℝ) : IsJordanMeasurable (shrinkingTarget α b N r) := by
  classical
  rw [shrinkingTarget_eq_biUnion_filter]
  exact isJordanMeasurable_finset_biUnion _ fun n _ ↦
    ⟨targetBox_subset_unitCube r _, volume_frontier_targetBox r _⟩

/-- `shrinkingTarget` is monotone in the radius `r`. -/
lemma shrinkingTarget_mono_radius {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (N : ℕ)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    shrinkingTarget α b N r₁ ⊆ shrinkingTarget α b N r₂ := by
  intro y hy
  obtain ⟨n, hn1, hnN, hnP, hybox⟩ := mem_shrinkingTarget_iff.mp hy
  exact mem_shrinkingTarget_iff.mpr ⟨n, hn1, hnN, hnP, targetBox_mono hr _ hybox⟩

/-- The Euler-product density constant `δ_d = ∏_p (1 - p^{-(d+1)})`. -/
def deltaConst (d : ℕ) : ℝ :=
  ∏' p : Nat.Primes, (1 - (1 : ℝ) / (p : ℝ) ^ (d + 1))

/-- Unfolding lemma for `deltaConst`. -/
lemma deltaConst_def (d : ℕ) :
    deltaConst d = ∏' p : Nat.Primes, (1 - (1 : ℝ) / (p : ℝ) ^ (d + 1)) :=
  rfl

private lemma one_sub_prime_cpow_eq {d : ℕ} (p : Nat.Primes) :
    ((1 - (1 : ℝ) / (p : ℝ) ^ (d + 1) : ℝ) : ℂ) = 1 - (p : ℂ) ^ (-((d + 1 : ℕ) : ℂ)) := by
  rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_natCast, Complex.cpow_neg, Complex.cpow_natCast, one_div]

private lemma zeta_natCast_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    riemannZeta ((d + 1 : ℕ) : ℂ) ≠ 0 :=
  riemannZeta_ne_zero_of_one_lt_re
    (by simpa using (show (1 : ℝ) < (d : ℝ) + 1 by exact_mod_cast (by omega : 1 < d + 1)))

private lemma hasProd_complex_deltaConst {d : ℕ} (hd : 1 ≤ d) :
    HasProd (fun p : Nat.Primes ↦ ((1 - (1 : ℝ) / (p : ℝ) ^ (d + 1) : ℝ) : ℂ))
      (riemannZeta ((d + 1 : ℕ) : ℂ))⁻¹ := by
  have h1 : (1 : ℝ) < (((d + 1 : ℕ) : ℂ)).re := by
    simpa using (show (1 : ℝ) < (d : ℝ) + 1 by exact_mod_cast (by omega : 1 < d + 1))
  refine ((riemannZeta_eulerProduct_hasProd h1).inv₀ (zeta_natCast_ne_zero hd)).congr_fun fun p ↦ ?_
  rw [inv_inv, one_sub_prime_cpow_eq]

private lemma hasProd_re_deltaConst {d : ℕ} (hd : 1 ≤ d) :
    HasProd (fun p : Nat.Primes ↦ 1 - (1 : ℝ) / (p : ℝ) ^ (d + 1))
      ((riemannZeta ((d + 1 : ℕ) : ℂ))⁻¹).re := by
  refine (Complex.continuous_re.continuousAt.tendsto.comp
    (hasProd_complex_deltaConst hd)).congr fun s ↦ ?_
  dsimp only [Function.comp_def]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

/-- When `1 ≤ d`, the Euler product defining `deltaConst d` converges unconditionally (`HasProd`)
to `deltaConst d`. -/
theorem hasProd_deltaConst {d : ℕ} (hd : 1 ≤ d) :
    HasProd (fun p : Nat.Primes ↦ (1 - (1 : ℝ) / (p : ℝ) ^ (d + 1))) (deltaConst d) := by
  have hre := hasProd_re_deltaConst hd
  have ht : deltaConst d = ((riemannZeta ((d + 1 : ℕ) : ℂ))⁻¹).re := by
    rw [deltaConst_def, hre.tprod_eq]
  rwa [← ht] at hre

/-- When `1 ≤ d`, the product defining `deltaConst d` is `Multipliable`. -/
theorem multipliable_deltaConst {d : ℕ} (hd : 1 ≤ d) :
    Multipliable (fun p : Nat.Primes ↦ (1 - (1 : ℝ) / (p : ℝ) ^ (d + 1))) :=
  (hasProd_deltaConst hd).multipliable

/-- In `ℂ`, `deltaConst d` equals `(riemannZeta (d + 1))⁻¹` when `1 ≤ d`. -/
theorem ofReal_deltaConst_eq_inv_riemannZeta {d : ℕ} (hd : 1 ≤ d) :
    (deltaConst d : ℂ) = (riemannZeta ((d + 1 : ℕ) : ℂ))⁻¹ := by
  have him : ((riemannZeta ((d + 1 : ℕ) : ℂ))⁻¹).im = 0 := by
    have hlim : Filter.Tendsto (fun _ : Finset Nat.Primes ↦ (0 : ℝ))
        (SummationFilter.unconditional Nat.Primes).filter
        (nhds ((riemannZeta ((d + 1 : ℕ) : ℂ))⁻¹).im) := by
      refine (Complex.continuous_im.continuousAt.tendsto.comp
        (hasProd_complex_deltaConst hd)).congr fun s ↦ ?_
      dsimp only [Function.comp_def]
      rw [← Complex.ofReal_prod, Complex.ofReal_im]
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  apply Complex.ext
  · rw [Complex.ofReal_re, deltaConst_def, (hasProd_re_deltaConst hd).tprod_eq]
  · rw [Complex.ofReal_im, him]

/-- When `1 ≤ d`, `0 < deltaConst d`. -/
theorem deltaConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < deltaConst d := by
  have hne : deltaConst d ≠ 0 := fun h0 ↦
    inv_ne_zero (zeta_natCast_ne_zero hd)
      (by simpa [h0] using (ofReal_deltaConst_eq_inv_riemannZeta hd).symm)
  have hnonneg : 0 ≤ deltaConst d := by
    refine ge_of_tendsto (hasProd_deltaConst hd) (Filter.Eventually.of_forall fun s ↦ ?_)
    refine Finset.prod_nonneg fun p _ ↦ ?_
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.one_le
    exact sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ hp1) (by positivity))
  exact lt_of_le_of_ne hnonneg hne.symm

/-- When `1 ≤ d`, `deltaConst d < 1`. -/
theorem deltaConst_lt_one {d : ℕ} (hd : 1 ≤ d) : deltaConst d < 1 := by
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hfactor : ∀ p : Nat.Primes, 0 ≤ 1 - (1 : ℝ) / (p : ℝ) ^ (d + 1) ∧
      1 - (1 : ℝ) / (p : ℝ) ^ (d + 1) ≤ 1 := fun p ↦ by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.one_le
    exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ hp1) (by positivity)),
      sub_le_self 1 (by positivity)⟩
  have hle : deltaConst d ≤ 1 - (1 : ℝ) / (2 : ℝ) ^ (d + 1) := by
    refine le_of_tendsto (hasProd_deltaConst hd) ?_
    simp only [SummationFilter.unconditional_filter, Filter.eventually_atTop]
    refine ⟨{p₂}, fun s hs ↦ ?_⟩
    rw [← Finset.mul_prod_erase s _ (hs (Finset.mem_singleton_self p₂))]
    have hprod_le : ∏ p ∈ s.erase p₂, (1 - (1 : ℝ) / (p : ℝ) ^ (d + 1)) ≤ 1 :=
      Finset.prod_le_one₀ (fun p _ ↦ (hfactor p).1) fun p _ ↦ (hfactor p).2
    simpa [p₂] using mul_le_of_le_one_right (hfactor p₂).1 hprod_le
  linarith [show (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (d + 1) by positivity]

/-- Convergence of the finite Euler partial products over `Nat.primesBelow R` to `deltaConst d`
as `R → ∞` (for `1 ≤ d`). -/
theorem tendsto_prod_primesBelow_deltaConst {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto
      (fun R : ℕ ↦ ∏ p ∈ Nat.primesBelow R, (1 - (1 : ℝ) / (p : ℝ) ^ (d + 1)))
      Filter.atTop (nhds (deltaConst d)) := by
  have h1 : (1 : ℝ) < (((d + 1 : ℕ) : ℂ)).re := by
    simpa using (show (1 : ℝ) < (d : ℝ) + 1 by exact_mod_cast (by omega : 1 < d + 1))
  have hre := Complex.continuous_re.continuousAt.tendsto.comp
    ((riemannZeta_eulerProduct h1).inv₀ (zeta_natCast_ne_zero hd))
  rw [← ofReal_deltaConst_eq_inv_riemannZeta hd, Complex.ofReal_re] at hre
  refine hre.congr fun R ↦ ?_
  dsimp only [Function.comp_def]
  rw [← Finset.prod_inv_distrib]
  have hprod_eq :
      (∏ p ∈ Nat.primesBelow R, ((1 - (p : ℂ) ^ (-((d + 1 : ℕ) : ℂ)))⁻¹)⁻¹) =
        ((∏ p ∈ Nat.primesBelow R, (1 - (1 : ℝ) / (p : ℝ) ^ (d + 1)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [inv_inv, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_pow, Complex.ofReal_natCast, Complex.cpow_neg, Complex.cpow_natCast, one_div]
  rw [hprod_eq, Complex.ofReal_re]

/-- Convergence of the finite Euler partial products over primes `p ≤ R` (`p ∈ (R + 1).primesBelow`)
to `deltaConst d` as `R → ∞` (for `1 ≤ d`). -/
theorem tendsto_prod_primes_le_deltaConst {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto
      (fun R : ℕ ↦ ∏ p ∈ Nat.primesBelow (R + 1), (1 - (1 : ℝ) / (p : ℝ) ^ (d + 1)))
      Filter.atTop (nhds (deltaConst d)) :=
  (tendsto_prod_primesBelow_deltaConst hd).comp (Filter.tendsto_add_atTop_nat 1)

end TargetsAndDelta

end Papers.arxiv_2606_04371
