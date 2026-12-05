module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Harks, "Last-Iterate Convergence of
   Frank--Wolfe for Nonlinear Variational Inequalities on Polytopes", arXiv:2610.17127,
   https://arxiv.org/abs/2610.17127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2610_17127.MainRates
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Matching Schedule Lower Bounds, Tight Gap Exponents, and Oracle Tail Counts

This module formalizes the matching lower bounds for general admissible step-size schedules,
tightness of the primal and dual VI gap exponents for open-loop reciprocal schedules, and the
sustained gap-accuracy oracle tail count upper bounds, matching lower bounds, and optimality
obstructions (`arXiv:2610.17127`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_17127.unitSquarePolytope`, `Papers.arxiv_2610_17127.squareSol`,
  `Papers.arxiv_2610_17127.squareLowerBoundOp`, `Papers.arxiv_2610_17127.skewSquareOp`:
  unit square $[0, 1]^2$, shared VI solution $x^* = (1/2, 0)$, separable quadratic operator, and
  skew-perturbed operator on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2610_17127.fwGap_squareLowerBoundOp`,
  `Papers.arxiv_2610_17127.dualGap_squareLowerBoundOp`: exact Frank--Wolfe and dual (Minty) VI
  gap formulas on `unitSquarePolytope`.
- `Papers.arxiv_2610_17127.schedule_lower_bound_square`,
  `Papers.arxiv_2610_17127.not_uniform_littleO_inv_of_isAdmissibleSchedule`,
  `Papers.arxiv_2610_17127.reciprocal_two_step_lower_bound`: matching lower bounds for general
  admissible schedules and reciprocal schedules.
- `Papers.arxiv_2610_17127.reciprocal_gap_exponents_tight`,
  `Papers.arxiv_2610_17127.general_schedule_gaps_not_littleO`: tight gap exponents for
  reciprocal steps and non-$o(k^{-1})$ / non-$o(k^{-2})$ obstructions for general schedules.
- `Papers.arxiv_2610_17127.oracle_tail_upper_bounds`,
  `Papers.arxiv_2610_17127.oracle_tail_matching_lower_bounds`,
  `Papers.arxiv_2610_17127.oracle_tail_general_schedule_not_littleO`: sustained accuracy oracle
  tail counts for Frank--Wolfe and dual VI gaps.

## Source correspondence

- `fw_nonlinear_polytopes.tex`, `thm:schedule-characterization` (L192–212, L1168–1204),
  L1237–1243, `prop:gap-sharpness` (L1279–1330), `\eqref{eq:square-gaps}` (L1290–1293), and
  `cor:oracle-tail` (L1352–1390).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_17127

open Filter Function Metric Set Topology
open scoped InnerProductSpace NNReal Pointwise

/-! ### Fixed Planar Square and Skew-Perturbed Square Instances -/

section SquareInstances

/-- The unit square polytope $K = [0, 1]^2 \subset \mathbb{R}^2$. -/
def unitSquarePolytope : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitSquarePolytope`. -/
theorem unitSquarePolytope_def : unitSquarePolytope =
    {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1} := by rfl

/-- Coordinate characterization of membership in `unitSquarePolytope`. -/
@[simp, grind =]
theorem mem_unitSquarePolytope_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ unitSquarePolytope ↔ p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Shared boundary solution $x^* = (1/2, 0)$ on `unitSquarePolytope`. -/
noncomputable def squareSol : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 0]

/-- Definitional unfolding of `squareSol`. -/
theorem squareSol_def : squareSol = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 0] := by rfl

/-- First coordinate of `squareSol`. -/
@[simp] theorem squareSol_apply_zero : squareSol 0 = 1 / 2 := by simp [squareSol]

/-- Second coordinate of `squareSol`. -/
@[simp] theorem squareSol_apply_one : squareSol 1 = 0 := by simp [squareSol]

/-- `squareSol` belongs to `unitSquarePolytope`. -/
theorem squareSol_mem_unitSquarePolytope : squareSol ∈ unitSquarePolytope := by simp; norm_num

/-- Separable strongly monotone operator $\Phi(\xi, \eta) = (\xi - 1/2, \eta)$ on $[0, 1]^2$. -/
noncomputable def squareLowerBoundOp (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p 0 - 1 / 2, p 1]

/-- Definitional unfolding of `squareLowerBoundOp`. -/
theorem squareLowerBoundOp_def (p : EuclideanSpace ℝ (Fin 2)) :
    squareLowerBoundOp p = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p 0 - 1 / 2, p 1] := by rfl

/-- First coordinate of `squareLowerBoundOp`. -/
@[simp] theorem squareLowerBoundOp_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    squareLowerBoundOp p 0 = p 0 - 1 / 2 := by simp [squareLowerBoundOp]

/-- Second coordinate of `squareLowerBoundOp`. -/
@[simp] theorem squareLowerBoundOp_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    squareLowerBoundOp p 1 = p 1 := by simp [squareLowerBoundOp]

private lemma unitSquarePolytope_eq_convexHull :
    let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let S : Finset (EuclideanSpace ℝ (Fin 2)) := {e ![0, 0], e ![1, 0], e ![0, 1], e ![1, 1]}
    unitSquarePolytope = convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by classical
  let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {e ![0, 0], e ![1, 0], e ![0, 1], e ![1, 1]}
  refine Subset.antisymm (fun p ⟨⟨hp0l, hp0h⟩, ⟨hp1l, hp1h⟩⟩ ↦ ?_) (convexHull_min (fun p hp ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp)
    fun x ⟨⟨_, _⟩, ⟨_, _⟩⟩ y ⟨⟨_, _⟩, ⟨_, _⟩⟩ a b _ _ _ ↦ ⟨⟨by simp; nlinarith, by simp; nlinarith⟩,
      ⟨by simp; nlinarith, by simp; nlinarith⟩⟩)
  have hseg {a b} (t : ℝ) (ha : a ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
      (hb : b ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) (h0 : 0 ≤ t) (h1 : t ≤ 1) :=
    convex_convexHull ℝ _ ha hb (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 t)
  have hc {v} (hv : v ∈ (S : Set (EuclideanSpace ℝ (Fin 2)))) := subset_convexHull ℝ _ hv
  exact (by ext i; fin_cases i <;> simp [e] <;> ring : (1 - p 1) • ((1 - p 0) • e ![0, 0] +
    p 0 • e ![1, 0]) + p 1 • ((1 - p 0) • e ![0, 1] + p 0 • e ![1, 1]) = p) ▸
    hseg (p 1) (hseg (p 0) (hc (by simp [S])) (hc (by simp [S])) hp0l hp0h)
      (hseg (p 0) (hc (by simp [S])) (hc (by simp [S])) hp0l hp0h) hp1l hp1h

/-- `unitSquarePolytope` is the convex hull of its four corners, hence a convex polytope. -/
theorem isPolytope_unitSquarePolytope : Convex.IsPolytope unitSquarePolytope := by
  classical exact Convex.isPolytope_iff.mpr ⟨_, unitSquarePolytope_eq_convexHull.symm⟩

/-- Convexity of `unitSquarePolytope`. -/
theorem convex_unitSquarePolytope : Convex ℝ unitSquarePolytope :=
  isPolytope_unitSquarePolytope.convex

/-- Compactness of `unitSquarePolytope`. -/
theorem isCompact_unitSquarePolytope : IsCompact unitSquarePolytope :=
  isCompact_of_isPolytope isPolytope_unitSquarePolytope

/-- Nonemptiness of `unitSquarePolytope`. -/
theorem unitSquarePolytope_nonempty : unitSquarePolytope.Nonempty :=
  ⟨squareSol, squareSol_mem_unitSquarePolytope⟩

/-- Coordinate characterization of the extreme points (vertices) of `unitSquarePolytope`. -/
theorem mem_extremePoints_unitSquarePolytope_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ unitSquarePolytope.extremePoints ℝ ↔ (p 0 = 0 ∨ p 0 = 1) ∧ (p 1 = 0 ∨ p 1 = 1) := by
  refine ⟨fun hp ↦ ?_, fun ⟨hp0, hp1⟩ ↦ mem_extremePoints_iff_left.mpr
      ⟨⟨by rcases hp0 with h | h <;> simp [h], by rcases hp1 with h | h <;> simp [h]⟩,
        fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hc⟩ ↦ ?_⟩⟩
  · have hpS := extremePoints_convexHull_subset (unitSquarePolytope_eq_convexHull ▸ hp)
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl <;> simp
  · have hcoord (i : Fin 2) (hpi : p i = 0 ∨ p i = 1) : x₁ i = p i := by
      have hi : a * x₁ i + b * x₂ i = p i := congr_arg (fun v ↦ v i) hc
      have hx₁_i : x₁ i ∈ Set.Icc (0 : ℝ) 1 := by fin_cases i <;> [exact hx₁.1; exact hx₁.2]
      have hx₂_i : x₂ i ∈ Set.Icc (0 : ℝ) 1 := by fin_cases i <;> [exact hx₂.1; exact hx₂.2]
      rcases hpi with h | h <;> rw [h] at hi ⊢ <;> [nlinarith [mul_nonneg ha.le hx₁_i.1,
        mul_nonneg hb.le hx₂_i.1]; nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx₁_i.2),
        mul_nonneg hb.le (sub_nonneg.mpr hx₂_i.2)]]
    ext i; fin_cases i <;> [exact hcoord 0 hp0; exact hcoord 1 hp1]

/-- The extreme points of `unitSquarePolytope` are precisely its four corners. -/
theorem extremePoints_unitSquarePolytope :
    let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    unitSquarePolytope.extremePoints ℝ = {e ![0, 0], e ![1, 0], e ![0, 1], e ![1, 1]} := by
  intro e; ext p; rw [mem_extremePoints_unitSquarePolytope_iff]
  simp only [mem_insert_iff, mem_singleton_iff]; constructor
  · rintro ⟨h0 | h0, h1 | h1⟩ <;> [left; (right; right; left); (right; left);
      (right; right; right)] <;> ext i <;> fin_cases i <;> simp [e, h0, h1]
  · rintro (rfl | rfl | rfl | rfl) <;> simp [e]

private lemma squareLowerBoundOp_eq_sub_sol (p : EuclideanSpace ℝ (Fin 2)) :
    squareLowerBoundOp p = p - squareSol := by ext i; fin_cases i <;> simp

/-- `squareLowerBoundOp` is $C^1$ near `unitSquarePolytope`. -/
theorem isContDiffNear_squareLowerBoundOp : IsContDiffNear unitSquarePolytope squareLowerBoundOp :=
  isContDiffNear_iff.mpr ⟨Set.univ, isOpen_univ, subset_univ _,
    (funext squareLowerBoundOp_eq_sub_sol : squareLowerBoundOp = fun p ↦ p - squareSol) ▸
      (contDiff_id.sub contDiff_const).contDiffOn⟩

/-- `squareLowerBoundOp` is $1$-strongly monotone on `unitSquarePolytope`. -/
theorem isStronglyMonotoneOperatorOn_squareLowerBoundOp :
    GameTheory.IsStronglyMonotoneOperatorOn unitSquarePolytope 1 squareLowerBoundOp := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]; intro x _ y _
  rw [squareLowerBoundOp_eq_sub_sol, squareLowerBoundOp_eq_sub_sol, sub_sub_sub_cancel_right,
    real_inner_self_eq_norm_sq, one_mul]

/-- `squareLowerBoundOp` is monotone on `unitSquarePolytope`. -/
theorem isMonotoneOperatorOn_squareLowerBoundOp :
    GameTheory.IsMonotoneOperatorOn unitSquarePolytope squareLowerBoundOp :=
  isStronglyMonotoneOperatorOn_squareLowerBoundOp.isMonotoneOperatorOn zero_le_one

/-- `squareSol` solves $\mathrm{VI}([0, 1]^2, \Phi)$ for `squareLowerBoundOp`. -/
theorem isVariationalInequalitySol_squareLowerBoundOp :
    GameTheory.IsVariationalInequalitySol unitSquarePolytope squareLowerBoundOp squareSol :=
  ⟨squareSol_mem_unitSquarePolytope, fun _ _ ↦ by rw [squareLowerBoundOp_eq_sub_sol]; simp⟩

/-- `squareLowerBoundOp` satisfies exposed-face coercivity with modulus $1$ at `squareSol`. -/
theorem isFaceCoerciveAt_squareLowerBoundOp :
    IsFaceCoerciveAt unitSquarePolytope squareLowerBoundOp squareSol 1 :=
  isFaceCoerciveAt_of_isStronglyMonotoneOperatorOn convex_unitSquarePolytope
    isContDiffNear_squareLowerBoundOp isStronglyMonotoneOperatorOn_squareLowerBoundOp
    zero_lt_one isVariationalInequalitySol_squareLowerBoundOp

/-- `squareLowerBoundOp` has exposed-face coercivity at `squareSol`. -/
theorem hasFaceCoercivityAt_squareLowerBoundOp :
    HasFaceCoercivityAt unitSquarePolytope squareLowerBoundOp squareSol :=
  hasFaceCoercivityAt_iff.mpr ⟨1, isFaceCoerciveAt_squareLowerBoundOp⟩

/-- `squareSol` is the unique VI solution of `squareLowerBoundOp` on `unitSquarePolytope`. -/
theorem viSolutionSet_squareLowerBoundOp :
    viSolutionSet unitSquarePolytope squareLowerBoundOp = {squareSol} :=
  viSolutionSet_eq_singleton_of_hasFaceCoercivityAt convex_unitSquarePolytope
    isMonotoneOperatorOn_squareLowerBoundOp
    (isContDiffNear_squareLowerBoundOp.differentiableAt squareSol_mem_unitSquarePolytope)
    isVariationalInequalitySol_squareLowerBoundOp hasFaceCoercivityAt_squareLowerBoundOp

/-- Exact Frank--Wolfe gap formula on `[0, 1]^2` for `squareLowerBoundOp`. -/
theorem fwGap_squareLowerBoundOp {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitSquarePolytope) :
    fwGap unitSquarePolytope squareLowerBoundOp p =
      (p 0 - 1 / 2) ^ 2 + (1 / 2 : ℝ) * |p 0 - 1 / 2| + p 1 ^ 2 := by
  let sStar : EuclideanSpace ℝ (Fin 2) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![if p 0 ≤ 1 / 2 then 1 else 0, 0]
  have hinner (s : EuclideanSpace ℝ (Fin 2)) : ⟪squareLowerBoundOp p, p - s⟫_ℝ =
      (p 0 - 1 / 2) ^ 2 + (1 / 2 - s 0) * (p 0 - 1 / 2) + p 1 ^ 2 - p 1 * s 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring
  refine le_antisymm ((fwGap_le_iff isCompact_unitSquarePolytope unitSquarePolytope_nonempty _).mpr
      fun s hs ↦ ?_) ((le_of_eq ?_).trans (le_fwGap isCompact_unitSquarePolytope _ p
      (s := sStar) (by rw [mem_unitSquarePolytope_iff]; dsimp [sStar]; split_ifs <;> simp)))
  · rw [hinner s]
    rcases abs_cases (p 0 - 1 / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      nlinarith [hs.1.1, hs.1.2, mul_nonneg hp.2.1 hs.2.1]
  · rw [hinner sStar, show sStar 0 = if p 0 ≤ 1 / 2 then 1 else 0 by simp [sStar],
      show sStar 1 = 0 by simp [sStar], mul_zero, sub_zero]
    split_ifs with h <;> [rw [abs_of_nonpos (sub_nonpos.mpr h)];
      rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge h))]] <;> ring

/-- Exact dual (Minty) gap formula on `[0, 1]^2` for `squareLowerBoundOp` in norm-squared form. -/
theorem dualGap_squareLowerBoundOp_eq_norm_sq {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ unitSquarePolytope) :
    dualGap unitSquarePolytope squareLowerBoundOp p = (1 / 4 : ℝ) * ‖p - squareSol‖ ^ 2 := by
  have hcont := isContDiffNear_squareLowerBoundOp.continuousOn
  let m : EuclideanSpace ℝ (Fin 2) := (2 : ℝ)⁻¹ • p + (2 : ℝ)⁻¹ • squareSol
  have hm_mem : m ∈ unitSquarePolytope := convex_unitSquarePolytope hp
    squareSol_mem_unitSquarePolytope (by norm_num) (by norm_num) (by norm_num)
  have hident (z : EuclideanSpace ℝ (Fin 2)) :
      ⟪squareLowerBoundOp z, p - z⟫_ℝ = (1 / 4 : ℝ) * ‖p - squareSol‖ ^ 2 - ‖z - m‖ ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [m, Real.norm_eq_abs, sq_abs]; ring
  exact le_antisymm ((dualGap_le_iff isCompact_unitSquarePolytope ⟨p, hp⟩ hcont).mpr fun z _ ↦ by
      rw [hident z]; linarith [sq_nonneg ‖z - m‖])
    ((le_dualGap isCompact_unitSquarePolytope hcont p hm_mem).trans_eq'
      (by rw [hident m, sub_self, norm_zero]; ring))

/-- Exact coordinate formula for the dual (Minty) gap on `[0, 1]^2` for `squareLowerBoundOp`. -/
theorem dualGap_squareLowerBoundOp {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitSquarePolytope) :
    dualGap unitSquarePolytope squareLowerBoundOp p =
      (1 / 4 : ℝ) * ((p 0 - 1 / 2) ^ 2 + p 1 ^ 2) := by
  rw [dualGap_squareLowerBoundOp_eq_norm_sq hp, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [sq]

/-- Skew-perturbed planar operator
$\widehat\Phi(\xi, \eta) = (\xi - 1/2 - \eta, \xi - 1/2 + \eta + 1/4)$ on $[0, 1]^2$. -/
noncomputable def skewSquareOp (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p 0 - 1 / 2 - p 1, p 0 - 1 / 2 + p 1 + 1 / 4]

/-- Definitional unfolding of `skewSquareOp`. -/
theorem skewSquareOp_def (p : EuclideanSpace ℝ (Fin 2)) : skewSquareOp p =
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p 0 - 1 / 2 - p 1, p 0 - 1 / 2 + p 1 + 1 / 4] := by rfl

/-- First coordinate of `skewSquareOp`. -/
@[simp] theorem skewSquareOp_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    skewSquareOp p 0 = p 0 - 1 / 2 - p 1 := by simp [skewSquareOp]

/-- Second coordinate of `skewSquareOp`. -/
@[simp] theorem skewSquareOp_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    skewSquareOp p 1 = p 0 - 1 / 2 + p 1 + 1 / 4 := by simp [skewSquareOp]

private noncomputable def skewLin : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p 0 - p 1, p 0 + p 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- `skewSquareOp` is $C^1$ near `unitSquarePolytope`. -/
theorem isContDiffNear_skewSquareOp : IsContDiffNear unitSquarePolytope skewSquareOp :=
  isContDiffNear_iff.mpr ⟨Set.univ, isOpen_univ, subset_univ _,
    (by ext p i; fin_cases i <;> simp [skewLin] <;> ring : skewSquareOp =
      fun p ↦ skewLin p + (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(1 / 2), -(1 / 4)]) ▸
      (skewLin.contDiff.add contDiff_const).contDiffOn⟩

/-- `skewSquareOp` is $1$-strongly monotone on `unitSquarePolytope`. -/
theorem isStronglyMonotoneOperatorOn_skewSquareOp :
    GameTheory.IsStronglyMonotoneOperatorOn unitSquarePolytope 1 skewSquareOp := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]; intro x _ y _
  rw [PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]; ring_nf; exact le_rfl

/-- `skewSquareOp` is monotone on `unitSquarePolytope`. -/
theorem isMonotoneOperatorOn_skewSquareOp :
    GameTheory.IsMonotoneOperatorOn unitSquarePolytope skewSquareOp :=
  isStronglyMonotoneOperatorOn_skewSquareOp.isMonotoneOperatorOn zero_le_one

/-- `squareSol` solves $\mathrm{VI}([0, 1]^2, \widehat\Phi)$ for `skewSquareOp`. -/
theorem isVariationalInequalitySol_skewSquareOp :
    GameTheory.IsVariationalInequalitySol unitSquarePolytope skewSquareOp squareSol :=
  ⟨squareSol_mem_unitSquarePolytope, fun y hy ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; linarith [hy.2.1]⟩

/-- `skewSquareOp` satisfies exposed-face coercivity with modulus $1$ at `squareSol`. -/
theorem isFaceCoerciveAt_skewSquareOp :
    IsFaceCoerciveAt unitSquarePolytope skewSquareOp squareSol 1 :=
  isFaceCoerciveAt_of_isStronglyMonotoneOperatorOn convex_unitSquarePolytope
    isContDiffNear_skewSquareOp isStronglyMonotoneOperatorOn_skewSquareOp
    zero_lt_one isVariationalInequalitySol_skewSquareOp

/-- `skewSquareOp` has exposed-face coercivity at `squareSol`. -/
theorem hasFaceCoercivityAt_skewSquareOp :
    HasFaceCoercivityAt unitSquarePolytope skewSquareOp squareSol :=
  hasFaceCoercivityAt_iff.mpr ⟨1, isFaceCoerciveAt_skewSquareOp⟩

/-- `squareSol` is the unique VI solution of `skewSquareOp` on `unitSquarePolytope`. -/
theorem viSolutionSet_skewSquareOp :
    viSolutionSet unitSquarePolytope skewSquareOp = {squareSol} :=
  viSolutionSet_eq_singleton_of_hasFaceCoercivityAt convex_unitSquarePolytope
    isMonotoneOperatorOn_skewSquareOp
    (isContDiffNear_skewSquareOp.differentiableAt squareSol_mem_unitSquarePolytope)
    isVariationalInequalitySol_skewSquareOp hasFaceCoercivityAt_skewSquareOp

/-- Dual gap vertical lower bound $G(p) \ge p_1 / 4$ on `[0, 1]^2` for `skewSquareOp`. -/
theorem div_four_le_dualGap_skewSquareOp (p : EuclideanSpace ℝ (Fin 2)) :
    p 1 / 4 ≤ dualGap unitSquarePolytope skewSquareOp p :=
  (le_dualGap isCompact_unitSquarePolytope isContDiffNear_skewSquareOp.continuousOn p
    squareSol_mem_unitSquarePolytope).trans_eq'
    (by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring)

/-- Comparison $G(p) \le V(p)$ on `[0, 1]^2` for `skewSquareOp`. -/
theorem dualGap_le_fwGap_skewSquareOp {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ unitSquarePolytope) :
    dualGap unitSquarePolytope skewSquareOp p ≤ fwGap unitSquarePolytope skewSquareOp p :=
  dualGap_le_fwGap isCompact_unitSquarePolytope unitSquarePolytope_nonempty
    isContDiffNear_skewSquareOp.continuousOn isMonotoneOperatorOn_skewSquareOp hp

end SquareInstances

/-! ### Matching Lower Bounds for Admissible Schedules -/

section ScheduleLowerBounds

private lemma neg_two_mul_le_log_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -2 * t ≤ Real.log (1 - t) := by
  have hpos : 0 < 1 - t := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos); rw [Real.log_inv] at h
  linarith [(inv_le_iff_one_le_mul₀ hpos).mpr (by nlinarith : 1 ≤ (2 * t + 1) * (1 - t))]

private lemma one_div_succ_le_log_succ_sub_log {j : ℕ} (hj : 1 ≤ j) :
    1 / ((j : ℝ) + 1) ≤ Real.log ((j : ℝ) + 1) - Real.log (j : ℝ) := by
  have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have h := Real.log_le_sub_one_of_pos (div_pos hj_pos (by positivity : 0 < (j : ℝ) + 1))
  rw [Real.log_div hj_pos.ne' (by positivity)] at h
  linarith [show (j : ℝ) / ((j : ℝ) + 1) - 1 = -(1 / ((j : ℝ) + 1)) by field_simp; ring]

private lemma inv_scheduleRho_ge_rpow_of_littleO {n : ℕ} (hn : 1 ≤ n) {γ : ℕ → ℝ}
    (hγ_pos : ∀ k, 0 < γ k) (hγ_lt : ∀ k ≥ n, γ k < 1) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (ho : Tendsto (fun k : ℕ ↦ (k : ℝ) * γ k) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c_ε > 0, ∃ M : ℕ, n ≤ M ∧ ∀ k ≥ M, c_ε * (k : ℝ) ^ (-ε) ≤ (scheduleRho n γ k)⁻¹ := by
  have ho1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * γ k) atTop (𝓝 0) := by
    simpa [add_mul] using ho.add hγ_zero
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp ho1).2 (ε / 2) (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.mp hγ_zero).2 (1 / 2) (by norm_num))
  let M : ℕ := max (max N₁ N₂) n
  have hnM : n ≤ M := le_max_right _ _; have hM1 : 1 ≤ M := hn.trans hnM
  refine ⟨∏ j ∈ Finset.Ico n M, (1 - γ j), Finset.prod_pos fun j hj ↦ sub_pos.mpr
    (hγ_lt j (Finset.mem_Ico.mp hj).1), M, hnM, fun k hk ↦ ?_⟩
  have htele : ∑ j ∈ Finset.Ico M k, (Real.log ((j : ℝ) + 1) - Real.log (j : ℝ)) =
      Real.log (k : ℝ) - Real.log (M : ℝ) := Nat.le_induction (by simp) (fun m hm ih ↦ by
    rw [Finset.sum_Ico_succ_top hm, ih, Nat.cast_add, Nat.cast_one]; ring) k hk
  have hsum_ge : -ε * Real.log (k : ℝ) ≤ ∑ j ∈ Finset.Ico M k, Real.log (1 - γ j) := by
    have hsum := Finset.sum_le_sum (s := Finset.Ico M k) fun j hj ↦
      show -ε * (Real.log ((j : ℝ) + 1) - Real.log (j : ℝ)) ≤ Real.log (1 - γ j) from by
        have hjM := (Finset.mem_Ico.mp hj).1
        have hlog1 := neg_two_mul_le_log_one_sub (hγ_pos j).le
          (hN₂ j (((le_max_right N₁ N₂).trans (le_max_left _ n)).trans hjM)).le
        have hγj : 2 * γ j ≤ ε * (1 / ((j : ℝ) + 1)) := by
          rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity : 0 < (j : ℝ) + 1)]
          linarith [hN₁ j (((le_max_left N₁ N₂).trans (le_max_left _ n)).trans hjM)]
        linarith [mul_le_mul_of_nonpos_left (one_div_succ_le_log_succ_sub_log (hM1.trans hjM))
          (neg_nonpos.mpr hε.le)]
    rw [← Finset.mul_sum, htele] at hsum; nlinarith [Real.log_nonneg (Nat.one_le_cast.mpr hM1)]
  rw [inv_scheduleRho, ← Finset.prod_Ico_consecutive _ hnM hk,
    show ∏ j ∈ Finset.Ico M k, (1 - γ j) = Real.exp (∑ j ∈ Finset.Ico M k, Real.log (1 - γ j))
      from Real.exp_sum _ _ ▸ Finset.prod_congr rfl fun j hj ↦
        (Real.exp_log (sub_pos.mpr (hγ_lt j (hnM.trans (Finset.mem_Ico.mp hj).1)))).symm,
    show (k : ℝ) ^ (-ε) = Real.exp (-ε * Real.log (k : ℝ)) by
      rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (hM1.trans hk)), mul_comm]]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_ge)
    (Finset.prod_pos fun j hj ↦ sub_pos.mpr (hγ_lt j (Finset.mem_Ico.mp hj).1)).le

private lemma exists_lt_one_ge_of_admissible {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ) :
    ∃ n ≥ 1, ∀ k ≥ n, γ k < 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hγ.tendsto_zero).2 1 zero_lt_one)
  exact ⟨max N 1, le_max_right _ _, fun k hk ↦ hN k ((le_max_left _ _).trans hk)⟩

private lemma exists_square_lower_traj {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    {n : ℕ} (hγ_lt : ∀ k ≥ n, γ k < 1) :
    ∃ x sv : ℕ → EuclideanSpace ℝ (Fin 2),
      IsVertexFWTrajectory unitSquarePolytope squareLowerBoundOp γ x sv ∧
      (∃ c_n > 0, ∀ k ≥ n, (x k) 1 = c_n * (scheduleRho n γ k)⁻¹) ∧
      ∀ᶠ k : ℕ in atTop, γ k / 8 ≤ max |(x k) 0 - 1 / 2| |(x (k + 1)) 0 - 1 / 2| := by classical
  let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
  let S_one : Finset ℕ := (Finset.range n).filter (fun j ↦ γ j = 1)
  let hIdx : ℕ := if hS : S_one.Nonempty then S_one.max' hS else 0
  let η₀ : ℝ := if S_one.Nonempty then 0 else 1
  let b : ℕ → ℝ := fun k ↦ if S_one.Nonempty ∧ k = hIdx then 1 else 0
  let stepPair (k : ℕ) (xk : EuclideanSpace ℝ (Fin 2)) := e ![if xk 0 ≤ 1 / 2 then 1 else 0, b k]
  let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (e ![1 / 2, η₀]) fun k xk ↦ xk + γ k • (stepPair k xk - xk)
  let sv : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ stepPair k (x k)
  have hx₀_mem : x 0 ∈ unitSquarePolytope := by dsimp [x, η₀]; split_ifs <;> simp [e] <;> norm_num
  have hsv_ext (k : ℕ) : sv k ∈ unitSquarePolytope.extremePoints ℝ :=
    mem_extremePoints_unitSquarePolytope_iff.mpr ⟨by dsimp [sv, stepPair]; split_ifs <;> simp [e],
      by dsimp [sv, stepPair, b]; split_ifs <;> simp [e]⟩
  have hx_mem : ∀ k, x k ∈ unitSquarePolytope := mem_of_convex_step convex_unitSquarePolytope
    (fun k ↦ ⟨(hγ.pos k).le, hγ.le_one k⟩) hx₀_mem (fun k ↦ extremePoints_subset (hsv_ext k))
    fun _ ↦ rfl
  have hη_step (k : ℕ) : (x (k + 1)) 1 = (1 - γ k) * (x k) 1 + γ k * b k := by
    change (x k + γ k • (sv k - x k)) 1 = _; simp [sv, stepPair, e]; ring
  obtain ⟨m, hmn, hm_lt, hxm_pos, hm_b, hb_mul⟩ : ∃ m ≤ n, (∀ j ≥ m, γ j < 1) ∧
      0 < (x m) 1 ∧ (∀ j ≥ m, b j = 0) ∧ ∀ k, b k * (x k) 1 = 0 := by
    by_cases hS : S_one.Nonempty
    · have hh := Finset.mem_filter.mp (by simp [hIdx, hS, Finset.max'_mem] : hIdx ∈ S_one)
      have hb_ne {j : ℕ} (hj : j ≠ hIdx) : b j = 0 := by simp [b, hj]
      have hbh : b hIdx = 1 := by simp [b, hS]
      have hlt0 : ∀ k ≤ hIdx, (x k) 1 = 0 := fun k hk ↦ Nat.rec (by simp [x, η₀, hS, e])
        (fun j ih hj ↦ by rw [hη_step j, ih (by omega), hb_ne (by omega)]; ring) k hk
      refine ⟨hIdx + 1, Finset.mem_range.mp hh.1, fun j hj ↦ (lt_or_ge j n).elim (fun hjn ↦
        (hγ.le_one j).lt_of_ne fun hjeq ↦ by
          have := (Finset.le_max' S_one j
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjn, hjeq⟩)).trans_eq
            (by simp [hIdx, hS] : S_one.max' hS = hIdx)
          omega) (hγ_lt j),
        by rw [hη_step hIdx, hlt0 hIdx le_rfl, hh.2, hbh]; norm_num,
        fun j hj ↦ hb_ne (by omega), fun k ↦ by by_cases hk : k = hIdx <;>
          [rw [hk, hlt0 hIdx le_rfl, mul_zero]; rw [hb_ne hk, zero_mul]]⟩
    · have hb0 (j : ℕ) : b j = 0 := by simp [b, hS]
      exact ⟨0, Nat.zero_le n, fun j _ ↦ (lt_or_ge j n).elim (fun hjn ↦ (hγ.le_one j).lt_of_ne
        fun hjeq ↦ hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjn, hjeq⟩⟩) (hγ_lt j),
        by simp [x, η₀, hS, e], fun j _ ↦ hb0 j, fun k ↦ by rw [hb0 k, zero_mul]⟩
  have htraj : IsVertexFWTrajectory unitSquarePolytope squareLowerBoundOp γ x sv := by
    refine isVertexFWTrajectory_iff.mpr ⟨hx₀_mem, fun k ↦ ⟨hsv_ext k,
      mem_lmoSet_iff.mpr ⟨extremePoints_subset (hsv_ext k), fun v hv ↦ ?_⟩⟩, fun _ ↦ rfl⟩
    have hv_mem := mem_unitSquarePolytope_iff.mp hv
    rw [PiLp.inner_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, squareLowerBoundOp_apply_zero,
      squareLowerBoundOp_apply_one]
    have h0_le : sv k 0 * (x k 0 - 1 / 2) ≤ v 0 * (x k 0 - 1 / 2) := by
      rw [show sv k 0 = if x k 0 ≤ 1 / 2 then 1 else 0 by simp [sv, stepPair, e]]
      split_ifs <;> nlinarith [hv_mem.1.1, hv_mem.1.2]
    have h1_le : sv k 1 * x k 1 ≤ v 1 * x k 1 :=
      (by simp [sv, stepPair, e, hb_mul k] : sv k 1 * x k 1 = 0).trans_le
        (mul_nonneg hv_mem.2.1 (hx_mem k).2.1)
    linarith
  have hη_pos_m : ∀ k ≥ m, 0 < (x k) 1 := fun k hk ↦ Nat.le_induction hxm_pos (fun j hj ih ↦ by
    rw [hη_step j, hm_b j hj, mul_zero, add_zero]; exact mul_pos (sub_pos.mpr (hm_lt j hj)) ih)
    k hk
  have hη_n : ∀ k ≥ n, (x k) 1 = (x n) 1 * (scheduleRho n γ k)⁻¹ := fun k hk ↦ Nat.le_induction
    (by simp) (fun j hj ih ↦ by rw [hη_step j, hm_b j (hmn.trans hj), mul_zero, add_zero, ih,
      inv_scheduleRho, inv_scheduleRho, Finset.prod_Ico_succ_top hj]; ring) k hk
  obtain ⟨K₁, hK₁⟩ := exists_common_index_norm_sub_lt_generalFWTrajectory_of_unique (ε := 1 / 4)
    isCompact_unitSquarePolytope convex_unitSquarePolytope isContDiffNear_squareLowerBoundOp
    isMonotoneOperatorOn_squareLowerBoundOp hγ viSolutionSet_squareLowerBoundOp (by norm_num)
  refine ⟨x, sv, htraj, ⟨(x n) 1, hη_pos_m n hmn, hη_n⟩, eventually_atTop.mpr ⟨K₁, fun k hk ↦ ?_⟩⟩
  have hxk_close : |(x k) 0 - 1 / 2| < 1 / 4 := (show |(x k) 0 - 1 / 2| = ‖(x k - squareSol) 0‖
      by simp [Real.norm_eq_abs]) ▸ (PiLp.norm_apply_le (x k - squareSol) 0).trans_lt
    (hK₁ x sv htraj.isGeneralFWTrajectory k hk)
  have hsv0_half : |(sv k) 0 - 1 / 2| = 1 / 2 := by
    dsimp [sv, stepPair]; split_ifs <;> simp [e]; norm_num
  have h1 : γ k / 4 ≤ |(x (k + 1)) 0 - (x k) 0| := by
    have htri := abs_add_le ((sv k) 0 - (x k) 0) ((x k) 0 - 1 / 2)
    rw [sub_add_sub_cancel, hsv0_half] at htri
    rw [show (x (k + 1)) 0 - (x k) 0 = γ k * ((sv k) 0 - (x k) 0) by
      change (x k + γ k • (sv k - x k)) 0 - x k 0 = _; simp, abs_mul, abs_of_pos (hγ.pos k)]
    nlinarith [hγ.pos k]
  linarith [(abs_sub_le ((x (k + 1)) 0) (1 / 2) ((x k) 0)).trans_eq (by rw [abs_sub_comm (1 / 2)]),
    le_max_left |(x k) 0 - 1 / 2| |(x (k + 1)) 0 - 1 / 2|,
    le_max_right |(x k) 0 - 1 / 2| |(x (k + 1)) 0 - 1 / 2|]

private lemma not_isLittleO_inv_of_not_tendsto {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → E) (hnt : ¬ Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖f k‖) atTop (𝓝 0)) :
    ¬ Asymptotics.IsLittleO atTop f (fun k : ℕ ↦ ((k : ℝ))⁻¹) := by
  intro ho; apply hnt; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Asymptotics.isLittleO_iff.mp ho (half_pos hε))
  refine ⟨max N 1, fun k hk ↦ ?_⟩
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr ((le_max_right N 1).trans hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hk_pos.le (norm_nonneg _))]
  exact ((mul_le_mul_of_nonneg_left ((hN k ((le_max_left N 1).trans hk)).trans_eq
    (by rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)])) hk_pos.le).trans_eq
    (by field_simp [hk_pos.ne'])).trans_lt (half_lt_self hε)

private lemma not_tendsto_of_inv_scheduleRho_pow {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ) (hγ_lt : ∀ k ≥ n, γ k < 1)
    {g : ℕ → ℝ} (hg_nn : ∀ k, 0 ≤ g k) {c_n c_osc : ℝ} (hc_n : 0 < c_n) (hc_osc : 0 < c_osc)
    (hret : ∀ k ≥ n, (c_n * (scheduleRho n γ k)⁻¹) ^ p ≤ g k)
    (hosc : ∀ᶠ k : ℕ in atTop, c_osc * γ k ≤ max (g k) (g (k + 1))) :
    ¬ Tendsto (fun k : ℕ ↦ (k : ℝ) * g k) atTop (𝓝 0) := by
  intro htend
  have hg_succ : Tendsto (fun k : ℕ ↦ (k : ℝ) * g (k + 1)) atTop (𝓝 0) := squeeze_zero
    (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (hg_nn (k + 1))) (fun k ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ k)) (hg_nn (k + 1))) ((tendsto_add_atTop_iff_nat 1).mpr htend)
  have ho_γ : Tendsto (fun k : ℕ ↦ (k : ℝ) * γ k) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦ mul_nonneg (Nat.cast_nonneg k)
      (hγ.pos k).le) (hosc.mono fun k hk ↦ ?_)
      (by simpa using (htend.max hg_succ).const_mul c_osc⁻¹)
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hk_nn)
      (inv_nonneg.mpr hc_osc.le)
    rw [mul_max_of_nonneg _ _ hk_nn] at h1; exact h1.trans_eq' (by field_simp [hc_osc.ne'])
  let ε : ℝ := (2 * (p : ℝ))⁻¹
  obtain ⟨c_ε, hc_ε, M, hnM, hM⟩ := inv_scheduleRho_ge_rpow_of_littleO hn hγ.pos hγ_lt
    hγ.tendsto_zero ho_γ (inv_pos.mpr (by positivity : 0 < 2 * (p : ℝ)))
  have hcontra : ∀ᶠ k : ℕ in atTop, (c_n * c_ε) ^ p ≤ (k : ℝ) * g k := by
    filter_upwards [eventually_ge_atTop (max M 1)] with k hk
    have hk1 := (le_max_right M 1).trans hk; have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hpow : (k : ℝ) * ((k : ℝ) ^ (-ε)) ^ p = (k : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hk_pos.le]
      nth_rw 1 [← Real.rpow_one (k : ℝ)]; rw [← Real.rpow_add hk_pos]
      congr 1; dsimp [ε]; field_simp [(Nat.cast_pos.mpr hp).ne']; ring
    exact ((le_mul_of_one_le_right (pow_nonneg (mul_nonneg hc_n.le hc_ε.le) p)
      (Real.one_le_rpow (Nat.one_le_cast.mpr hk1) (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans_eq
        (by rw [← hpow]; ring)).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hM k ((le_max_left M 1).trans hk)) hc_n.le) p).trans
          (hret k (hnM.trans ((le_max_left M 1).trans hk)))) hk_pos.le)
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds htend hcontra,
    pow_pos (mul_pos hc_n hc_ε) p]

/-- Matching schedule lower bound on `unitSquarePolytope` with `squareLowerBoundOp`:
for any admissible schedule `γ` and `n ≥ 1` with `γ k < 1` for `k ≥ n`, there exist an exact
vertex trajectory `(x, sv)` and constants `c_n, c > 0` yielding pointwise vertical retention
$c_n \rho_k^{-1} \le \|x_k - x^*\|$, the adjacent-iterate bound
$c \max\{\gamma_k, \rho_k^{-1}\} \le \max\{\|x_k - x^*\|, \|x_{k+1} - x^*\|\}$ eventually,
and failure of $o(k^{-1})$ decay. -/
theorem schedule_lower_bound_square {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ) {n : ℕ}
    (hn : 1 ≤ n) (hγ_lt : ∀ k ≥ n, γ k < 1) :
    ∃ x sv : ℕ → EuclideanSpace ℝ (Fin 2),
      IsVertexFWTrajectory unitSquarePolytope squareLowerBoundOp γ x sv ∧
      (∃ c_n > 0, ∀ k ≥ n, c_n * (scheduleRho n γ k)⁻¹ ≤ ‖x k - squareSol‖) ∧
      (∃ c > 0, ∀ᶠ k : ℕ in atTop,
        c * scheduleRateFactor n γ k ≤ max ‖x k - squareSol‖ ‖x (k + 1) - squareSol‖) ∧
      ¬ Asymptotics.IsLittleO atTop (fun k ↦ x k - squareSol) (fun k : ℕ ↦ ((k : ℝ))⁻¹) ∧
      ¬ Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x k - squareSol‖) atTop (𝓝 0) := by
  obtain ⟨x, sv, htraj, ⟨c_n, hc_n, hη_n⟩, hosc⟩ := exists_square_lower_traj hγ hγ_lt
  have hpt (k : ℕ) (hk : n ≤ k) : c_n * (scheduleRho n γ k)⁻¹ ≤ ‖x k - squareSol‖ :=
    ((by rw [hη_n k hk, abs_of_nonneg (mul_nonneg hc_n.le (inv_nonneg.mpr
      (scheduleRho_pos hγ_lt).le))] : c_n * (scheduleRho n γ k)⁻¹ ≤ |(x k) 1|).trans_eq
      (by simp [Real.norm_eq_abs])).trans (PiLp.norm_apply_le (x k - squareSol) 1)
  let c : ℝ := min c_n (1 / 8); have hc_pos : 0 < c := lt_min hc_n (by norm_num)
  have htwo : ∀ᶠ k : ℕ in atTop,
      c * scheduleRateFactor n γ k ≤ max ‖x k - squareSol‖ ‖x (k + 1) - squareSol‖ := by
    filter_upwards [hosc, eventually_ge_atTop n] with k hk_osc hk_n
    have h0_le (j : ℕ) : |(x j) 0 - 1 / 2| ≤ ‖x j - squareSol‖ := (by simp [Real.norm_eq_abs] :
      |(x j) 0 - 1 / 2| = ‖(x j - squareSol) 0‖) ▸ PiLp.norm_apply_le (x j - squareSol) 0
    rw [scheduleRateFactor_def, mul_max_of_nonneg _ _ hc_pos.le]
    exact max_le ((mul_le_mul_of_nonneg_right (min_le_right _ _) (hγ.pos k).le).trans
        (by linarith [hk_osc.trans (max_le_max (h0_le k) (h0_le (k + 1)))]))
      ((mul_le_mul_of_nonneg_right (min_le_left _ _)
        (inv_nonneg.mpr (scheduleRho_pos hγ_lt).le)).trans ((hpt k hk_n).trans (le_max_left _ _)))
  have hnot_tendsto := not_tendsto_of_inv_scheduleRho_pow hn le_rfl hγ hγ_lt (fun _ ↦ norm_nonneg _)
    hc_n hc_pos (fun k hk ↦ by simpa using hpt k hk) (htwo.mono fun k hk ↦
    (mul_le_mul_of_nonneg_left (scheduleRateFactor_def n γ k ▸ le_max_left _ _) hc_pos.le).trans hk)
  exact ⟨x, sv, htraj, ⟨c_n, hc_n, hpt⟩, ⟨c, hc_pos, htwo⟩,
    not_isLittleO_inv_of_not_tendsto _ hnot_tendsto, hnot_tendsto⟩

/-- No admissible step-size schedule can achieve uniform $o(k^{-1})$ last-iterate convergence on
`unitSquarePolytope` with `squareLowerBoundOp`, even though the instance satisfies all hypotheses
of the uniform rate theorem. -/
theorem not_uniform_littleO_inv_of_isAdmissibleSchedule {γ : ℕ → ℝ}
    (hγ : IsAdmissibleSchedule γ) :
    ¬ ∀ x sv : ℕ → EuclideanSpace ℝ (Fin 2),
      IsVertexFWTrajectory unitSquarePolytope squareLowerBoundOp γ x sv →
      Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x k - squareSol‖) atTop (𝓝 0) := by
  intro hunif; obtain ⟨n, hn, hγ_lt⟩ := exists_lt_one_ge_of_admissible hγ
  obtain ⟨x, sv, htraj, _, _, _, hnot⟩ := schedule_lower_bound_square hγ hn hγ_lt
  exact hnot (hunif x sv htraj)

private lemma reciprocalStep_ge_div_one_add {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {k : ℕ}
    (hk : 1 ≤ k) : (α / (1 + β)) * (k : ℝ)⁻¹ ≤ reciprocalStep α β k := by
  have hβ := hα.trans_le hαβ
  rw [(by field_simp : (α / (1 + β)) * (k : ℝ)⁻¹ = α / ((1 + β) * (k : ℝ))),
    reciprocalStep_apply, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hβ.le (sub_nonneg.mpr (Nat.one_le_cast.mpr hk))]

private lemma inv_scheduleRho_reciprocal_ge {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ c > 0, ∀ k : ℕ, 1 ≤ k → c * (k : ℝ) ^ (-α) ≤ (scheduleRho 1 (reciprocalStep α β) k)⁻¹ := by
  obtain ⟨_, c₂, hc₁, hc₁₂, hrho⟩ := exists_scheduleRho_reciprocalStep_asymp_bounds hα hαβ
  exact ⟨c₂⁻¹, inv_pos.mpr (hc₁.trans_le hc₁₂), fun k hk ↦ (inv_anti₀
    (scheduleRho_pos (fun _ hj ↦ reciprocalStep_lt_one hα hαβ hj)) (hrho k hk).2).trans_eq'
      (by rw [Real.rpow_neg (Nat.cast_nonneg k), mul_inv, mul_comm])⟩

/-- Tight two-iterate lower bound of order $k^{-\min\{\alpha, 1\}}$ for reciprocal steps
$\gamma_k = \alpha / (k + \beta)$ ($0 < \alpha \le \beta$) on `unitSquarePolytope` with
`squareLowerBoundOp`. -/
theorem reciprocal_two_step_lower_bound {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ x sv : ℕ → EuclideanSpace ℝ (Fin 2),
      IsVertexFWTrajectory unitSquarePolytope squareLowerBoundOp (reciprocalStep α β) x sv ∧
      ∃ c > 0, ∀ᶠ k : ℕ in atTop,
        c * (k : ℝ) ^ (-min α 1) ≤ max ‖x k - squareSol‖ ‖x (k + 1) - squareSol‖ := by
  obtain ⟨x, sv, htraj, _, ⟨c₀, hc₀, htwo⟩, _⟩ := schedule_lower_bound_square
    (isAdmissibleSchedule_reciprocalStep hα hαβ) le_rfl fun _ hk ↦ reciprocalStep_lt_one hα hαβ hk
  obtain ⟨c₂, hc₂, hrho_inv⟩ := inv_scheduleRho_reciprocal_ge hα hαβ
  let c₁ : ℝ := min (α / (1 + β)) c₂
  refine ⟨x, sv, htraj, c₀ * c₁, mul_pos hc₀ (lt_min (div_pos hα (by linarith)) hc₂), ?_⟩
  filter_upwards [htwo, eventually_ge_atTop 1] with k hk_two hk1
  refine (mul_assoc c₀ c₁ _ ▸ mul_le_mul_of_nonneg_left (?_ : c₁ * (k : ℝ) ^ (-min α 1) ≤
    scheduleRateFactor 1 (reciprocalStep α β) k) hc₀.le).trans hk_two
  rw [scheduleRateFactor_def]; rcases le_total α 1 with hα1 | hα1
  · rw [min_eq_left hα1]
    exact ((mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans (hrho_inv k hk1)).trans (le_max_right _ _)
  · rw [min_eq_right hα1, Real.rpow_neg_one]
    exact ((mul_le_mul_of_nonneg_right (min_le_left _ _)
      (inv_nonneg.mpr (Nat.cast_nonneg k))).trans
      (reciprocalStep_ge_div_one_add hα hαβ hk1)).trans (le_max_left _ _)

end ScheduleLowerBounds

/-! ### Tight Gap Exponents and General-Schedule Gap Obstructions -/

section GapSharpness

private lemma lipschitzOnWith_squareLowerBoundOp :
    LipschitzOnWith 1 squareLowerBoundOp unitSquarePolytope := fun _ _ _ _ ↦ by
  simp only [edist_dist, dist_eq_norm, squareLowerBoundOp_eq_sub_sol, sub_sub_sub_cancel_right,
    ENNReal.coe_one, one_mul, le_rfl]

private lemma traj_mem_unitSquarePolytope {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    {Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x sv : ℕ → EuclideanSpace ℝ (Fin 2)}
    (ht : IsVertexFWTrajectory unitSquarePolytope Φ γ x sv) :
    ∀ k, x k ∈ unitSquarePolytope :=
  let ht' := isVertexFWTrajectory_iff.mp ht
  mem_of_convex_step convex_unitSquarePolytope (fun k ↦ ⟨(hγ.pos k).le, hγ.le_one k⟩) ht'.1
    (fun k ↦ extremePoints_subset (ht'.2.1 k).1) ht'.2.2

private lemma exists_square_gap_oscillation {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    {n : ℕ} (hγ_lt : ∀ k ≥ n, γ k < 1) :
    ∃ x sv : ℕ → EuclideanSpace ℝ (Fin 2),
      IsVertexFWTrajectory unitSquarePolytope squareLowerBoundOp γ x sv ∧
      (∀ k, x k ∈ unitSquarePolytope) ∧
      (∃ c_n > 0, ∀ k ≥ n, (x k) 1 = c_n * (scheduleRho n γ k)⁻¹) ∧
      (∀ᶠ k : ℕ in atTop,
        γ k / 16 ≤ max (fwGap unitSquarePolytope squareLowerBoundOp (x k))
          (fwGap unitSquarePolytope squareLowerBoundOp (x (k + 1)))) ∧
      (∀ᶠ k : ℕ in atTop,
        γ k ^ 2 / 256 ≤ max (dualGap unitSquarePolytope squareLowerBoundOp (x k))
          (dualGap unitSquarePolytope squareLowerBoundOp (x (k + 1)))) := by
  obtain ⟨x, sv, htraj, hη, hosc⟩ := exists_square_lower_traj hγ hγ_lt
  have hx_mem := traj_mem_unitSquarePolytope hγ htraj
  have hV_lo (j : ℕ) : (1 / 2 : ℝ) * |(x j) 0 - 1 / 2| ≤
      fwGap unitSquarePolytope squareLowerBoundOp (x j) := by
    rw [fwGap_squareLowerBoundOp (hx_mem j)]
    linarith [sq_nonneg ((x j) 0 - 1 / 2), sq_nonneg ((x j) 1)]
  have hG_lo (j : ℕ) : (1 / 4 : ℝ) * |(x j) 0 - 1 / 2| ^ 2 ≤
      dualGap unitSquarePolytope squareLowerBoundOp (x j) := by
    rw [dualGap_squareLowerBoundOp (hx_mem j), sq_abs]; linarith [sq_nonneg ((x j) 1)]
  refine ⟨x, sv, htraj, hx_mem, hη, hosc.mono fun k hk ↦ ?_, hosc.mono fun k hk ↦ ?_⟩
  · exact (le_max_iff.mp hk).elim (fun h ↦ (show γ k / 16 ≤ _ by linarith [hV_lo k]).trans
      (le_max_left _ _)) fun h ↦ (show γ k / 16 ≤ _ by linarith [hV_lo (k + 1)]).trans
      (le_max_right _ _)
  · have hsq {a : ℝ} (ha : γ k / 8 ≤ a) : γ k ^ 2 / 256 ≤ (1 / 4 : ℝ) * a ^ 2 := by
      nlinarith [pow_le_pow_left₀ (div_nonneg (hγ.pos k).le (by norm_num)) ha 2]
    exact (le_max_iff.mp hk).elim (fun h ↦ (hsq h).trans ((hG_lo k).trans (le_max_left _ _)))
      fun h ↦ (hsq h).trans ((hG_lo (k + 1)).trans (le_max_right _ _))

private lemma exists_skew_vertical_lower_bound {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ x sv : ℕ → EuclideanSpace ℝ (Fin 2),
      IsVertexFWTrajectory unitSquarePolytope skewSquareOp (reciprocalStep α β) x sv ∧
      ∃ c > 0, ∀ k : ℕ, 1 ≤ k →
        c * (k : ℝ) ^ (-α) ≤ dualGap unitSquarePolytope skewSquareOp (x k) ∧
        dualGap unitSquarePolytope skewSquareOp (x k) ≤
          fwGap unitSquarePolytope skewSquareOp (x k) := by
  let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
  let x₀ : EuclideanSpace ℝ (Fin 2) := if α < β then e ![1 / 2, 1] else e ![0, 0]
  obtain ⟨x, sv, hx0, htraj, hx_mem⟩ := exists_isVertexFWTrajectory isPolytope_unitSquarePolytope
    skewSquareOp (fun k ↦ ⟨(reciprocalStep_pos hα hαβ k).le, reciprocalStep_le_one hα hαβ k⟩)
    (by dsimp [x₀]; split_ifs <;> simp [e]; norm_num : x₀ ∈ unitSquarePolytope)
  have htraj' := isVertexFWTrajectory_iff.mp htraj
  have hx1_pos : 0 < (x 1) 1 := by
    have hstep0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (htraj'.2.2 0)
    change x 1 1 = x 0 1 + reciprocalStep α β 0 * (sv 0 1 - x 0 1) at hstep0
    have hsv0 := mem_unitSquarePolytope_iff.mp (extremePoints_subset (htraj'.2.1 0).1)
    by_cases hlt : α < β
    · have hγ0 : reciprocalStep α β 0 < 1 := by
        rwa [reciprocalStep_apply, Nat.cast_zero, zero_add, div_lt_one (hα.trans_le hαβ)]
      rw [show x 0 1 = 1 by simp [hx0, x₀, hlt, e]] at hstep0
      nlinarith [hsv0.2.1, reciprocalStep_pos hα hαβ 0]
    · have hx0_eq : x 0 = e ![0, 0] := by simp [hx0, x₀, hlt]
      have hlmo := (mem_lmoSet_iff.mp (htraj'.2.1 0).2).2 (e ![1, 1]) (by simp [e])
      rw [hx0_eq, PiLp.inner_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two] at hlmo
      simp [e] at hlmo
      rw [show x 0 1 = 0 by simp [hx0_eq, e], show reciprocalStep α β 0 = 1 by
        rw [reciprocalStep_apply, le_antisymm hαβ (le_of_not_gt hlt)]
        simp [(hα.trans_le hαβ).ne']] at hstep0
      nlinarith [hsv0.1.2, hsv0.2.2]
  have hη_ge : ∀ k ≥ 1, (x 1) 1 * (scheduleRho 1 (reciprocalStep α β) k)⁻¹ ≤ (x k) 1 := fun k hk ↦
    Nat.le_induction (by simp) (fun m hm ih ↦ by
      have hstepm := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (htraj'.2.2 m)
      change x (m + 1) 1 = x m 1 + reciprocalStep α β m * (sv m 1 - x m 1) at hstepm
      rw [inv_scheduleRho, Finset.prod_Ico_succ_top hm, ← inv_scheduleRho, ← mul_assoc]
      nlinarith [mul_le_mul_of_nonneg_right ih
        (sub_nonneg.mpr (reciprocalStep_lt_one hα hαβ hm).le),
        mul_nonneg (reciprocalStep_pos hα hαβ m).le
          (mem_unitSquarePolytope_iff.mp (extremePoints_subset (htraj'.2.1 m).1)).2.1]) k hk
  obtain ⟨c₂, hc₂, hrho_inv⟩ := inv_scheduleRho_reciprocal_ge hα hαβ
  refine ⟨x, sv, htraj, ((x 1) 1 / 4) * c₂, by positivity, fun k hk ↦ ⟨((div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (hrho_inv k hk) hx1_pos.le).trans (hη_ge k hk)) (by norm_num)).trans
    (div_four_le_dualGap_skewSquareOp (x k))).trans_eq' (by ring),
    dualGap_le_fwGap_skewSquareOp (hx_mem k)⟩⟩

/-- For $\alpha \ge 1$, `squareLowerBoundOp` on `unitSquarePolytope` attains the tight two-step
Frank--Wolfe gap lower bound $k^{-1} = k^{-\min\{\alpha, 1\}}$. -/
theorem reciprocal_fwGap_lower_bound_square {α β : ℝ} (hα1 : 1 ≤ α) (hαβ : α ≤ β) :
    ∃ x sv : ℕ → EuclideanSpace ℝ (Fin 2),
      IsVertexFWTrajectory unitSquarePolytope squareLowerBoundOp (reciprocalStep α β) x sv ∧
      ∃ c > 0, ∀ᶠ k : ℕ in atTop,
        c * (k : ℝ) ^ (-min α 1) ≤
          max (fwGap unitSquarePolytope squareLowerBoundOp (x k))
            (fwGap unitSquarePolytope squareLowerBoundOp (x (k + 1))) := by
  have hα : 0 < α := zero_lt_one.trans_le hα1
  obtain ⟨x, sv, htraj, _, _, hV, _⟩ := exists_square_gap_oscillation
    (isAdmissibleSchedule_reciprocalStep hα hαβ) fun _ hk ↦ reciprocalStep_lt_one hα hαβ hk
  refine ⟨x, sv, htraj, (α / (1 + β)) / 16, div_pos (div_pos hα (by linarith)) (by norm_num), ?_⟩
  filter_upwards [hV, eventually_ge_atTop 1] with k hkV hk1
  rw [min_eq_right hα1, Real.rpow_neg_one]
  exact ((div_le_div_of_nonneg_right (reciprocalStep_ge_div_one_add hα hαβ hk1)
    (by norm_num)).trans_eq' (by ring)).trans hkV

/-- For $0 < \alpha \le 1$, `skewSquareOp` on `unitSquarePolytope` attains the tight
Frank--Wolfe gap lower bound $k^{-\alpha} = k^{-\min\{\alpha, 1\}}$. -/
theorem reciprocal_fwGap_lower_bound_skew {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hαβ : α ≤ β) :
    ∃ x sv : ℕ → EuclideanSpace ℝ (Fin 2),
      IsVertexFWTrajectory unitSquarePolytope skewSquareOp (reciprocalStep α β) x sv ∧
      ∃ c > 0, ∀ᶠ k : ℕ in atTop,
        c * (k : ℝ) ^ (-min α 1) ≤
          max (fwGap unitSquarePolytope skewSquareOp (x k))
            (fwGap unitSquarePolytope skewSquareOp (x (k + 1))) := by
  obtain ⟨x, sv, htraj, c, hc, hbound⟩ := exists_skew_vertical_lower_bound hα hαβ
  exact ⟨x, sv, htraj, c, hc, eventually_atTop.mpr ⟨1, fun k hk ↦ (min_eq_left hα1).symm ▸
    ((hbound k hk).1.trans (hbound k hk).2).trans (le_max_left _ _)⟩⟩

/-- For $\alpha \ge 2$, `squareLowerBoundOp` on `unitSquarePolytope` attains the tight two-step
dual gap lower bound $k^{-2} = k^{-\min\{\alpha, 2\}}$. -/
theorem reciprocal_dualGap_lower_bound_square {α β : ℝ} (hα2 : 2 ≤ α) (hαβ : α ≤ β) :
    ∃ x sv : ℕ → EuclideanSpace ℝ (Fin 2),
      IsVertexFWTrajectory unitSquarePolytope squareLowerBoundOp (reciprocalStep α β) x sv ∧
      ∃ c > 0, ∀ᶠ k : ℕ in atTop,
        c * (k : ℝ) ^ (-min α 2) ≤
          max (dualGap unitSquarePolytope squareLowerBoundOp (x k))
            (dualGap unitSquarePolytope squareLowerBoundOp (x (k + 1))) := by
  have hα : 0 < α := zero_lt_two.trans_le hα2; have := hα.trans_le hαβ
  obtain ⟨x, sv, htraj, _, _, _, hG⟩ := exists_square_gap_oscillation
    (isAdmissibleSchedule_reciprocalStep hα hαβ) fun _ hk ↦ reciprocalStep_lt_one hα hαβ hk
  refine ⟨x, sv, htraj, (α / (1 + β)) ^ 2 / 256, by positivity, ?_⟩
  filter_upwards [hG, eventually_ge_atTop 1] with k hkG hk1
  rw [show (α / (1 + β)) ^ 2 / 256 * (k : ℝ) ^ (-min α 2) =
      ((α / (1 + β)) * (k : ℝ)⁻¹) ^ 2 / 256 by
    rw [min_eq_right hα2, Real.rpow_neg (Nat.cast_nonneg k), Real.rpow_two, ← inv_pow]; ring]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (reciprocalStep_ge_div_one_add hα hαβ hk1) 2) (by norm_num)).trans hkG

/-- For $0 < \alpha \le 2$, `skewSquareOp` on `unitSquarePolytope` attains the tight dual gap
lower bound $k^{-\alpha} = k^{-\min\{\alpha, 2\}}$. -/
theorem reciprocal_dualGap_lower_bound_skew {α β : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) (hαβ : α ≤ β) :
    ∃ x sv : ℕ → EuclideanSpace ℝ (Fin 2),
      IsVertexFWTrajectory unitSquarePolytope skewSquareOp (reciprocalStep α β) x sv ∧
      ∃ c > 0, ∀ᶠ k : ℕ in atTop,
        c * (k : ℝ) ^ (-min α 2) ≤
          max (dualGap unitSquarePolytope skewSquareOp (x k))
            (dualGap unitSquarePolytope skewSquareOp (x (k + 1))) := by
  obtain ⟨x, sv, htraj, c, hc, hbound⟩ := exists_skew_vertical_lower_bound hα hαβ
  exact ⟨x, sv, htraj, c, hc, eventually_atTop.mpr ⟨1, fun k hk ↦ (min_eq_left hα2).symm ▸
    (hbound k hk).1.trans (le_max_left _ _)⟩⟩

/-- Tightness of the Frank--Wolfe gap exponent $\min\{\alpha, 1\}$ and dual gap exponent
$\min\{\alpha, 2\}$ for reciprocal steps $\gamma_k = \alpha / (k + \beta)$ ($0 < \alpha \le
\beta$) over two consecutive iterates on one of the two fixed `[0, 1]^2` instances
`{squareLowerBoundOp, skewSquareOp}`. -/
theorem reciprocal_gap_exponents_tight {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    (∃ Φ ∈ ({squareLowerBoundOp, skewSquareOp} :
        Set (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))),
      ∃ x sv : ℕ → EuclideanSpace ℝ (Fin 2),
        IsVertexFWTrajectory unitSquarePolytope Φ (reciprocalStep α β) x sv ∧
        ∃ c > 0, ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ (-min α 1) ≤
          max (fwGap unitSquarePolytope Φ (x k)) (fwGap unitSquarePolytope Φ (x (k + 1)))) ∧
    (∃ Φ ∈ ({squareLowerBoundOp, skewSquareOp} :
        Set (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))),
      ∃ x sv : ℕ → EuclideanSpace ℝ (Fin 2),
        IsVertexFWTrajectory unitSquarePolytope Φ (reciprocalStep α β) x sv ∧
        ∃ c > 0, ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ (-min α 2) ≤
          max (dualGap unitSquarePolytope Φ (x k)) (dualGap unitSquarePolytope Φ (x (k + 1)))) :=
  ⟨le_total α 1 |>.elim
      (fun h ↦ ⟨skewSquareOp, by simp, reciprocal_fwGap_lower_bound_skew hα h hαβ⟩)
      fun h ↦ ⟨squareLowerBoundOp, by simp, reciprocal_fwGap_lower_bound_square h hαβ⟩,
    le_total α 2 |>.elim
      (fun h ↦ ⟨skewSquareOp, by simp, reciprocal_dualGap_lower_bound_skew hα h hαβ⟩)
      fun h ↦ ⟨squareLowerBoundOp, by simp, reciprocal_dualGap_lower_bound_square h hαβ⟩⟩

/-- For every admissible step-size schedule `γ`, there is an exact vertex trajectory on
`unitSquarePolytope` with `squareLowerBoundOp` whose Frank--Wolfe gap is not $o(k^{-1})$ and
whose dual gap is not $o(k^{-2})$. -/
theorem general_schedule_gaps_not_littleO {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ) :
    ∃ x sv : ℕ → EuclideanSpace ℝ (Fin 2),
      IsVertexFWTrajectory unitSquarePolytope squareLowerBoundOp γ x sv ∧
      ¬ Tendsto (fun k : ℕ ↦ (k : ℝ) * fwGap unitSquarePolytope squareLowerBoundOp (x k))
        atTop (𝓝 0) ∧
      ¬ Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ 2) * dualGap unitSquarePolytope squareLowerBoundOp (x k))
        atTop (𝓝 0) := by
  obtain ⟨n, hn, hγ_lt⟩ := exists_lt_one_ge_of_admissible hγ
  obtain ⟨x, sv, htraj, hx_mem, ⟨c_n, hc_n, hη⟩, hV_osc, _⟩ :=
    exists_square_gap_oscillation hγ hγ_lt
  have hnot_V := not_tendsto_of_inv_scheduleRho_pow hn (by decide : 1 ≤ 2) hγ hγ_lt
    (fun k ↦ fwGap_nonneg isCompact_unitSquarePolytope _ (hx_mem k)) hc_n
    (by norm_num : (0 : ℝ) < 1 / 16) (fun k hk ↦ by
      rw [← hη k hk, fwGap_squareLowerBoundOp (hx_mem k)]
      linarith [sq_nonneg ((x k) 0 - 1 / 2), abs_nonneg ((x k) 0 - 1 / 2)])
    (hV_osc.mono fun k hk ↦ by linarith)
  refine ⟨x, sv, htraj, hnot_V, fun htend ↦ hnot_V ?_⟩
  let C₀ : ℝ := (1 : ℝ≥0) * Metric.diam unitSquarePolytope + ‖squareLowerBoundOp squareSol‖
  have hlim_C : Tendsto (fun k : ℕ ↦ C₀ * ((k : ℝ) * ‖x k - squareSol‖)) atTop (𝓝 0) := by
    simpa using (((by simpa using (htend.const_mul 4).sqrt : Tendsto (fun k : ℕ ↦ √(4 *
      (((k : ℝ) ^ 2) * dualGap unitSquarePolytope squareLowerBoundOp (x k)))) atTop (𝓝 0)).congr
      fun k ↦ by rw [dualGap_squareLowerBoundOp_eq_norm_sq (hx_mem k),
        show 4 * ((k : ℝ) ^ 2 * (1 / 4 * ‖x k - squareSol‖ ^ 2)) =
          ((k : ℝ) * ‖x k - squareSol‖) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _))]).const_mul C₀)
  exact squeeze_zero (fun k ↦ mul_nonneg (Nat.cast_nonneg k)
      (fwGap_nonneg isCompact_unitSquarePolytope _ (hx_mem k)))
    (fun k ↦ (mul_le_mul_of_nonneg_left (fwGap_le_mul_norm_sub isCompact_unitSquarePolytope
      lipschitzOnWith_squareLowerBoundOp isVariationalInequalitySol_squareLowerBoundOp (hx_mem k))
      (Nat.cast_nonneg k)).trans_eq (by dsimp only [C₀]; ring)) hlim_C

end GapSharpness

/-! ### Oracle Counts for Sustained Variational Inequality Gap Accuracy -/

section OracleTailCounts

private lemma tailAccuracyCount_upper_of_rpow {α : Type*} {R : α → ℝ} {x : ℕ → α} {C a : ℝ}
    (hC : 0 < C) (ha : 0 < a) (hbound : ∀ k : ℕ, 1 ≤ k → R (x k) ≤ C * (k : ℝ) ^ (-a)) :
    (∀ ε : ℝ, 0 < ε → (tailAccuracySet R ε x).Nonempty) ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (tailAccuracyCount R ε x : ℝ) ≤ (C ^ (1 / a) + 1) * ε ^ (-1 / a) := by
  have hmem (ε) (hε : 0 < ε) : max 1 (Nat.ceil ((C / ε) ^ (1 / a))) ∈ tailAccuracySet R ε x :=
    mem_tailAccuracySet_iff.mpr fun k hk ↦ ((hbound k ((le_max_left _ _).trans hk)).trans
      (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos (by positivity)
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hk)))
        (by linarith)).trans_eq (by rw [← Real.rpow_mul (div_pos hC hε).le, mul_neg,
          one_div_mul_cancel ha.ne', Real.rpow_neg_one, inv_div])) hC.le)).trans_eq
      (mul_div_cancel₀ _ hC.ne')
  refine ⟨fun ε hε ↦ ⟨_, hmem ε hε⟩, fun ε ⟨hε0, hε1⟩ ↦ ?_⟩
  have hN_real : ((max 1 (Nat.ceil ((C / ε) ^ (1 / a))) : ℕ) : ℝ) ≤
      C ^ (1 / a) * ε ^ (-1 / a) + 1 := by
    rw [Nat.cast_max, Nat.cast_one, div_eq_mul_inv, Real.mul_rpow hC.le (inv_nonneg.mpr hε0.le),
      Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le, ← neg_div]
    exact max_le (le_add_of_nonneg_left (by positivity)) (Nat.ceil_lt_add_one (by positivity)).le
  have hε_pow : 1 ≤ ε ^ (-1 / a) := by
    rw [neg_div, Real.rpow_neg hε0.le, ← Real.inv_rpow hε0.le]
    exact Real.one_le_rpow ((one_le_inv₀ hε0).mpr hε1.le) (by positivity)
  linarith [(Nat.cast_le.mpr (tailAccuracyCount_le (hmem ε hε0))).trans hN_real]

private lemma tailAccuracyCount_lower_of_two_step_rpow {α : Type*} {R : α → ℝ} {x : ℕ → α}
    (hne : ∀ ε > 0, (tailAccuracySet R ε x).Nonempty) {c₀ a : ℝ} (hc₀ : 0 < c₀) (ha : 0 < a)
    {K₀ : ℕ} (hlow : ∀ k ≥ K₀, c₀ * (k : ℝ) ^ (-a) ≤ max (R (x k)) (R (x (k + 1)))) :
    ∃ c > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), c * ε ^ (-1 / a) ≤ (tailAccuracyCount R ε x : ℝ) := by
  let M : ℕ := max K₀ 1
  have hε₀ : 0 < c₀ * (M : ℝ) ^ (-a) := mul_pos hc₀
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (zero_lt_one.trans_le (le_max_right _ _))) _)
  refine ⟨c₀ ^ (1 / a), Real.rpow_pos_of_pos hc₀ _, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε ⟨hε_pos, _⟩
  let N := tailAccuracyCount R ε x
  have hm := mem_tailAccuracySet_iff.mp (tailAccuracyCount_mem (hne ε hε_pos))
  have hMN : M < N := by
    by_contra hle; have hNM := not_lt.mp hle
    linarith [max_le (hm M hNM) (hm (M + 1) (hNM.trans (Nat.le_succ M))),
      hlow M (le_max_left K₀ 1)]
  have hN_pos : 0 < (N : ℝ) :=
    Nat.cast_pos.mpr (zero_lt_one.trans_le ((le_max_right K₀ 1).trans hMN.le))
  have hN_pow : c₀ / ε ≤ (N : ℝ) ^ a := (div_le_iff₀ hε_pos).mpr ((mul_le_mul_of_nonneg_left
    ((hlow N ((le_max_left K₀ 1).trans hMN.le)).trans
      (max_le (hm N le_rfl) (hm (N + 1) (Nat.le_succ N)))) (Real.rpow_nonneg hN_pos.le a)).trans_eq'
    (by rw [mul_left_comm, ← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero, mul_one]))
  exact ((Real.rpow_le_rpow (by positivity) hN_pow (by positivity : 0 ≤ 1 / a)).trans_eq (by
    rw [← Real.rpow_mul hN_pos.le, mul_one_div_cancel ha.ne', Real.rpow_one])).trans_eq' (by
      rw [div_eq_mul_inv, Real.mul_rpow hc₀.le (inv_nonneg.mpr hε_pos.le),
        Real.inv_rpow hε_pos.le, ← Real.rpow_neg hε_pos.le, ← neg_div])

private lemma not_tendsto_rpow_tailAccuracyCount_of_not_tendsto {α : Type*} {R : α → ℝ}
    {x : ℕ → α} (hne : ∀ ε > 0, (tailAccuracySet R ε x).Nonempty) {a : ℝ} (ha : 0 < a)
    (hR_nn : ∀ k, 0 ≤ R (x k))
    (hnot : ¬ Tendsto (fun k : ℕ ↦ (k : ℝ) ^ a * R (x k)) atTop (𝓝 0)) :
    ¬ Tendsto (fun ε : ℝ ↦ ε ^ (1 / a) * (tailAccuracyCount R ε x : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  intro htend; apply hnot; rw [Metric.tendsto_atTop]; intro b hb
  have hb2 : 0 < (b / 2) ^ (1 / a) := Real.rpow_pos_of_pos (half_pos hb) _
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (htend (Metric.ball_mem_nhds 0 hb2))
  have hlim : Tendsto (fun k : ℕ ↦ (b / 2) * (k : ℝ) ^ (-a)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).const_mul (b / 2)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 δ hδ_pos)
  refine ⟨max K₁ 1, fun k hk ↦ ?_⟩
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr ((le_max_right K₁ 1).trans hk)
  let ε : ℝ := (b / 2) * (k : ℝ) ^ (-a)
  have hε_pos : 0 < ε := mul_pos (half_pos hb) (Real.rpow_pos_of_pos hk_pos _)
  have hball : ε ^ (1 / a) * (tailAccuracyCount R ε x : ℝ) ∈
      Metric.ball (0 : ℝ) ((b / 2) ^ (1 / a)) := by
    refine hδ ⟨?_, hε_pos⟩
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε_pos] using
      hK₁ k ((le_max_left K₁ 1).trans hk)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
    (Real.rpow_nonneg hε_pos.le _) (Nat.cast_nonneg _)),
    show ε ^ (1 / a) = (b / 2) ^ (1 / a) * (k : ℝ)⁻¹ by
      dsimp only [ε]; rw [Real.mul_rpow (half_pos hb).le (Real.rpow_nonneg hk_pos.le _),
        ← Real.rpow_mul hk_pos.le, neg_mul, mul_one_div_cancel ha.ne', Real.rpow_neg_one],
    mul_assoc] at hball
  have hN_le_k : tailAccuracyCount R ε x ≤ k := Nat.le_of_lt <| by
    simpa [hk_pos.ne'] using mul_lt_mul_of_pos_left
      (lt_of_mul_lt_mul_left (hball.trans_eq (mul_one _).symm) hb2.le) hk_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (hR_nn k))]
  exact ((mul_le_mul_of_nonneg_left
    ((mem_tailAccuracySet_iff.mp (tailAccuracyCount_mem (hne ε hε_pos))) k hN_le_k)
    (Real.rpow_nonneg hk_pos.le _)).trans_eq (by rw [mul_left_comm, ← Real.rpow_add hk_pos,
      add_neg_cancel, Real.rpow_zero, mul_one])).trans_lt (half_lt_self hb)

/-- Sustained gap-accuracy oracle tail count upper bounds: under exposed-face coercivity and
monotonicity with reciprocal steps $\gamma_k = \alpha / (k + \beta)$ ($0 < \alpha \le \beta$),
with $r = \min\{\alpha, 1\}$ and $s = \min\{\alpha, 2\}$, the tail sets are nonempty for all
$\varepsilon > 0$ and $N_{\mathrm{tail}}^V(\varepsilon; x) \le C_V \varepsilon^{-1/r}$,
$N_{\mathrm{tail}}^G(\varepsilon; x) \le C_G \varepsilon^{-1/s}$ for $\varepsilon \in (0, 1)$,
uniformly over starting points and vertex selections. -/
theorem oracle_tail_upper_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : Convex.IsPolytope K) {Φ : E → E}
    (hΦ : IsContDiffNear K Φ) (hmono : GameTheory.IsMonotoneOperatorOn K Φ) {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    let r : ℝ := min α 1
    let s : ℝ := min α 2
    ∃ C_V C_G : ℝ, 0 < C_V ∧ 0 < C_G ∧
      ∀ x sv : ℕ → E, IsVertexFWTrajectory K Φ (reciprocalStep α β) x sv →
        (∀ ε : ℝ, 0 < ε →
          (tailAccuracySet (fwGap K Φ) ε x).Nonempty ∧
          (tailAccuracySet (dualGap K Φ) ε x).Nonempty) ∧
        ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          (tailAccuracyCount (fwGap K Φ) ε x : ℝ) ≤ C_V * ε ^ (-1 / r) ∧
          (tailAccuracyCount (dualGap K Φ) ε x : ℝ) ≤ C_G * ε ^ (-1 / s) := by
  intro r s; obtain ⟨C_V0, C_G0, _, _, _, _, hrate⟩ :=
    gap_and_sq_dist_rates hK hΦ hmono hxStar hcoerc hα hαβ
  refine ⟨(max C_V0 1) ^ (1 / r) + 1, (max C_G0 1) ^ (1 / s) + 1, by positivity, by positivity,
    fun x sv hxs ↦ ?_⟩
  have hV := tailAccuracyCount_upper_of_rpow (zero_lt_one.trans_le (le_max_right C_V0 1))
    (lt_min hα zero_lt_one) (R := fwGap K Φ) (x := x) fun k hk ↦ (hrate x sv hxs k hk).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg k) _))
  have hG := tailAccuracyCount_upper_of_rpow (zero_lt_one.trans_le (le_max_right C_G0 1))
    (lt_min hα zero_lt_two) (R := dualGap K Φ) (x := x) fun k hk ↦ (hrate x sv hxs k hk).2.1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg k) _))
  exact ⟨fun ε hε ↦ ⟨hV.1 ε hε, hG.1 ε hε⟩, fun ε hε ↦ ⟨hV.2 ε hε, hG.2 ε hε⟩⟩

/-- Matching sustained gap-accuracy oracle tail count lower bounds for reciprocal steps
$\gamma_k = \alpha / (k + \beta)$ ($0 < \alpha \le \beta$), attained on one of the two fixed
`[0, 1]^2` instances `{squareLowerBoundOp, skewSquareOp}` for all sufficiently small
$\varepsilon > 0$. -/
theorem oracle_tail_matching_lower_bounds {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    let r : ℝ := min α 1
    let s : ℝ := min α 2
    (∃ Φ ∈ ({squareLowerBoundOp, skewSquareOp} :
        Set (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))),
      ∃ x sv : ℕ → EuclideanSpace ℝ (Fin 2),
        IsVertexFWTrajectory unitSquarePolytope Φ (reciprocalStep α β) x sv ∧
        (∀ ε > 0, (tailAccuracySet (fwGap unitSquarePolytope Φ) ε x).Nonempty) ∧
        ∃ c_V > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          c_V * ε ^ (-1 / r) ≤ (tailAccuracyCount (fwGap unitSquarePolytope Φ) ε x : ℝ)) ∧
    (∃ Φ ∈ ({squareLowerBoundOp, skewSquareOp} :
        Set (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))),
      ∃ x sv : ℕ → EuclideanSpace ℝ (Fin 2),
        IsVertexFWTrajectory unitSquarePolytope Φ (reciprocalStep α β) x sv ∧
        (∀ ε > 0, (tailAccuracySet (dualGap unitSquarePolytope Φ) ε x).Nonempty) ∧
        ∃ c_G > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          c_G * ε ^ (-1 / s) ≤ (tailAccuracyCount (dualGap unitSquarePolytope Φ) ε x : ℝ)) := by
  intro r s; obtain ⟨⟨Φ_V, hΦ_V, x_V, sv_V, htraj_V, c_V0, hc_V0, hlow_V⟩,
    ⟨Φ_G, hΦ_G, x_G, sv_G, htraj_G, c_G0, hc_G0, hlow_G⟩⟩ :=
    reciprocal_gap_exponents_tight hα hαβ
  have hne : ∀ Φ ∈ ({squareLowerBoundOp, skewSquareOp} :
      Set (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))),
      ∀ x sv, IsVertexFWTrajectory unitSquarePolytope Φ (reciprocalStep α β) x sv →
      ∀ ε > 0, (tailAccuracySet (fwGap unitSquarePolytope Φ) ε x).Nonempty ∧
        (tailAccuracySet (dualGap unitSquarePolytope Φ) ε x).Nonempty := by
    rintro Φ (rfl | rfl) x sv htraj ε hε
    · exact ((oracle_tail_upper_bounds isPolytope_unitSquarePolytope
        isContDiffNear_squareLowerBoundOp isMonotoneOperatorOn_squareLowerBoundOp
        isVariationalInequalitySol_squareLowerBoundOp hasFaceCoercivityAt_squareLowerBoundOp
        hα hαβ).choose_spec.choose_spec.2.2 x sv htraj).1 ε hε
    · exact ((oracle_tail_upper_bounds isPolytope_unitSquarePolytope isContDiffNear_skewSquareOp
        isMonotoneOperatorOn_skewSquareOp isVariationalInequalitySol_skewSquareOp
        hasFaceCoercivityAt_skewSquareOp hα hαβ).choose_spec.choose_spec.2.2 x sv htraj).1 ε hε
  have hneV (ε : ℝ) (hε : 0 < ε) := (hne Φ_V hΦ_V x_V sv_V htraj_V ε hε).1
  have hneG (ε : ℝ) (hε : 0 < ε) := (hne Φ_G hΦ_G x_G sv_G htraj_G ε hε).2
  obtain ⟨c_V, hc_V, hV⟩ := tailAccuracyCount_lower_of_two_step_rpow hneV hc_V0
    (lt_min hα zero_lt_one) (eventually_atTop.mp hlow_V).choose_spec
  obtain ⟨c_G, hc_G, hG⟩ := tailAccuracyCount_lower_of_two_step_rpow hneG hc_G0
    (lt_min hα zero_lt_two) (eventually_atTop.mp hlow_G).choose_spec
  exact ⟨⟨Φ_V, hΦ_V, x_V, sv_V, htraj_V, hneV, c_V, hc_V, hV⟩,
    ⟨Φ_G, hΦ_G, x_G, sv_G, htraj_G, hneG, c_G, hc_G, hG⟩⟩

/-- General-schedule sustained accuracy optimality obstruction: for every admissible schedule
`γ`, there exists an exact vertex trajectory `(x, sv)` on `unitSquarePolytope` with
`squareLowerBoundOp` whose tail sets are nonempty for all `ε > 0`, yet
$N_{\mathrm{tail}}^V(\varepsilon; x) \neq o(\varepsilon^{-1})$ and
$N_{\mathrm{tail}}^G(\varepsilon; x) \neq o(\varepsilon^{-1/2})$. -/
theorem oracle_tail_general_schedule_not_littleO {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ) :
    ∃ x sv : ℕ → EuclideanSpace ℝ (Fin 2),
      IsVertexFWTrajectory unitSquarePolytope squareLowerBoundOp γ x sv ∧
      (∀ ε > 0,
        (tailAccuracySet (fwGap unitSquarePolytope squareLowerBoundOp) ε x).Nonempty ∧
        (tailAccuracySet (dualGap unitSquarePolytope squareLowerBoundOp) ε x).Nonempty) ∧
      ¬ Tendsto (fun ε : ℝ ↦ ε *
        (tailAccuracyCount (fwGap unitSquarePolytope squareLowerBoundOp) ε x : ℝ))
          (𝓝[>] 0) (𝓝 0) ∧
      ¬ Tendsto (fun ε : ℝ ↦ ε ^ ((1 : ℝ) / 2) *
        (tailAccuracyCount (dualGap unitSquarePolytope squareLowerBoundOp) ε x : ℝ))
          (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨x, sv, htraj, hnot_V, hnot_G⟩ := general_schedule_gaps_not_littleO hγ
  have hx_mem := traj_mem_unitSquarePolytope hγ htraj
  let C₀ : ℝ := (1 : ℝ≥0) * Metric.diam unitSquarePolytope + ‖squareLowerBoundOp squareSol‖ + 1
  have hC₀ : 0 < C₀ := by positivity
  have hne (ε : ℝ) (hε : 0 < ε) :
      (tailAccuracySet (fwGap unitSquarePolytope squareLowerBoundOp) ε x).Nonempty ∧
      (tailAccuracySet (dualGap unitSquarePolytope squareLowerBoundOp) ε x).Nonempty := by
    obtain ⟨N, hN⟩ := exists_common_index_norm_sub_lt_generalFWTrajectory_of_unique
      isCompact_unitSquarePolytope convex_unitSquarePolytope isContDiffNear_squareLowerBoundOp
      isMonotoneOperatorOn_squareLowerBoundOp hγ viSolutionSet_squareLowerBoundOp (div_pos hε hC₀)
    have hV_le (k : ℕ) (hk : N ≤ k) : fwGap unitSquarePolytope squareLowerBoundOp (x k) ≤ ε :=
      ((fwGap_le_mul_norm_sub isCompact_unitSquarePolytope lipschitzOnWith_squareLowerBoundOp
        isVariationalInequalitySol_squareLowerBoundOp (hx_mem k)).trans (mul_le_mul
        (by dsimp only [C₀]; linarith) (hN x sv htraj.isGeneralFWTrajectory k hk).le
        (norm_nonneg _) hC₀.le)).trans_eq (mul_div_cancel₀ _ hC₀.ne')
    exact ⟨⟨N, mem_tailAccuracySet_iff.mpr hV_le⟩, ⟨N, mem_tailAccuracySet_iff.mpr fun k hk ↦
      (dualGap_le_fwGap isCompact_unitSquarePolytope unitSquarePolytope_nonempty
        isContDiffNear_squareLowerBoundOp.continuousOn isMonotoneOperatorOn_squareLowerBoundOp
        (hx_mem k)).trans (hV_le k hk)⟩⟩
  refine ⟨x, sv, htraj, hne, ?_, ?_⟩
  · simpa [div_one, Real.rpow_one] using not_tendsto_rpow_tailAccuracyCount_of_not_tendsto
      (fun ε hε ↦ (hne ε hε).1) zero_lt_one (fun k ↦ fwGap_nonneg isCompact_unitSquarePolytope _
        (hx_mem k)) (by simpa [Real.rpow_one] using hnot_V)
  · simpa [one_div] using not_tendsto_rpow_tailAccuracyCount_of_not_tendsto
      (fun ε hε ↦ (hne ε hε).2) zero_lt_two (fun k ↦ dualGap_nonneg isCompact_unitSquarePolytope
        isContDiffNear_squareLowerBoundOp.continuousOn (hx_mem k))
      (by simpa [Real.rpow_two] using hnot_G)

end OracleTailCounts

end Papers.arxiv_2610_17127
