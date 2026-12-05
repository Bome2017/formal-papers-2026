module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajiv Raman, Siddhartha Sarkar, Jatin
   Yadav, "Hitting Axis-Parallel Segments with Weighted Points", arXiv:2605.14499,
   https://arxiv.org/abs/2605.14499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Core Definitions and 1D Interval Stabbing Exactness

Formalizes the geometric hitting-set problem for axis-parallel segments, horizontal segments and
vertical lines, and its natural linear programming relaxation from Section 1 and Section 2 of
Rajiv Raman, Siddhartha Sarkar, and Jatin Yadav, "Hitting Axis-Parallel Segments with Weighted
Points" (`arXiv:2605.14499`), together with systematic shifted-lattice rounding on a line and
exactness of the one-dimensional interval stabbing relaxation.

## Main definitions

- `HorSeg`, `VertSeg`, `VertLine`: axis-parallel segments and vertical lines in `ℝ × ℝ`.
- `segSum`: sum of `x p` over points `p ∈ pts` satisfying a geometric predicate `P`.
- `AxisParallelInstance`, `HorSegVertLineInstance`: weighted finite instances in `ℝ × ℝ`.
- `AxisParallelInstance.IsHittingSet`, `AxisParallelInstance.optCost`,
  `AxisParallelInstance.IsLPFeasible`, `AxisParallelInstance.lpOpt`: hitting sets and the
  natural LP relaxation.
- `linePrefix`, `inShiftedLattice`, `lineSelect`: random-shift systematic rounding on a line.
- `Is1DHittingSet`, `opt1D`: exact one-dimensional interval stabbing.

## Main results

- `HorSeg.contains_iff_mem_segment`, `VertSeg.contains_iff_mem_segment`: equivalence with
  Euclidean `segment ℝ` in `ℝ × ℝ`.
- `AxisParallelInstance.exists_optHittingSet`, `AxisParallelInstance.exists_lpOpt`,
  `AxisParallelInstance.lpOpt_le_optCost`: attainment and relaxation bound `LP ≤ OPT`.
- `volume_inShiftedLattice`: marginal selection probability equals `x_i` on `[0, 1)`.
- `lineSelect_hits_interval`: every interval of LP mass at least `1` is hit deterministically.
- `opt1D_le_lp`, `opt1D_unweighted_le_floor_lp`: exact weighted and unweighted 1D LP bounds.
-/

public section

namespace Papers.arxiv_2605_14499

open scoped BigOperators
open MeasureTheory Set

/-! ### 1. Geometric Objects in the Plane -/

/-- A closed horizontal line segment `[xMin, xMax] × {y}` in the plane `ℝ × ℝ`. -/
@[ext]
structure HorSeg where
  /-- Common `y`-coordinate of the horizontal segment. -/
  y : ℝ
  /-- Left `x`-endpoint. -/
  xMin : ℝ
  /-- Right `x`-endpoint. -/
  xMax : ℝ
  /-- Ordering of the endpoints. -/
  hx : xMin ≤ xMax

/-- A closed vertical line segment `{x} × [yMin, yMax]` in the plane `ℝ × ℝ`. -/
@[ext]
structure VertSeg where
  /-- Common `x`-coordinate of the vertical segment. -/
  x : ℝ
  /-- Bottom `y`-endpoint. -/
  yMin : ℝ
  /-- Top `y`-endpoint. -/
  yMax : ℝ
  /-- Ordering of the endpoints. -/
  hy : yMin ≤ yMax

/-- A vertical line `{x} × ℝ` in the plane `ℝ × ℝ`. -/
@[ext]
structure VertLine where
  /-- Common `x`-coordinate of the vertical line. -/
  x : ℝ

/-- Membership of a point `p ∈ ℝ × ℝ` in a horizontal segment `s`. -/
@[expose] def HorSeg.contains (s : HorSeg) (p : ℝ × ℝ) : Prop :=
  p.2 = s.y ∧ s.xMin ≤ p.1 ∧ p.1 ≤ s.xMax

/-- Membership of a point `p ∈ ℝ × ℝ` in a vertical segment `s`. -/
@[expose] def VertSeg.contains (s : VertSeg) (p : ℝ × ℝ) : Prop :=
  p.1 = s.x ∧ s.yMin ≤ p.2 ∧ p.2 ≤ s.yMax

/-- Membership of a point `p ∈ ℝ × ℝ` in a vertical line `ℓ`. -/
@[expose] def VertLine.contains (ℓ : VertLine) (p : ℝ × ℝ) : Prop :=
  p.1 = ℓ.x

/-- `HorSeg.contains` agrees with membership in the Euclidean closed segment in `ℝ × ℝ`. -/
theorem HorSeg.contains_iff_mem_segment (s : HorSeg) (p : ℝ × ℝ) :
    s.contains p ↔ p ∈ segment ℝ (s.xMin, s.y) (s.xMax, s.y) := by
  constructor
  · rintro ⟨hy, hmin, hmax⟩
    rw [segment_eq_image]
    by_cases hlen : s.xMin = s.xMax
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;> linarith
    · have hpos : 0 < s.xMax - s.xMin := sub_pos.mpr (lt_of_le_of_ne s.hx hlen)
      refine ⟨(p.1 - s.xMin) / (s.xMax - s.xMin),
        ⟨div_nonneg (sub_nonneg.mpr hmin) hpos.le,
          (div_le_one hpos).mpr (sub_le_sub_right hmax s.xMin)⟩, ?_⟩
      ext
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        field_simp [hpos.ne']
        ring
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        linarith
  · intro hp
    rw [segment_eq_image] at hp
    obtain ⟨t, ⟨ht0, ht1⟩, hpeq⟩ := hp
    have hx_eq : p.1 = (1 - t) * s.xMin + t * s.xMax := by
      have := congrArg Prod.fst hpeq
      simpa [Prod.smul_mk, smul_eq_mul] using this.symm
    have hy_eq : p.2 = (1 - t) * s.y + t * s.y := by
      have := congrArg Prod.snd hpeq
      simpa [Prod.smul_mk, smul_eq_mul] using this.symm
    refine ⟨by linarith, ?_, ?_⟩
    · nlinarith [s.hx]
    · nlinarith [s.hx]

/-- `VertSeg.contains` agrees with membership in the Euclidean closed segment in `ℝ × ℝ`. -/
theorem VertSeg.contains_iff_mem_segment (s : VertSeg) (p : ℝ × ℝ) :
    s.contains p ↔ p ∈ segment ℝ (s.x, s.yMin) (s.x, s.yMax) := by
  constructor
  · rintro ⟨hx, hmin, hmax⟩
    rw [segment_eq_image]
    by_cases hlen : s.yMin = s.yMax
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;> linarith
    · have hpos : 0 < s.yMax - s.yMin := sub_pos.mpr (lt_of_le_of_ne s.hy hlen)
      refine ⟨(p.2 - s.yMin) / (s.yMax - s.yMin),
        ⟨div_nonneg (sub_nonneg.mpr hmin) hpos.le,
          (div_le_one hpos).mpr (sub_le_sub_right hmax s.yMin)⟩, ?_⟩
      ext
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        linarith
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        field_simp [hpos.ne']
        ring
  · intro hp
    rw [segment_eq_image] at hp
    obtain ⟨t, ⟨ht0, ht1⟩, hpeq⟩ := hp
    have hx_eq : p.1 = (1 - t) * s.x + t * s.x := by
      have := congrArg Prod.fst hpeq
      simpa [Prod.smul_mk, smul_eq_mul] using this.symm
    have hy_eq : p.2 = (1 - t) * s.yMin + t * s.yMax := by
      have := congrArg Prod.snd hpeq
      simpa [Prod.smul_mk, smul_eq_mul] using this.symm
    refine ⟨by linarith, ?_, ?_⟩
    · nlinarith [s.hy]
    · nlinarith [s.hy]

/-- Geometric intersection of a horizontal segment and a vertical segment in `ℝ × ℝ`. -/
@[expose] def HorSeg.intersectsVert (h : HorSeg) (v : VertSeg) : Prop :=
  h.xMin ≤ v.x ∧ v.x ≤ h.xMax ∧ v.yMin ≤ h.y ∧ h.y ≤ v.yMax

/-- Two axis-parallel segments intersect geometrically iff they share a common point in `ℝ × ℝ`. -/
theorem HorSeg.intersectsVert_iff (h : HorSeg) (v : VertSeg) :
    h.intersectsVert v ↔ ∃ p : ℝ × ℝ, h.contains p ∧ v.contains p := by
  constructor
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    exact ⟨(v.x, h.y), ⟨rfl, hx1, hx2⟩, ⟨rfl, hy1, hy2⟩⟩
  · rintro ⟨p, ⟨hpy, hpx1, hpx2⟩, ⟨vpx, vpy1, vpy2⟩⟩
    exact ⟨vpx ▸ hpx1, vpx ▸ hpx2, hpy ▸ vpy1, hpy ▸ vpy2⟩

/-- Classical sum of `x p` over all `p ∈ pts` satisfying a predicate `P`. -/
noncomputable def segSum (pts : Finset (ℝ × ℝ)) (P : (ℝ × ℝ) → Prop) (x : (ℝ × ℝ) → ℝ) : ℝ :=
  by classical exact ∑ p ∈ pts with P p, x p

/-- Rewriting `segSum` using any `DecidablePred P` instance. -/
theorem segSum_eq_sum_filter (pts : Finset (ℝ × ℝ)) (P : (ℝ × ℝ) → Prop) [DecidablePred P]
    (x : (ℝ × ℝ) → ℝ) :
    segSum pts P x = ∑ p ∈ pts with P p, x p := by
  classical
  unfold segSum
  congr 1
  ext p
  simp

/-- Rewriting `segSum` as a sum over `pts` with an `if`. -/
theorem segSum_eq_sum_ite (pts : Finset (ℝ × ℝ)) (P : (ℝ × ℝ) → Prop) [DecidablePred P]
    (x : (ℝ × ℝ) → ℝ) :
    segSum pts P x = ∑ p ∈ pts, if P p then x p else 0 := by
  rw [segSum_eq_sum_filter, Finset.sum_filter]

/-! ### 2. Axis-Parallel Hitting-Set Instances and Natural LP Relaxation -/

/-- A weighted instance of the Geometric Hitting Set problem for axis-parallel segments
(`main.tex`, Section 1 & Section 2). -/
structure AxisParallelInstance where
  /-- Finite candidate point set `P ⊆ ℝ × ℝ`. -/
  points : Finset (ℝ × ℝ)
  /-- Nonnegative weight function `w : ℝ × ℝ → ℝ`. -/
  weight : (ℝ × ℝ) → ℝ
  /-- Nonnegativity of weights on candidate points. -/
  weight_nonneg : ∀ p ∈ points, 0 ≤ weight p
  /-- Finite family `ℋ` of horizontal segments. -/
  horSegs : Finset HorSeg
  /-- Finite family `𝒱` of vertical segments. -/
  vertSegs : Finset VertSeg
  /-- Every horizontal segment contains at least one candidate point. -/
  hor_nonempty : ∀ s ∈ horSegs, ∃ p ∈ points, s.contains p
  /-- Every vertical segment contains at least one candidate point. -/
  vert_nonempty : ∀ s ∈ vertSegs, ∃ p ∈ points, s.contains p

namespace AxisParallelInstance

/-- A subset `Q ⊆ P` is a hitting set if it hits every horizontal and vertical segment. -/
def IsHittingSet (inst : AxisParallelInstance) (Q : Finset (ℝ × ℝ)) : Prop :=
  Q ⊆ inst.points ∧
    (∀ s ∈ inst.horSegs, ∃ p ∈ Q, s.contains p) ∧
    (∀ s ∈ inst.vertSegs, ∃ p ∈ Q, s.contains p)

/-- The total weight of a finite point set `Q`. -/
def setWeight (inst : AxisParallelInstance) (Q : Finset (ℝ × ℝ)) : ℝ :=
  ∑ p ∈ Q, inst.weight p

/-- Characterization of `AxisParallelInstance.IsHittingSet`. -/
theorem isHittingSet_iff (inst : AxisParallelInstance) (Q : Finset (ℝ × ℝ)) :
    inst.IsHittingSet Q ↔
      Q ⊆ inst.points ∧
        (∀ s ∈ inst.horSegs, ∃ p ∈ Q, s.contains p) ∧
        (∀ s ∈ inst.vertSegs, ∃ p ∈ Q, s.contains p) := Iff.rfl

/-- Evaluation of `AxisParallelInstance.setWeight` as a finite sum. -/
theorem setWeight_eq (inst : AxisParallelInstance) (Q : Finset (ℝ × ℝ)) :
    inst.setWeight Q = ∑ p ∈ Q, inst.weight p := by
  rfl

/-- Monotonicity of `setWeight` under subset inclusion on candidate points. -/
theorem setWeight_mono (inst : AxisParallelInstance) {Q₁ Q₂ : Finset (ℝ × ℝ)}
    (hsub : Q₁ ⊆ Q₂) (hQ₂ : Q₂ ⊆ inst.points) :
    inst.setWeight Q₁ ≤ inst.setWeight Q₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => inst.weight_nonneg p (hQ₂ hp)

/-- Nonnegativity of `setWeight` on subsets of candidate points. -/
theorem setWeight_nonneg (inst : AxisParallelInstance) {Q : Finset (ℝ × ℝ)}
    (hQ : Q ⊆ inst.points) : 0 ≤ inst.setWeight Q :=
  Finset.sum_nonneg fun p hp => inst.weight_nonneg p (hQ hp)

/-- Subadditivity of `setWeight` over unions of candidate point subsets. -/
theorem setWeight_union_le (inst : AxisParallelInstance) {Q₁ Q₂ : Finset (ℝ × ℝ)}
    (h₁ : Q₁ ⊆ inst.points) :
    inst.setWeight (Q₁ ∪ Q₂) ≤ inst.setWeight Q₁ + inst.setWeight Q₂ := by
  classical
  have h := Finset.sum_union_inter (s₁ := Q₁) (s₂ := Q₂) (f := inst.weight)
  have hinter : 0 ≤ ∑ p ∈ Q₁ ∩ Q₂, inst.weight p :=
    Finset.sum_nonneg fun p hp => inst.weight_nonneg p (h₁ (Finset.mem_of_mem_inter_left hp))
  simp only [setWeight_eq]
  linarith

/-- The full candidate point set `P` is always a hitting set. -/
theorem isHittingSet_points (inst : AxisParallelInstance) :
    inst.IsHittingSet inst.points :=
  ⟨Finset.Subset.refl _, inst.hor_nonempty, inst.vert_nonempty⟩

/-- Optimal integral hitting-set weight `OPT`. -/
noncomputable def optCost (inst : AxisParallelInstance) : ℝ :=
  sInf (inst.setWeight '' {Q : Finset (ℝ × ℝ) | inst.IsHittingSet Q})

/-- Attainment of `OPT`: there exists a hitting set achieving `optCost`. -/
theorem exists_optHittingSet (inst : AxisParallelInstance) :
    ∃ Q : Finset (ℝ × ℝ), inst.IsHittingSet Q ∧ inst.setWeight Q = inst.optCost := by
  classical
  let S : Finset (Finset (ℝ × ℝ)) := inst.points.powerset.filter (fun Q => inst.IsHittingSet Q)
  have hSne : S.Nonempty := ⟨inst.points, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), inst.isHittingSet_points⟩⟩
  obtain ⟨Q₀, hQ₀S, hmin⟩ := S.exists_min_image inst.setWeight hSne
  have hQ₀ : inst.IsHittingSet Q₀ := (Finset.mem_filter.mp hQ₀S).2
  refine ⟨Q₀, hQ₀, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨inst.setWeight Q₀, Q₀, hQ₀, rfl⟩ ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact hmin Q (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ.1, hQ⟩)
  · exact csInf_le ⟨0, by
      rintro _ ⟨Q, hQ, rfl⟩
      exact Finset.sum_nonneg fun p hp => inst.weight_nonneg p (hQ.1 hp)⟩ ⟨Q₀, hQ₀, rfl⟩

/-- Every hitting set has weight at least `optCost`. -/
theorem optCost_le_of_isHittingSet (inst : AxisParallelInstance) {Q : Finset (ℝ × ℝ)}
    (hQ : inst.IsHittingSet Q) : inst.optCost ≤ inst.setWeight Q := by
  refine csInf_le ⟨0, ?_⟩ ⟨Q, hQ, rfl⟩
  rintro _ ⟨R, hR, rfl⟩
  exact Finset.sum_nonneg fun p hp => inst.weight_nonneg p (hR.1 hp)

/-- `optCost` is nonnegative. -/
theorem optCost_nonneg (inst : AxisParallelInstance) : 0 ≤ inst.optCost := by
  obtain ⟨Q, hQ, hval⟩ := inst.exists_optHittingSet
  rw [← hval]
  exact Finset.sum_nonneg fun p hp => inst.weight_nonneg p (hQ.1 hp)

/-- Feasibility for the natural LP relaxation (`main.tex`, Section 2). -/
def IsLPFeasible (inst : AxisParallelInstance) (x : (ℝ × ℝ) → ℝ) : Prop :=
  (∀ p ∈ inst.points, 0 ≤ x p ∧ x p ≤ 1) ∧
    (∀ s ∈ inst.horSegs, 1 ≤ segSum inst.points s.contains x) ∧
    (∀ s ∈ inst.vertSegs, 1 ≤ segSum inst.points s.contains x)

/-- Objective value `∑_{p ∈ P} w(p) x_p` of a fractional assignment `x`. -/
def lpValue (inst : AxisParallelInstance) (x : (ℝ × ℝ) → ℝ) : ℝ :=
  ∑ p ∈ inst.points, inst.weight p * x p

/-- Characterization of `AxisParallelInstance.IsLPFeasible`. -/
theorem isLPFeasible_iff (inst : AxisParallelInstance) (x : (ℝ × ℝ) → ℝ) :
    inst.IsLPFeasible x ↔
      (∀ p ∈ inst.points, 0 ≤ x p ∧ x p ≤ 1) ∧
        (∀ s ∈ inst.horSegs, 1 ≤ segSum inst.points s.contains x) ∧
        (∀ s ∈ inst.vertSegs, 1 ≤ segSum inst.points s.contains x) := Iff.rfl

/-- Evaluation of `AxisParallelInstance.lpValue` as a finite sum. -/
theorem lpValue_eq (inst : AxisParallelInstance) (x : (ℝ × ℝ) → ℝ) :
    inst.lpValue x = ∑ p ∈ inst.points, inst.weight p * x p := by
  rfl

/-- The indicator function of any hitting set is LP-feasible with value equal to `setWeight`. -/
theorem isLPFeasible_indicator (inst : AxisParallelInstance) {Q : Finset (ℝ × ℝ)}
    (hQ : inst.IsHittingSet Q) :
    inst.IsLPFeasible (fun p => if p ∈ Q then 1 else 0) := by
  classical
  refine ⟨fun p _ => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [segSum_eq_sum_filter]
    obtain ⟨p₀, hp₀Q, hp₀s⟩ := hQ.2.1 s hs
    have hmem : p₀ ∈ inst.points.filter (fun p => s.contains p) :=
      Finset.mem_filter.mpr ⟨hQ.1 hp₀Q, hp₀s⟩
    calc (1 : ℝ) = if p₀ ∈ Q then 1 else 0 := by simp [hp₀Q]
      _ ≤ ∑ p ∈ inst.points.filter (fun p => s.contains p), if p ∈ Q then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun p => if p ∈ Q then (1 : ℝ) else 0)
          (fun p _ => by split_ifs <;> norm_num) hmem
  · rw [segSum_eq_sum_filter]
    obtain ⟨p₀, hp₀Q, hp₀s⟩ := hQ.2.2 s hs
    have hmem : p₀ ∈ inst.points.filter (fun p => s.contains p) :=
      Finset.mem_filter.mpr ⟨hQ.1 hp₀Q, hp₀s⟩
    calc (1 : ℝ) = if p₀ ∈ Q then 1 else 0 := by simp [hp₀Q]
      _ ≤ ∑ p ∈ inst.points.filter (fun p => s.contains p), if p ∈ Q then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun p => if p ∈ Q then (1 : ℝ) else 0)
          (fun p _ => by split_ifs <;> norm_num) hmem

/-- `lpValue` of a hitting-set indicator equals `setWeight`. -/
theorem lpValue_indicator (inst : AxisParallelInstance) {Q : Finset (ℝ × ℝ)}
    (hQ : Q ⊆ inst.points) :
    inst.lpValue (fun p => if p ∈ Q then 1 else 0) = inst.setWeight Q := by
  classical
  simp only [lpValue, setWeight, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hQ]

/-- Optimal value `LP` of the natural LP relaxation. -/
noncomputable def lpOpt (inst : AxisParallelInstance) : ℝ :=
  sInf (inst.lpValue '' {x : (ℝ × ℝ) → ℝ | inst.IsLPFeasible x})

/-- Helper proving continuity of a finite linear combination on `α → ℝ`. -/
private theorem continuous_finset_sum_pi {α : Type*} [Fintype α] (c : α → ℝ) :
    Continuous (fun y : α → ℝ => ∑ p : α, c p * y p) := by
  fun_prop

/-- The LP optimum is attained by a feasible LP solution (by compactness of `[0, 1]^P`). -/
theorem exists_lpOpt (inst : AxisParallelInstance) :
    ∃ x : (ℝ × ℝ) → ℝ, inst.IsLPFeasible x ∧ inst.lpValue x = inst.lpOpt := by
  classical
  let K : Set (inst.points → ℝ) :=
    (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) ∩
      (⋂ s ∈ inst.horSegs,
        {y : inst.points → ℝ |
          1 ≤ ∑ p : inst.points, (if s.contains p.1 then (1 : ℝ) else 0) * y p}) ∩
      (⋂ s ∈ inst.vertSegs,
        {y : inst.points → ℝ |
          1 ≤ ∑ p : inst.points, (if s.contains p.1 then (1 : ℝ) else 0) * y p})
  have hK_compact : IsCompact K := by
    have hcube : IsCompact (Set.pi Set.univ fun _ : inst.points => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hclosedH : IsClosed (⋂ s ∈ inst.horSegs,
        {y : inst.points → ℝ |
          1 ≤ ∑ p : inst.points, (if s.contains p.1 then (1 : ℝ) else 0) * y p}) :=
      isClosed_biInter fun s _ => isClosed_le continuous_const
        (continuous_finset_sum_pi fun p : inst.points => if s.contains p.1 then (1 : ℝ) else 0)
    have hclosedV : IsClosed (⋂ s ∈ inst.vertSegs,
        {y : inst.points → ℝ |
          1 ≤ ∑ p : inst.points, (if s.contains p.1 then (1 : ℝ) else 0) * y p}) :=
      isClosed_biInter fun s _ => isClosed_le continuous_const
        (continuous_finset_sum_pi fun p : inst.points => if s.contains p.1 then (1 : ℝ) else 0)
    exact (hcube.inter_right hclosedH).inter_right hclosedV
  have hK_ne : K.Nonempty := by
    refine ⟨fun _ => 1, ⟨⟨fun _ _ => ⟨zero_le_one, le_rfl⟩, ?_⟩, ?_⟩⟩
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq, mul_one]
      intro s hs
      obtain ⟨p₀, hp₀P, hp₀s⟩ := inst.hor_nonempty s hs
      calc (1 : ℝ) = if s.contains p₀ then 1 else 0 := by simp [hp₀s]
        _ ≤ ∑ p : inst.points, if s.contains p.1 then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun p : inst.points => if s.contains p.1 then (1 : ℝ) else 0)
            (fun p _ => by split_ifs <;> norm_num)
            (Finset.mem_univ (⟨p₀, hp₀P⟩ : inst.points))
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq, mul_one]
      intro s hs
      obtain ⟨p₀, hp₀P, hp₀s⟩ := inst.vert_nonempty s hs
      calc (1 : ℝ) = if s.contains p₀ then 1 else 0 := by simp [hp₀s]
        _ ≤ ∑ p : inst.points, if s.contains p.1 then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun p : inst.points => if s.contains p.1 then (1 : ℝ) else 0)
            (fun p _ => by split_ifs <;> norm_num)
            (Finset.mem_univ (⟨p₀, hp₀P⟩ : inst.points))
  let obj : (inst.points → ℝ) → ℝ := fun y => ∑ p : inst.points, inst.weight p.1 * y p
  have hobj_cont : ContinuousOn obj K := (continuous_finset_sum_pi fun p : inst.points =>
    inst.weight p.1).continuousOn
  obtain ⟨y₀, hy₀K, hy₀min⟩ := hK_compact.exists_isMinOn hK_ne hobj_cont
  let x₀ : (ℝ × ℝ) → ℝ := fun p => if hp : p ∈ inst.points then y₀ ⟨p, hp⟩ else 0
  have hseg_eq (P : (ℝ × ℝ) → Prop) (y : inst.points → ℝ) :
      segSum inst.points P (fun p => if hp : p ∈ inst.points then y ⟨p, hp⟩ else 0) =
        ∑ p : inst.points, (if P p.1 then (1 : ℝ) else 0) * y p := by
    rw [segSum_eq_sum_ite, ← Finset.sum_attach inst.points]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [p.2, ↓reduceDIte]
    split_ifs <;> ring
  have hx₀_feas : inst.IsLPFeasible x₀ := by
    refine ⟨fun p hp => ?_, fun s hs => ?_, fun s hs => ?_⟩
    · simpa [x₀, hp] using hy₀K.1.1 ⟨p, hp⟩ (Set.mem_univ _)
    · have := Set.mem_iInter₂.mp hy₀K.1.2 s hs
      simpa [x₀, hseg_eq] using this
    · have := Set.mem_iInter₂.mp hy₀K.2 s hs
      simpa [x₀, hseg_eq] using this
  have hx₀_val : inst.lpValue x₀ = obj y₀ := by
    rw [lpValue, ← Finset.sum_attach inst.points]
    refine Finset.sum_congr rfl fun p _ => by simp [x₀, p.2]
  have hbdd : BddBelow (inst.lpValue '' {x | inst.IsLPFeasible x}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.sum_nonneg fun p hp => mul_nonneg (inst.weight_nonneg p hp) (hx.1 p hp).1
  refine ⟨x₀, hx₀_feas, le_antisymm ?_ (csInf_le hbdd ⟨x₀, hx₀_feas, rfl⟩)⟩
  refine le_csInf ⟨inst.lpValue x₀, x₀, hx₀_feas, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  let y : inst.points → ℝ := fun p => x p.1
  have hyK : y ∈ K := by
    refine ⟨⟨fun p _ => hx.1 p.1 p.2, ?_⟩, ?_⟩
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro s hs
      have h := hx.2.1 s hs
      rw [segSum_eq_sum_ite, ← Finset.sum_attach inst.points] at h
      refine h.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
      simp only [y]; split_ifs <;> ring
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro s hs
      have h := hx.2.2 s hs
      rw [segSum_eq_sum_ite, ← Finset.sum_attach inst.points] at h
      refine h.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
      simp only [y]; split_ifs <;> ring
  have hval : inst.lpValue x = obj y := by
    rw [lpValue, ← Finset.sum_attach inst.points]
    rfl
  rw [hx₀_val, hval]
  exact hy₀min hyK

/-- `lpOpt` is at most the value of any LP-feasible solution. -/
theorem lpOpt_le_of_isLPFeasible (inst : AxisParallelInstance) {x : (ℝ × ℝ) → ℝ}
    (hx : inst.IsLPFeasible x) : inst.lpOpt ≤ inst.lpValue x := by
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact Finset.sum_nonneg fun p hp => mul_nonneg (inst.weight_nonneg p hp) (hy.1 p hp).1

/-- Relaxation inequality `LP ≤ OPT` (`main.tex`, line 329). -/
theorem lpOpt_le_optCost (inst : AxisParallelInstance) : inst.lpOpt ≤ inst.optCost := by
  obtain ⟨Q, hQ, hQval⟩ := inst.exists_optHittingSet
  rw [← hQval, ← inst.lpValue_indicator hQ.1]
  exact inst.lpOpt_le_of_isLPFeasible (inst.isLPFeasible_indicator hQ)

/-- `lpOpt` is nonnegative. -/
theorem lpOpt_nonneg (inst : AxisParallelInstance) : 0 ≤ inst.lpOpt := by
  obtain ⟨x, hx, hval⟩ := inst.exists_lpOpt
  rw [← hval]
  exact Finset.sum_nonneg fun p hp => mul_nonneg (inst.weight_nonneg p hp) (hx.1 p hp).1

end AxisParallelInstance

/-! ### 3. Horizontal Segments and Vertical Lines Instances -/

/-- A weighted instance of the Hitting Set problem for horizontal segments and vertical lines
(`main.tex`, Theorem `thm:line` and Section 2.3). -/
structure HorSegVertLineInstance where
  /-- Finite candidate point set `P ⊆ ℝ × ℝ`. -/
  points : Finset (ℝ × ℝ)
  /-- Nonnegative weight function `w : ℝ × ℝ → ℝ`. -/
  weight : (ℝ × ℝ) → ℝ
  /-- Nonnegativity of weights on candidate points. -/
  weight_nonneg : ∀ p ∈ points, 0 ≤ weight p
  /-- Finite family `ℋ` of horizontal segments. -/
  horSegs : Finset HorSeg
  /-- Finite family `𝒱` of vertical lines. -/
  vertLines : Finset VertLine
  /-- Every horizontal segment contains at least one candidate point. -/
  hor_nonempty : ∀ s ∈ horSegs, ∃ p ∈ points, s.contains p
  /-- Every vertical line contains at least one candidate point. -/
  vert_nonempty : ∀ ℓ ∈ vertLines, ∃ p ∈ points, ℓ.contains p

namespace HorSegVertLineInstance

/-- A subset `Q ⊆ P` is a hitting set if it hits every horizontal segment and vertical line. -/
def IsHittingSet (inst : HorSegVertLineInstance) (Q : Finset (ℝ × ℝ)) : Prop :=
  Q ⊆ inst.points ∧
    (∀ s ∈ inst.horSegs, ∃ p ∈ Q, s.contains p) ∧
    (∀ ℓ ∈ inst.vertLines, ∃ p ∈ Q, ℓ.contains p)

/-- Total weight of a point subset `Q`. -/
def setWeight (inst : HorSegVertLineInstance) (Q : Finset (ℝ × ℝ)) : ℝ :=
  ∑ p ∈ Q, inst.weight p

/-- Characterization of `HorSegVertLineInstance.IsHittingSet`. -/
theorem isHittingSet_iff (inst : HorSegVertLineInstance) (Q : Finset (ℝ × ℝ)) :
    inst.IsHittingSet Q ↔
      Q ⊆ inst.points ∧
        (∀ s ∈ inst.horSegs, ∃ p ∈ Q, s.contains p) ∧
        (∀ ℓ ∈ inst.vertLines, ∃ p ∈ Q, ℓ.contains p) := Iff.rfl

/-- Evaluation of `HorSegVertLineInstance.setWeight` as a finite sum. -/
theorem setWeight_eq (inst : HorSegVertLineInstance) (Q : Finset (ℝ × ℝ)) :
    inst.setWeight Q = ∑ p ∈ Q, inst.weight p := by
  rfl

/-- The full point set `P` is a hitting set. -/
theorem isHittingSet_points (inst : HorSegVertLineInstance) :
    inst.IsHittingSet inst.points :=
  ⟨Finset.Subset.refl _, inst.hor_nonempty, inst.vert_nonempty⟩

/-- Optimal integral hitting-set weight `OPT`. -/
noncomputable def optCost (inst : HorSegVertLineInstance) : ℝ :=
  sInf (inst.setWeight '' {Q : Finset (ℝ × ℝ) | inst.IsHittingSet Q})

/-- Attainment of `optCost`. -/
theorem exists_optHittingSet (inst : HorSegVertLineInstance) :
    ∃ Q : Finset (ℝ × ℝ), inst.IsHittingSet Q ∧ inst.setWeight Q = inst.optCost := by
  classical
  let S : Finset (Finset (ℝ × ℝ)) := inst.points.powerset.filter (fun Q => inst.IsHittingSet Q)
  have hSne : S.Nonempty := ⟨inst.points, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), inst.isHittingSet_points⟩⟩
  obtain ⟨Q₀, hQ₀S, hmin⟩ := S.exists_min_image inst.setWeight hSne
  have hQ₀ : inst.IsHittingSet Q₀ := (Finset.mem_filter.mp hQ₀S).2
  refine ⟨Q₀, hQ₀, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨inst.setWeight Q₀, Q₀, hQ₀, rfl⟩ ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact hmin Q (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ.1, hQ⟩)
  · exact csInf_le ⟨0, by
      rintro _ ⟨Q, hQ, rfl⟩
      exact Finset.sum_nonneg fun p hp => inst.weight_nonneg p (hQ.1 hp)⟩ ⟨Q₀, hQ₀, rfl⟩

/-- Feasibility for the natural LP relaxation on horizontal segments and vertical lines. -/
def IsLPFeasible (inst : HorSegVertLineInstance) (x : (ℝ × ℝ) → ℝ) : Prop :=
  (∀ p ∈ inst.points, 0 ≤ x p ∧ x p ≤ 1) ∧
    (∀ s ∈ inst.horSegs, 1 ≤ segSum inst.points s.contains x) ∧
    (∀ ℓ ∈ inst.vertLines, 1 ≤ segSum inst.points ℓ.contains x)

/-- Objective value `∑_{p ∈ P} w(p) x_p`. -/
def lpValue (inst : HorSegVertLineInstance) (x : (ℝ × ℝ) → ℝ) : ℝ :=
  ∑ p ∈ inst.points, inst.weight p * x p

/-- Characterization of `HorSegVertLineInstance.IsLPFeasible`. -/
theorem isLPFeasible_iff (inst : HorSegVertLineInstance) (x : (ℝ × ℝ) → ℝ) :
    inst.IsLPFeasible x ↔
      (∀ p ∈ inst.points, 0 ≤ x p ∧ x p ≤ 1) ∧
        (∀ s ∈ inst.horSegs, 1 ≤ segSum inst.points s.contains x) ∧
        (∀ ℓ ∈ inst.vertLines, 1 ≤ segSum inst.points ℓ.contains x) := Iff.rfl

/-- Evaluation of `HorSegVertLineInstance.lpValue` as a finite sum. -/
theorem lpValue_eq (inst : HorSegVertLineInstance) (x : (ℝ × ℝ) → ℝ) :
    inst.lpValue x = ∑ p ∈ inst.points, inst.weight p * x p := by
  rfl

/-- The indicator of any hitting set is LP-feasible. -/
theorem isLPFeasible_indicator (inst : HorSegVertLineInstance) {Q : Finset (ℝ × ℝ)}
    (hQ : inst.IsHittingSet Q) :
    inst.IsLPFeasible (fun p => if p ∈ Q then 1 else 0) := by
  classical
  refine ⟨fun p _ => ?_, fun s hs => ?_, fun ℓ hℓ => ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [segSum_eq_sum_filter]
    obtain ⟨p₀, hp₀Q, hp₀s⟩ := hQ.2.1 s hs
    have hmem : p₀ ∈ inst.points.filter (fun p => s.contains p) :=
      Finset.mem_filter.mpr ⟨hQ.1 hp₀Q, hp₀s⟩
    calc (1 : ℝ) = if p₀ ∈ Q then 1 else 0 := by simp [hp₀Q]
      _ ≤ ∑ p ∈ inst.points.filter (fun p => s.contains p), if p ∈ Q then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun p => if p ∈ Q then (1 : ℝ) else 0)
          (fun p _ => by split_ifs <;> norm_num) hmem
  · rw [segSum_eq_sum_filter]
    obtain ⟨p₀, hp₀Q, hp₀ℓ⟩ := hQ.2.2 ℓ hℓ
    have hmem : p₀ ∈ inst.points.filter (fun p => ℓ.contains p) :=
      Finset.mem_filter.mpr ⟨hQ.1 hp₀Q, hp₀ℓ⟩
    calc (1 : ℝ) = if p₀ ∈ Q then 1 else 0 := by simp [hp₀Q]
      _ ≤ ∑ p ∈ inst.points.filter (fun p => ℓ.contains p), if p ∈ Q then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun p => if p ∈ Q then (1 : ℝ) else 0)
          (fun p _ => by split_ifs <;> norm_num) hmem

/-- `lpValue` of a hitting-set indicator equals `setWeight`. -/
theorem lpValue_indicator (inst : HorSegVertLineInstance) {Q : Finset (ℝ × ℝ)}
    (hQ : Q ⊆ inst.points) :
    inst.lpValue (fun p => if p ∈ Q then 1 else 0) = inst.setWeight Q := by
  classical
  simp only [lpValue, setWeight, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hQ]

/-- Optimal value `LP` of the natural LP relaxation. -/
noncomputable def lpOpt (inst : HorSegVertLineInstance) : ℝ :=
  sInf (inst.lpValue '' {x : (ℝ × ℝ) → ℝ | inst.IsLPFeasible x})

/-- The LP optimum is attained on `HorSegVertLineInstance`. -/
theorem exists_lpOpt (inst : HorSegVertLineInstance) :
    ∃ x : (ℝ × ℝ) → ℝ, inst.IsLPFeasible x ∧ inst.lpValue x = inst.lpOpt := by
  classical
  let K : Set (inst.points → ℝ) :=
    (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) ∩
      (⋂ s ∈ inst.horSegs,
        {y : inst.points → ℝ |
          1 ≤ ∑ p : inst.points, (if s.contains p.1 then (1 : ℝ) else 0) * y p}) ∩
      (⋂ ℓ ∈ inst.vertLines,
        {y : inst.points → ℝ |
          1 ≤ ∑ p : inst.points, (if ℓ.contains p.1 then (1 : ℝ) else 0) * y p})
  have hK_compact : IsCompact K := by
    have hcube : IsCompact (Set.pi Set.univ fun _ : inst.points => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hclosedH : IsClosed (⋂ s ∈ inst.horSegs,
        {y : inst.points → ℝ |
          1 ≤ ∑ p : inst.points, (if s.contains p.1 then (1 : ℝ) else 0) * y p}) :=
      isClosed_biInter fun s _ => isClosed_le continuous_const
        (by fun_prop)
    have hclosedV : IsClosed (⋂ ℓ ∈ inst.vertLines,
        {y : inst.points → ℝ |
          1 ≤ ∑ p : inst.points, (if ℓ.contains p.1 then (1 : ℝ) else 0) * y p}) :=
      isClosed_biInter fun ℓ _ => isClosed_le continuous_const
        (by fun_prop)
    exact (hcube.inter_right hclosedH).inter_right hclosedV
  have hK_ne : K.Nonempty := by
    refine ⟨fun _ => 1, ⟨⟨fun _ _ => ⟨zero_le_one, le_rfl⟩, ?_⟩, ?_⟩⟩
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq, mul_one]
      intro s hs
      obtain ⟨p₀, hp₀P, hp₀s⟩ := inst.hor_nonempty s hs
      calc (1 : ℝ) = if s.contains p₀ then 1 else 0 := by simp [hp₀s]
        _ ≤ ∑ p : inst.points, if s.contains p.1 then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun p : inst.points => if s.contains p.1 then (1 : ℝ) else 0)
            (fun p _ => by split_ifs <;> norm_num)
            (Finset.mem_univ (⟨p₀, hp₀P⟩ : inst.points))
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq, mul_one]
      intro ℓ hℓ
      obtain ⟨p₀, hp₀P, hp₀ℓ⟩ := inst.vert_nonempty ℓ hℓ
      calc (1 : ℝ) = if ℓ.contains p₀ then 1 else 0 := by simp [hp₀ℓ]
        _ ≤ ∑ p : inst.points, if ℓ.contains p.1 then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun p : inst.points => if ℓ.contains p.1 then (1 : ℝ) else 0)
            (fun p _ => by split_ifs <;> norm_num)
            (Finset.mem_univ (⟨p₀, hp₀P⟩ : inst.points))
  let obj : (inst.points → ℝ) → ℝ := fun y => ∑ p : inst.points, inst.weight p.1 * y p
  have hobj_cont : ContinuousOn obj K := Continuous.continuousOn (by fun_prop)
  obtain ⟨y₀, hy₀K, hy₀min⟩ := hK_compact.exists_isMinOn hK_ne hobj_cont
  let x₀ : (ℝ × ℝ) → ℝ := fun p => if hp : p ∈ inst.points then y₀ ⟨p, hp⟩ else 0
  have hseg_eq (P : (ℝ × ℝ) → Prop) (y : inst.points → ℝ) :
      segSum inst.points P (fun p => if hp : p ∈ inst.points then y ⟨p, hp⟩ else 0) =
        ∑ p : inst.points, (if P p.1 then (1 : ℝ) else 0) * y p := by
    rw [segSum_eq_sum_ite, ← Finset.sum_attach inst.points]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [p.2, ↓reduceDIte]
    split_ifs <;> ring
  have hx₀_feas : inst.IsLPFeasible x₀ := by
    refine ⟨fun p hp => ?_, fun s hs => ?_, fun ℓ hℓ => ?_⟩
    · simpa [x₀, hp] using hy₀K.1.1 ⟨p, hp⟩ (Set.mem_univ _)
    · have := Set.mem_iInter₂.mp hy₀K.1.2 s hs
      simpa [x₀, hseg_eq] using this
    · have := Set.mem_iInter₂.mp hy₀K.2 ℓ hℓ
      simpa [x₀, hseg_eq] using this
  have hx₀_val : inst.lpValue x₀ = obj y₀ := by
    rw [lpValue, ← Finset.sum_attach inst.points]
    refine Finset.sum_congr rfl fun p _ => by simp [x₀, p.2]
  have hbdd : BddBelow (inst.lpValue '' {x | inst.IsLPFeasible x}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.sum_nonneg fun p hp => mul_nonneg (inst.weight_nonneg p hp) (hx.1 p hp).1
  refine ⟨x₀, hx₀_feas, le_antisymm ?_ (csInf_le hbdd ⟨x₀, hx₀_feas, rfl⟩)⟩
  refine le_csInf ⟨inst.lpValue x₀, x₀, hx₀_feas, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  let y : inst.points → ℝ := fun p => x p.1
  have hyK : y ∈ K := by
    refine ⟨⟨fun p _ => hx.1 p.1 p.2, ?_⟩, ?_⟩
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro s hs
      have h := hx.2.1 s hs
      rw [segSum_eq_sum_ite, ← Finset.sum_attach inst.points] at h
      refine h.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
      simp only [y]; split_ifs <;> ring
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro ℓ hℓ
      have h := hx.2.2 ℓ hℓ
      rw [segSum_eq_sum_ite, ← Finset.sum_attach inst.points] at h
      refine h.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
      simp only [y]; split_ifs <;> ring
  have hval : inst.lpValue x = obj y := by
    rw [lpValue, ← Finset.sum_attach inst.points]
    rfl
  rw [hx₀_val, hval]
  exact hy₀min hyK

/-- `lpOpt ≤ optCost` for horizontal segments and vertical lines. -/
theorem lpOpt_le_optCost (inst : HorSegVertLineInstance) : inst.lpOpt ≤ inst.optCost := by
  obtain ⟨Q, hQ, hQval⟩ := inst.exists_optHittingSet
  rw [← hQval, ← inst.lpValue_indicator hQ.1]
  refine csInf_le ⟨0, ?_⟩ ⟨_, inst.isLPFeasible_indicator hQ, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact Finset.sum_nonneg fun p hp => mul_nonneg (inst.weight_nonneg p hp) (hy.1 p hp).1

end HorSegVertLineInstance

/-! ### 4. Systematic Shifted-Lattice Rounding and 1D Interval Stabbing Exactness -/

/-- Prefix sum `a_i = ∑_{j < i} x_j` for a sequence `x : Fin m → ℝ`. -/
def linePrefix {m : ℕ} (x : Fin m → ℝ) (i : ℕ) : ℝ :=
  ∑ j : Fin m with j.val < i, x j

@[simp]
theorem linePrefix_zero {m : ℕ} (x : Fin m → ℝ) : linePrefix x 0 = 0 := by
  simp [linePrefix]

theorem linePrefix_succ {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    linePrefix x (i.val + 1) = linePrefix x i.val + x i := by
  unfold linePrefix
  have hset : (Finset.univ.filter fun j : Fin m => j.val < i.val + 1) =
      insert i (Finset.univ.filter fun j : Fin m => j.val < i.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | hlt)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt hlt
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin m => j.val < i.val) := by
    simp
  rw [hset, Finset.sum_insert hnotmem, add_comm]

theorem linePrefix_mono {m : ℕ} {x : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j) {i₁ i₂ : ℕ}
    (h : i₁ ≤ i₂) : linePrefix x i₁ ≤ linePrefix x i₂ := by
  unfold linePrefix
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hx j)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact lt_of_lt_of_le hj h

theorem linePrefix_end {m : ℕ} (x : Fin m → ℝ) :
    linePrefix x m = ∑ j : Fin m, x j := by
  unfold linePrefix
  congr 1
  ext j
  simp

theorem linePrefix_sub {m : ℕ} (x : Fin m → ℝ) {l r : Fin m} (hlr : l ≤ r) :
    linePrefix x (r.val + 1) - linePrefix x l.val = ∑ j ∈ Finset.Icc l r, x j := by
  unfold linePrefix
  have hdisj : Disjoint
      (Finset.univ.filter fun j : Fin m => j.val < l.val)
      (Finset.Icc l r) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1
    have := (Finset.mem_Icc.mp hj2).1
    exact not_lt_of_ge this hj1
  have hunion : (Finset.univ.filter fun j : Fin m => j.val < r.val + 1) =
      (Finset.univ.filter fun j : Fin m => j.val < l.val) ∪ Finset.Icc l r := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_Icc,
      Fin.le_iff_val_le_val]
    omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]

/-- Predicate that the half-open interval `[a, b)` contains a point of the shifted lattice
`u + ℤ`. -/
def inShiftedLattice (a b u : ℝ) : Prop :=
  ∃ k : ℤ, a ≤ u + k ∧ u + k < b

/-- Characterization of `inShiftedLattice`. -/
theorem inShiftedLattice_iff (a b u : ℝ) :
    inShiftedLattice a b u ↔ ∃ k : ℤ, a ≤ u + k ∧ u + k < b := Iff.rfl

/-- Any half-open interval `[a, b)` of length at least `1` contains a point of `u + ℤ` for every
shift `u : ℝ`. -/
theorem inShiftedLattice_of_one_le {a b : ℝ} (h : 1 ≤ b - a) (u : ℝ) :
    inShiftedLattice a b u := by
  refine ⟨⌈a - u⌉, ?_, ?_⟩
  · have := Int.le_ceil (a - u)
    linarith
  · have := Int.ceil_lt_add_one (a - u)
    linarith

/-- Explicit description of `{u ∈ [0, 1) | inShiftedLattice a b u}` as a union of at most two
half-open intervals when `b - a ≤ 1`. -/
theorem inShiftedLattice_set_eq {a b : ℝ} (hlen : b - a ≤ 1) :
    {u : ℝ | u ∈ Set.Ico (0 : ℝ) 1 ∧ inShiftedLattice a b u} =
      if b - (⌊a⌋ : ℝ) ≤ 1 then
        Set.Ico (a - ⌊a⌋) (b - ⌊a⌋)
      else
        Set.Ico (a - ⌊a⌋) 1 ∪ Set.Ico 0 (b - ⌊a⌋ - 1) := by
  set n : ℤ := ⌊a⌋
  have ha_lo : (n : ℝ) ≤ a := Int.floor_le a
  have ha_hi : a < (n : ℝ) + 1 := Int.lt_floor_add_one a
  split_ifs with hcase
  · ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, inShiftedLattice]
    constructor
    · rintro ⟨⟨hu0, hu1⟩, ⟨k, hk1, hk2⟩⟩
      have hkn : k = n := by
        have h1 : (n : ℝ) < (k : ℝ) + 1 := by linarith
        have h2 : (k : ℝ) < (n : ℝ) + 1 := by linarith
        have h1' : n < k + 1 := by exact_mod_cast h1
        have h2' : k < n + 1 := by exact_mod_cast h2
        omega
      subst hkn
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hu1, hu2⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨n, by linarith, by linarith⟩⟩
  · push Not at hcase
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_union, inShiftedLattice]
    constructor
    · rintro ⟨⟨hu0, hu1⟩, ⟨k, hk1, hk2⟩⟩
      have hkn : k = n ∨ k = n + 1 := by
        have h1 : (n : ℝ) < (k : ℝ) + 1 := by linarith
        have h2 : (k : ℝ) < (n : ℝ) + 2 := by linarith
        have h1' : n < k + 1 := by exact_mod_cast h1
        have h2' : k < n + 2 := by exact_mod_cast h2
        omega
      rcases hkn with rfl | rfl
      · exact Or.inl ⟨by linarith, hu1⟩
      · push_cast at hk1 hk2
        exact Or.inr ⟨hu0, by linarith⟩
    · rintro (⟨hu1, hu2⟩ | ⟨hu1, hu2⟩)
      · exact ⟨⟨by linarith, hu2⟩, ⟨n, by linarith, by linarith⟩⟩
      · refine ⟨⟨hu1, by linarith⟩, ⟨n + 1, ?_, ?_⟩⟩
        · push_cast; linarith
        · push_cast; linarith

/-- Measurability of `{u ∈ [0, 1) | inShiftedLattice a b u}` when `b - a ≤ 1`. -/
theorem measurableSet_inShiftedLattice {a b : ℝ} (hlen : b - a ≤ 1) :
    MeasurableSet {u : ℝ | u ∈ Set.Ico (0 : ℝ) 1 ∧ inShiftedLattice a b u} := by
  rw [inShiftedLattice_set_eq hlen]
  split_ifs
  · exact measurableSet_Ico
  · exact measurableSet_Ico.union measurableSet_Ico

/-- The Lebesgue measure of shifts `u ∈ [0, 1)` for which `[a, b)` hits `u + ℤ` is exactly
`ENNReal.ofReal (b - a)` whenever `b - a ≤ 1` (core geometric calculation of Lemma `lem:unif`). -/
theorem volume_inShiftedLattice {a b : ℝ} (hlen : b - a ≤ 1) :
    volume {u : ℝ | u ∈ Set.Ico (0 : ℝ) 1 ∧ inShiftedLattice a b u} = ENNReal.ofReal (b - a) := by
  rw [inShiftedLattice_set_eq hlen]
  set n : ℤ := ⌊a⌋
  have ha_lo : (n : ℝ) ≤ a := Int.floor_le a
  have ha_hi : a < (n : ℝ) + 1 := Int.lt_floor_add_one a
  split_ifs with hcase
  · rw [Real.volume_Ico]
    congr 1
    ring
  · push Not at hcase
    have hdisj : Disjoint (Set.Ico (a - n) 1) (Set.Ico 0 (b - n - 1)) := by
      rw [Set.disjoint_left]
      intro u hu1 hu2
      simp only [Set.mem_Ico] at hu1 hu2
      linarith
    rw [measure_union hdisj measurableSet_Ico, Real.volume_Ico, Real.volume_Ico,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring

/-- The set of indices in `Fin m` selected by systematic rounding with shift `u`. -/
noncomputable def lineSelect {m : ℕ} (x : Fin m → ℝ) (u : ℝ) : Finset (Fin m) :=
  by classical
     exact Finset.univ.filter fun i =>
       inShiftedLattice (linePrefix x i.val) (linePrefix x (i.val + 1)) u

/-- Characterization of membership in `lineSelect`. -/
theorem mem_lineSelect {m : ℕ} {x : Fin m → ℝ} {u : ℝ} {i : Fin m} :
    i ∈ lineSelect x u ↔ inShiftedLattice (linePrefix x i.val) (linePrefix x (i.val + 1)) u := by
  classical
  simp [lineSelect]

/-- Systematic rounding hits every interval `[l, r]` of LP mass at least `1` for every shift `u`. -/
theorem lineSelect_hits_interval {m : ℕ} {x : Fin m → ℝ}
    {l r : Fin m} (hlr : l ≤ r) (hmass : 1 ≤ ∑ j ∈ Finset.Icc l r, x j) (u : ℝ) :
    ∃ j ∈ lineSelect x u, l ≤ j ∧ j ≤ r := by
  have hlen : 1 ≤ linePrefix x (r.val + 1) - linePrefix x l.val := by
    rwa [linePrefix_sub x hlr]
  obtain ⟨k, hk1, hk2⟩ := inShiftedLattice_of_one_le hlen u
  let S : Finset (Fin m) := (Finset.Icc l r).filter fun j => u + k < linePrefix x (j.val + 1)
  have hSne : S.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlr, le_rfl⟩, hk2⟩⟩
  let j₀ := S.min' hSne
  have hj₀S : j₀ ∈ S := Finset.min'_mem S hSne
  have hj₀Icc : j₀ ∈ Finset.Icc l r := (Finset.mem_filter.mp hj₀S).1
  have hj₀_hi : u + k < linePrefix x (j₀.val + 1) := (Finset.mem_filter.mp hj₀S).2
  have hj₀_lo : linePrefix x j₀.val ≤ u + k := by
    by_cases hEq : j₀ = l
    · exact hEq ▸ hk1
    · have hlt : l.val < j₀.val := lt_of_le_of_ne (Finset.mem_Icc.mp hj₀Icc).1
        (fun h => hEq (Fin.ext h.symm))
      let jprev : Fin m := ⟨j₀.val - 1, by omega⟩
      have hprev_succ : jprev.val + 1 = j₀.val := by simp [jprev]; omega
      have hprev_Icc : jprev ∈ Finset.Icc l r := by
        rw [Finset.mem_Icc, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]
        have := (Finset.mem_Icc.mp hj₀Icc).2
        simp only [jprev]
        omega
      have hprev_notS : jprev ∉ S := by
        intro hmem
        have hle := Finset.min'_le S jprev hmem
        have : j₀.val ≤ jprev.val := hle
        simp only [jprev] at this
        omega
      rw [← hprev_succ]
      by_contra hlt'
      push Not at hlt'
      exact hprev_notS (Finset.mem_filter.mpr ⟨hprev_Icc, hlt'⟩)
  exact ⟨j₀, mem_lineSelect.mpr ⟨k, hj₀_lo, hj₀_hi⟩, (Finset.mem_Icc.mp hj₀Icc).1,
    (Finset.mem_Icc.mp hj₀Icc).2⟩

/-- At shift `u = Int.fract (∑ j, x j)`, systematic rounding selects at most `⌊∑ j, x j⌋₊`
indices (yielding exact unweighted 1D LP integrality `main.tex`, line 515). -/
theorem card_lineSelect_fract_le_floor {m : ℕ} {x : Fin m → ℝ} (hx0 : ∀ j, 0 ≤ x j) :
    (lineSelect x (Int.fract (∑ j : Fin m, x j))).card ≤ ⌊∑ j : Fin m, x j⌋₊ := by
  classical
  set S : ℝ := ∑ j : Fin m, x j with hS_def
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hx0 j
  set N : ℕ := ⌊S⌋₊
  set f : ℝ := Int.fract S
  have hf0 : 0 ≤ f := Int.fract_nonneg S
  have hf1 : f < 1 := Int.fract_lt_one S
  have hSNf : S = (N : ℝ) + f := by
    have hfl : (⌊S⌋ : ℝ) = (N : ℝ) := by
      rw [← Int.natCast_floor_eq_floor hS0]
      rfl
    have := Int.floor_add_fract S
    linarith
  have hchoice : ∀ i ∈ lineSelect x f,
      ∃ k : ℕ, k < N ∧ linePrefix x i.val ≤ f + k ∧ f + k < linePrefix x (i.val + 1) := by
    intro i hi
    obtain ⟨k, hk1, hk2⟩ := mem_lineSelect.mp hi
    have ha0 : 0 ≤ linePrefix x i.val := by
      rw [← linePrefix_zero x]
      exact linePrefix_mono hx0 (Nat.zero_le _)
    have hbS : linePrefix x (i.val + 1) ≤ S := by
      rw [hS_def, ← linePrefix_end x]
      exact linePrefix_mono hx0 i.isLt
    have hk_nonneg : 0 ≤ k := by
      have : (-1 : ℝ) < (k : ℝ) := by linarith
      have : (-1 : ℤ) < k := by exact_mod_cast this
      omega
    have hk_lt : k < (N : ℤ) := by
      have : (k : ℝ) < (N : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨k.toNat, by omega, ?_, ?_⟩
    · have : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nonneg
      linarith
    · have : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nonneg
      linarith
  choose g hg using hchoice
  have hinj : Set.InjOn (fun i : Fin m => if h : i ∈ lineSelect x f then g i h else 0)
      (lineSelect x f : Set (Fin m)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    have hi₁' : i₁ ∈ lineSelect x f := hi₁
    have hi₂' : i₂ ∈ lineSelect x f := hi₂
    simp only [hi₁', hi₂', ↓reduceDIte] at heq
    obtain ⟨-, h1lo, h1hi⟩ := hg i₁ hi₁'
    obtain ⟨-, h2lo, h2hi⟩ := hg i₂ hi₂'
    rw [heq] at h1lo h1hi
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hmono := linePrefix_mono hx0 (Nat.succ_le_of_lt hlt)
      linarith
    · have hmono := linePrefix_mono hx0 (Nat.succ_le_of_lt hgt)
      linarith
  have hmaps : Set.MapsTo (fun i : Fin m => if h : i ∈ lineSelect x f then g i h else 0)
      (lineSelect x f : Set (Fin m)) (Finset.range N : Set ℕ) := by
    intro i hi
    have hi' : i ∈ lineSelect x f := hi
    simp only [hi', ↓reduceDIte, Finset.mem_coe, Finset.mem_range]
    exact (hg i hi').1
  calc (lineSelect x f).card
      ≤ (Finset.range N).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = N := Finset.card_range N

/-- A subset `Q ⊆ Fin m` is a 1D hitting set for a family of index intervals `segs`. -/
def Is1DHittingSet {m : ℕ} (segs : Finset (Fin m × Fin m)) (Q : Finset (Fin m)) : Prop :=
  ∀ s ∈ segs, ∃ j ∈ Q, s.1 ≤ j ∧ j ≤ s.2

/-- Characterization of `Is1DHittingSet`. -/
theorem is1DHittingSet_iff {m : ℕ} (segs : Finset (Fin m × Fin m)) (Q : Finset (Fin m)) :
    Is1DHittingSet segs Q ↔ ∀ s ∈ segs, ∃ j ∈ Q, s.1 ≤ j ∧ j ≤ s.2 := Iff.rfl

/-- Exact minimum weight of a 1D hitting set for `segs` (when every segment has `s.1 ≤ s.2`). -/
noncomputable def opt1D {m : ℕ} (segs : Finset (Fin m × Fin m)) (w : Fin m → ℝ) : ℝ :=
  sInf ((fun Q : Finset (Fin m) => ∑ j ∈ Q, w j) '' {Q | Is1DHittingSet segs Q})

/-- An optimal 1D hitting set exists whenever every interval `(l, r) ∈ segs` satisfies `l ≤ r`. -/
theorem exists_opt1D {m : ℕ} (segs : Finset (Fin m × Fin m)) (w : Fin m → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hvalid : ∀ s ∈ segs, s.1 ≤ s.2) :
    ∃ Q : Finset (Fin m), Is1DHittingSet segs Q ∧ (∑ j ∈ Q, w j) = opt1D segs w := by
  classical
  let S : Finset (Finset (Fin m)) := Finset.univ.filter (fun Q => Is1DHittingSet segs Q)
  have huniv : Is1DHittingSet segs Finset.univ := fun s hs =>
    ⟨s.1, Finset.mem_univ _, le_rfl, hvalid s hs⟩
  have hSne : S.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv⟩⟩
  obtain ⟨Q₀, hQ₀S, hmin⟩ := S.exists_min_image (fun Q => ∑ j ∈ Q, w j) hSne
  have hQ₀ : Is1DHittingSet segs Q₀ := (Finset.mem_filter.mp hQ₀S).2
  refine ⟨Q₀, hQ₀, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨∑ j ∈ Q₀, w j, Q₀, hQ₀, rfl⟩ ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact hmin Q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩)
  · exact csInf_le ⟨0, by
      rintro _ ⟨Q, _, rfl⟩
      exact Finset.sum_nonneg fun j _ => hw j⟩ ⟨Q₀, hQ₀, rfl⟩

/-- Any valid 1D hitting set has weight at least `opt1D`. -/
theorem opt1D_le_of_is1DHittingSet {m : ℕ} {segs : Finset (Fin m × Fin m)} {w : Fin m → ℝ}
    (hw : ∀ j, 0 ≤ w j) {Q : Finset (Fin m)} (hQ : Is1DHittingSet segs Q) :
    opt1D segs w ≤ ∑ j ∈ Q, w j := by
  refine csInf_le ⟨0, ?_⟩ ⟨Q, hQ, rfl⟩
  rintro _ ⟨R, _, rfl⟩
  exact Finset.sum_nonneg fun j _ => hw j

/-- **Weighted 1D LP Integrality**: for any family of intervals on `Fin m` and any fractional
solution `x ∈ [0, 1]^m` with mass `≥ 1` on each interval, the optimal integral hitting set has
weight at most `∑ j, w j * x j` (`main.tex`, Section 2). -/
theorem opt1D_le_lp {m : ℕ} {segs : Finset (Fin m × Fin m)} {w x : Fin m → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1)
    (hvalid : ∀ s ∈ segs, s.1 ≤ s.2)
    (hfeas : ∀ s ∈ segs, 1 ≤ ∑ j ∈ Finset.Icc s.1 s.2, x j) :
    opt1D segs w ≤ ∑ j : Fin m, w j * x j := by
  let I : Set ℝ := Set.Ico (0 : ℝ) 1
  have hI_meas : MeasurableSet I := measurableSet_Ico
  have hI_vol : volume.real I = 1 := by
    simp [I, Measure.real, Real.volume_Ico]
  let f : Fin m → ℝ → ℝ := fun j =>
    {u : ℝ | u ∈ I ∧ inShiftedLattice (linePrefix x j.val) (linePrefix x (j.val + 1)) u}.indicator
      (fun _ => w j)
  have hf_int : ∀ j : Fin m, IntegrableOn (f j) I volume := by
    intro j
    have hdiff : linePrefix x (j.val + 1) - linePrefix x j.val = x j := by
      rw [linePrefix_succ]; ring
    have hmeas : MeasurableSet
        {u : ℝ | u ∈ I ∧ inShiftedLattice (linePrefix x j.val) (linePrefix x (j.val + 1)) u} :=
      measurableSet_inShiftedLattice (by linarith [hx1 j])
    exact (integrableOn_const (hs := by simp [I])).indicator hmeas
  have hpoint : ∀ u ∈ I, opt1D segs w ≤ ∑ j : Fin m, f j u := by
    intro u hu
    have hhit : Is1DHittingSet segs (lineSelect x u) := fun s hs =>
      lineSelect_hits_interval (hvalid s hs) (hfeas s hs) u
    have hle := opt1D_le_of_is1DHittingSet hw hhit
    have hsum : (∑ j ∈ lineSelect x u, w j) = ∑ j : Fin m, f j u := by
      classical
      have hfilt : lineSelect x u =
          Finset.univ.filter (fun j : Fin m => j ∈ lineSelect x u) := by
        ext j; simp
      rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f, Set.indicator_apply, Set.mem_ofPred_eq, hu, true_and, mem_lineSelect]
    rwa [← hsum]
  have hint_const : IntegrableOn (fun _ : ℝ => opt1D segs w) I volume :=
    integrableOn_const (hs := by simp [I])
  have hint_sum : IntegrableOn (fun u => ∑ j : Fin m, f j u) I volume :=
    integrable_finsetSum Finset.univ fun j _ => hf_int j
  have hmono := setIntegral_mono_on hint_const hint_sum hI_meas hpoint
  rw [setIntegral_const, smul_eq_mul, hI_vol, one_mul,
    integral_finsetSum Finset.univ fun j _ => hf_int j] at hmono
  refine hmono.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  have hdiff : linePrefix x (j.val + 1) - linePrefix x j.val = x j := by
    rw [linePrefix_succ]; ring
  set E : Set ℝ :=
    {u : ℝ | u ∈ I ∧ inShiftedLattice (linePrefix x j.val) (linePrefix x (j.val + 1)) u}
  have hEm : MeasurableSet E :=
    measurableSet_inShiftedLattice (by linarith [hx1 j])
  have hEsub : E ⊆ I := fun _ hu => hu.1
  have hEvol : volume E = ENNReal.ofReal (x j) := by
    have hvol := volume_inShiftedLattice (a := linePrefix x j.val)
      (b := linePrefix x (j.val + 1)) (by linarith [hx1 j])
    rwa [hdiff] at hvol
  rw [setIntegral_indicator hEm, Set.inter_eq_right.mpr hEsub, setIntegral_const, smul_eq_mul,
    Measure.real, hEvol, ENNReal.toReal_ofReal (hx0 j), mul_comm]

/-- **Unweighted 1D LP Integrality**: when all weights are `1`, the optimal 1D hitting set has
size at most `⌊∑ j, x j⌋₊` (`main.tex`, line 515). -/
theorem opt1D_unweighted_le_floor_lp {m : ℕ} {segs : Finset (Fin m × Fin m)} {x : Fin m → ℝ}
    (hx0 : ∀ j, 0 ≤ x j) (hvalid : ∀ s ∈ segs, s.1 ≤ s.2)
    (hfeas : ∀ s ∈ segs, 1 ≤ ∑ j ∈ Finset.Icc s.1 s.2, x j) :
    opt1D segs (fun _ => 1) ≤ (⌊∑ j : Fin m, x j⌋₊ : ℝ) := by
  let u : ℝ := Int.fract (∑ j : Fin m, x j)
  have hhit : Is1DHittingSet segs (lineSelect x u) := fun s hs =>
    lineSelect_hits_interval (hvalid s hs) (hfeas s hs) u
  have hle := opt1D_le_of_is1DHittingSet (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one) hhit
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
  exact hle.trans (by exact_mod_cast card_lineSelect_fract_le_floor hx0)

/-- When `segs` is empty, `opt1D` is `0`. -/
theorem opt1D_empty {m : ℕ} {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) :
    opt1D (∅ : Finset (Fin m × Fin m)) w = 0 := by
  refine le_antisymm ?_ ?_
  · have h := opt1D_le_of_is1DHittingSet (segs := ∅) hw (Q := ∅) (fun _ h => by simp at h)
    simpa using h
  · obtain ⟨Q, _, hval⟩ := exists_opt1D (∅ : Finset (Fin m × Fin m)) w hw (fun _ h => by simp at h)
    rw [← hval]
    exact Finset.sum_nonneg fun j _ => hw j

end Papers.arxiv_2605_14499
