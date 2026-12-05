module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicent Ribas, "Zombie Compositions in
   Assembly Algebras and an Upper Bound on the Size of Chemical Space", arXiv:2606.21363,
   https://arxiv.org/abs/2606.21363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Geometry.Hyperbolic.Simplex.Divergence
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Combinatorics.Graph.Connectivity.Component

import PaperLib.Combinatorics.Graph.Tree
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Composition Polytope, Graph Soundness, and Stars-and-Bars Bounds

Formalization of valence schemas, composition polytopes, homogeneous cone slices, graph soundness
of the zombie classification, stars-and-bars composition counts, and linear-vs-ceiling equality
criteria for `arXiv:2606.21363v1` under standard Lean axioms.

## Main declarations

* `ValenceSchema`, `degreeDemand`, `realDegreeDemand`, `ceilDiv`, `IsValenceFeasible`, `IsZombie`,
  `linearCoeff`, `linearCoeffRat`, `IsZombieGenerator`, `IsNeutralBlock`, `IsEfficientBlock`.
* `compositionPolytope`, `coneSlicePolytope`, `ambientSimplexSlice`, `coneLinearFun`,
  `projectedThresholdSlice`, `projectedConeSimplex`, `projectedValPolytope`.
* `weightedEndpointDeg`, `isValenceFeasible_of_connected_graph`, `soundness_zero_false_positives`,
  `isValenceFeasible_of_connected_weightedGraph`, `isValenceFeasible_of_connected_typedGraph`.
* `compSlice`, `feasibleSlice`, `feasibleCount`, `linearFeasibleSlice`, `linearFeasibleCount`,
  `zombieCount`, `zombieFraction`, `asymptoticZombieFraction`, `zombie_stars_and_bars_bound`,
  `linearFeasibleCount_eq_choose_iff_all_nonpos`, `feasibleCount_eq_choose_iff_of_valence_one`.

## Source correspondence (`skeleton.tex`, `\label{sec:polytope}`)

* `\label{def:degree-demand}`: `ValenceSchema`, `degreeDemand`, `ceilDiv`, `IsValenceFeasible`.
* `\label{def:comp-polytope}`, `\label{rem:linear}`: `compositionPolytope`, `IsZombie`,
  `linearCoeff`, `mem_compositionPolytope_iff_linearCoeff`.
* `\label{lem:soundness}`: `isValenceFeasible_of_connected_graph`,
  `soundness_zero_false_positives`, `isValenceFeasible_of_connected_typedGraph`.
* `\label{thm:zombie}` (1): `zombie_stars_and_bars_bound`,
  `linearFeasibleCount_eq_choose_iff_all_nonpos`,
  `all_linearCoeff_nonpos_of_forall_feasibleCount_eq_choose`,
  `feasibleCount_eq_choose_iff_of_valence_one`.

## Formalization notes

* `def:comp-polytope` identifies integer points of `compositionPolytope` (`P_val`) with ceiling
  feasibility `IsValenceFeasible`; `P_val` is the linear relaxation (`feasibleSlice ⊆
  linearFeasibleSlice`).
* `thm:zombie` (1) asserts equality with `\binom{S+m-1}{m-1}` iff `∀ i, c_i ≤ 0`; for
  `linearFeasibleCount` at a single `S ≥ 1`, `c_i ≤ 1 / S` already gives equality, while for
  `feasibleCount`, `∀ i, c_i ≤ 0` can fail ceiling equality at fixed `S`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Graph

namespace Papers.arxiv_2606_21363

/-! ### Section 1: Valence Schemas, Degree Demand, and Feasibility -/

section ValenceDefs

/-- A valence schema on `p` vertex types and `m` building-block types, specifying positive
valence bounds `valence t > 0` and degree-contribution matrix `demandMat`. -/
@[ext]
structure ValenceSchema (p m : ℕ) where
  /-- Maximum degree allowed at each vertex of type `t`. -/
  valence : Fin p → ℕ
  /-- Positivity guard preventing division by zero. -/
  valence_pos : ∀ t : Fin p, 0 < valence t
  /-- Degree contributed to vertex type `t` by one instance of building block `i`. -/
  demandMat : Matrix (Fin p) (Fin m) ℕ

/-- Total natural-number degree demand placed on vertex type `t` by composition `α`. -/
def degreeDemand {p m : ℕ} (V : ValenceSchema p m) (α : Fin m → ℕ) (t : Fin p) : ℕ :=
  ∑ i : Fin m, V.demandMat t i * α i

@[simp, grind =]
theorem degreeDemand_apply {p m : ℕ} (V : ValenceSchema p m) (α : Fin m → ℕ) (t : Fin p) :
    degreeDemand V α t = ∑ i : Fin m, V.demandMat t i * α i := rfl

/-- Degree demand vanishes on the zero composition. -/
theorem degreeDemand_zero {p m : ℕ} (V : ValenceSchema p m) (t : Fin p) :
    degreeDemand V 0 t = 0 := by simp

/-- Degree demand is additive in the composition vector. -/
theorem degreeDemand_add {p m : ℕ} (V : ValenceSchema p m) (α β : Fin m → ℕ) (t : Fin p) :
    degreeDemand V (α + β) t = degreeDemand V α t + degreeDemand V β t := by
  simp only [degreeDemand_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Real-valued degree demand on vertex type `t` for `x : Fin m → ℝ`. -/
def realDegreeDemand {p m : ℕ} (V : ValenceSchema p m) (x : Fin m → ℝ) (t : Fin p) : ℝ :=
  ∑ i : Fin m, (V.demandMat t i : ℝ) * x i

@[simp, grind =]
theorem realDegreeDemand_apply {p m : ℕ} (V : ValenceSchema p m) (x : Fin m → ℝ) (t : Fin p) :
    realDegreeDemand V x t = ∑ i : Fin m, (V.demandMat t i : ℝ) * x i := rfl

/-- Real degree demand on natural-cast compositions matches `degreeDemand`. -/
@[simp] theorem realDegreeDemand_natCast {p m : ℕ} (V : ValenceSchema p m) (α : Fin m → ℕ)
    (t : Fin p) : realDegreeDemand V (fun i ↦ (α i : ℝ)) t = (degreeDemand V α t : ℝ) := by simp

/-- Exact ceiling quotient `\lceil a / b \rceil` in `ℕ` for `0 < b`. -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Definitional characterization of `ceilDiv`. -/
theorem ceilDiv_def (a b : ℕ) : ceilDiv a b = (a + b - 1) / b := rfl

/-- For `0 < b`, `ceilDiv a b = 0` iff `a = 0`. -/
theorem ceilDiv_eq_zero_iff {a b : ℕ} (hb : 0 < b) : ceilDiv a b = 0 ↔ a = 0 := by
  rw [ceilDiv_def, Nat.div_eq_zero_iff]; omega

/-- For `0 < b`, `ceilDiv a b ≤ k` iff `a ≤ k * b`. -/
theorem ceilDiv_le_iff {a b k : ℕ} (hb : 0 < b) : ceilDiv a b ≤ k ↔ a ≤ k * b := by
  rw [ceilDiv_def, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]; omega

/-- For `0 < b`, `k < ceilDiv a b` iff `k * b < a`. -/
theorem lt_ceilDiv_iff {a b k : ℕ} (hb : 0 < b) : k < ceilDiv a b ↔ k * b < a := by
  rw [← not_le, ceilDiv_le_iff hb, not_le]

/-- For `0 < b`, `(a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ)`. -/
theorem div_le_ceilDiv {a b : ℕ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]; exact_mod_cast (ceilDiv_le_iff hb).mp le_rfl

/-- For `0 < b`, `(ceilDiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) + ((b : ℝ) - 1) / (b : ℝ)`. -/
theorem ceilDiv_le_div_add {a b : ℕ} (hb : 0 < b) :
    (ceilDiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) + ((b : ℝ) - 1) / (b : ℝ) := by
  rw [← add_div, le_div_iff₀ (Nat.cast_pos.mpr hb)]
  have hcast : ((ceilDiv a b : ℝ) * (b : ℝ)) ≤ ((a + b - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (a + b - 1) b
  rw [Nat.cast_sub (le_trans hb (Nat.le_add_left b a)), Nat.cast_add, Nat.cast_one] at hcast
  linarith

/-- For `0 < b`, `(ceilDiv a b : ℤ)` equals `⌈(a : ℝ) / (b : ℝ)⌉`. -/
theorem ceilDiv_eq_intCeil_div {a b : ℕ} (hb : 0 < b) :
    (ceilDiv a b : ℤ) = ⌈(a : ℝ) / (b : ℝ)⌉ := by
  symm; rw [Int.ceil_eq_iff]
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  refine ⟨?_, by exact_mod_cast div_le_ceilDiv hb⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [(ceilDiv_eq_zero_iff hb).mpr rfl]; norm_num
  · rw [lt_div_iff₀ hbR]
    have hpos : 0 < ceilDiv a b :=
      Nat.pos_of_ne_zero fun hz ↦ ha.ne' ((ceilDiv_eq_zero_iff hb).mp hz)
    have hcast : (((ceilDiv a b - 1 : ℕ) : ℝ) * (b : ℝ)) < (a : ℝ) := by
      exact_mod_cast (lt_ceilDiv_iff hb).mp (Nat.sub_lt hpos zero_lt_one)
    rw [Nat.cast_sub hpos, Nat.cast_one] at hcast; simpa [sub_mul] using hcast

/-- For `0 < b`, `ceilDiv a b` equals `⌈(a : ℝ) / (b : ℝ)⌉₊`. -/
theorem ceilDiv_eq_natCeil_div {a b : ℕ} (hb : 0 < b) :
    ceilDiv a b = ⌈(a : ℝ) / (b : ℝ)⌉₊ := by
  have h1 : (ceilDiv a b : ℤ) = ⌈(a : ℝ) / (b : ℝ)⌉ := ceilDiv_eq_intCeil_div hb
  have h2 : (⌈(a : ℝ) / (b : ℝ)⌉₊ : ℤ) = ⌈(a : ℝ) / (b : ℝ)⌉ :=
    Int.natCast_ceil_eq_ceil (by positivity : (0 : ℝ) ≤ (a : ℝ) / (b : ℝ))
  exact Int.ofNat.inj (h1.trans h2.symm)

/-- A composition `α : Fin m → ℕ` is valence-feasible when `∑ t, ceilDiv (degreeDemand V α t)
(V.valence t) ≤ (∑ i, α i) + 1`. -/
def IsValenceFeasible {p m : ℕ} (V : ValenceSchema p m) (α : Fin m → ℕ) : Prop :=
  ∑ t : Fin p, ceilDiv (degreeDemand V α t) (V.valence t) ≤ (∑ i : Fin m, α i) + 1

/-- Definitional characterization of `IsValenceFeasible`. -/
theorem isValenceFeasible_def {p m : ℕ} (V : ValenceSchema p m) (α : Fin m → ℕ) :
    IsValenceFeasible V α ↔
      ∑ t : Fin p, ceilDiv (degreeDemand V α t) (V.valence t) ≤ (∑ i : Fin m, α i) + 1 := Iff.rfl

instance {p m : ℕ} (V : ValenceSchema p m) (α : Fin m → ℕ) : Decidable (IsValenceFeasible V α) :=
  decidable_of_iff
    (∑ t : Fin p, ceilDiv (degreeDemand V α t) (V.valence t) ≤ (∑ i : Fin m, α i) + 1)
    (isValenceFeasible_def V α).symm

/-- Integer-ceiling equivalence for `IsValenceFeasible`. -/
theorem isValenceFeasible_iff_intCeil {p m : ℕ} (V : ValenceSchema p m) (α : Fin m → ℕ) :
    IsValenceFeasible V α ↔
      ∑ t : Fin p, ⌈(degreeDemand V α t : ℝ) / (V.valence t : ℝ)⌉ ≤
        ((∑ i : Fin m, α i : ℕ) : ℤ) + 1 := by
  rw [isValenceFeasible_def]
  have hsum : (∑ t : Fin p, ⌈(degreeDemand V α t : ℝ) / (V.valence t : ℝ)⌉) =
      ((∑ t : Fin p, ceilDiv (degreeDemand V α t) (V.valence t) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun t _ ↦ (ceilDiv_eq_intCeil_div (V.valence_pos t)).symm
  rw [hsum]; exact_mod_cast Iff.rfl

/-- Natural-ceiling equivalence for `IsValenceFeasible`. -/
theorem isValenceFeasible_iff_natCeil {p m : ℕ} (V : ValenceSchema p m) (α : Fin m → ℕ) :
    IsValenceFeasible V α ↔
      ∑ t : Fin p, ⌈(degreeDemand V α t : ℝ) / (V.valence t : ℝ)⌉₊ ≤ (∑ i : Fin m, α i) + 1 := by
  rw [isValenceFeasible_def]
  have hsum : (∑ t : Fin p, ⌈(degreeDemand V α t : ℝ) / (V.valence t : ℝ)⌉₊) =
      ∑ t : Fin p, ceilDiv (degreeDemand V α t) (V.valence t) :=
    Finset.sum_congr rfl fun t _ ↦ (ceilDiv_eq_natCeil_div (V.valence_pos t)).symm
  rw [hsum]

/-- A composition `α : Fin m → ℕ` is a zombie for `V` iff it fails `IsValenceFeasible`. -/
def IsZombie {p m : ℕ} (V : ValenceSchema p m) (α : Fin m → ℕ) : Prop := ¬ IsValenceFeasible V α

@[simp, grind =]
theorem isZombie_iff_not_isValenceFeasible {p m : ℕ} (V : ValenceSchema p m) (α : Fin m → ℕ) :
    IsZombie V α ↔ ¬ IsValenceFeasible V α := Iff.rfl

instance {p m : ℕ} (V : ValenceSchema p m) (α : Fin m → ℕ) : Decidable (IsZombie V α) :=
  decidable_of_iff (¬ IsValenceFeasible V α) (isZombie_iff_not_isValenceFeasible V α).symm

/-- Linear zombie-generator coefficient `c_i = \sum_t D_{ti} / v_t - 1` over `ℝ`. -/
noncomputable def linearCoeff {p m : ℕ} (V : ValenceSchema p m) (i : Fin m) : ℝ :=
  (∑ t : Fin p, (V.demandMat t i : ℝ) / (V.valence t : ℝ)) - 1

/-- Definitional unfolding of `linearCoeff`. -/
theorem linearCoeff_def {p m : ℕ} (V : ValenceSchema p m) (i : Fin m) :
    linearCoeff V i = (∑ t : Fin p, (V.demandMat t i : ℝ) / (V.valence t : ℝ)) - 1 := rfl

/-- Exact rational linear coefficient `c_i = \sum_t D_{ti} / v_t - 1` over `ℚ`. -/
def linearCoeffRat {p m : ℕ} (V : ValenceSchema p m) (i : Fin m) : ℚ :=
  (∑ t : Fin p, (V.demandMat t i : ℚ) / (V.valence t : ℚ)) - 1

/-- Definitional unfolding of `linearCoeffRat`. -/
theorem linearCoeffRat_def {p m : ℕ} (V : ValenceSchema p m) (i : Fin m) :
    linearCoeffRat V i = (∑ t : Fin p, (V.demandMat t i : ℚ) / (V.valence t : ℚ)) - 1 := rfl

@[simp, grind =]
theorem linearCoeffRat_cast {p m : ℕ} (V : ValenceSchema p m) (i : Fin m) :
    (linearCoeffRat V i : ℝ) = linearCoeff V i := by simp [linearCoeffRat, linearCoeff]

/-- A block `i` is a zombie generator when `0 < linearCoeff V i`. -/
def IsZombieGenerator {p m : ℕ} (V : ValenceSchema p m) (i : Fin m) : Prop := 0 < linearCoeff V i

/-- Definitional unfolding of `IsZombieGenerator`. -/
theorem isZombieGenerator_def {p m : ℕ} (V : ValenceSchema p m) (i : Fin m) :
    IsZombieGenerator V i ↔ 0 < linearCoeff V i := Iff.rfl

/-- A block `i` is neutral when `linearCoeff V i = 0`. -/
def IsNeutralBlock {p m : ℕ} (V : ValenceSchema p m) (i : Fin m) : Prop := linearCoeff V i = 0

/-- Definitional unfolding of `IsNeutralBlock`. -/
theorem isNeutralBlock_def {p m : ℕ} (V : ValenceSchema p m) (i : Fin m) :
    IsNeutralBlock V i ↔ linearCoeff V i = 0 := Iff.rfl

/-- A block `i` is efficient when `linearCoeff V i < 0`. -/
def IsEfficientBlock {p m : ℕ} (V : ValenceSchema p m) (i : Fin m) : Prop := linearCoeff V i < 0

/-- Definitional unfolding of `IsEfficientBlock`. -/
theorem isEfficientBlock_def {p m : ℕ} (V : ValenceSchema p m) (i : Fin m) :
    IsEfficientBlock V i ↔ linearCoeff V i < 0 := Iff.rfl

/-- Rational characterization of `IsZombieGenerator`. -/
theorem isZombieGenerator_iff_rat {p m : ℕ} (V : ValenceSchema p m) (i : Fin m) :
    IsZombieGenerator V i ↔ 0 < linearCoeffRat V i := by
  rw [IsZombieGenerator, ← linearCoeffRat_cast]; exact_mod_cast Iff.rfl

/-- Rational characterization of `IsEfficientBlock`. -/
theorem isEfficientBlock_iff_rat {p m : ℕ} (V : ValenceSchema p m) (i : Fin m) :
    IsEfficientBlock V i ↔ linearCoeffRat V i < 0 := by
  rw [IsEfficientBlock, ← linearCoeffRat_cast]; exact_mod_cast Iff.rfl

private lemma sum_demand_div_eq_linearCoeff_add {p m : ℕ} (V : ValenceSchema p m)
    (x : Fin m → ℝ) :
    (∑ t : Fin p, (∑ i : Fin m, (V.demandMat t i : ℝ) * x i) / (V.valence t : ℝ)) =
      (∑ i : Fin m, linearCoeff V i * x i) + ∑ i : Fin m, x i := by
  simp only [Finset.sum_div]; rw [Finset.sum_comm]
  simp only [linearCoeff, sub_mul, one_mul, Finset.sum_sub_distrib, sub_add_cancel]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Sufficient linear margin ensuring exact ceiling valence feasibility. -/
theorem isValenceFeasible_of_linear_margin {p m : ℕ} (V : ValenceSchema p m) {α : Fin m → ℕ}
    (h : ∑ i : Fin m, linearCoeff V i * (α i : ℝ) ≤
      1 - ∑ t : Fin p, ((V.valence t : ℝ) - 1) / (V.valence t : ℝ)) :
    IsValenceFeasible V α := by
  have hreal : ((∑ t : Fin p, ceilDiv (degreeDemand V α t) (V.valence t) : ℕ) : ℝ) ≤
      (∑ i : Fin m, (α i : ℝ)) + 1 := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p))) fun t _ ↦
      ceilDiv_le_div_add (a := degreeDemand V α t) (V.valence_pos t)
    have h2 : (∑ t : Fin p, (degreeDemand V α t : ℝ) / (V.valence t : ℝ)) =
        (∑ i : Fin m, linearCoeff V i * (α i : ℝ)) + ∑ i : Fin m, (α i : ℝ) := by
      simpa [degreeDemand_apply] using sum_demand_div_eq_linearCoeff_add V (fun i ↦ (α i : ℝ))
    rw [Nat.cast_sum, Finset.sum_add_distrib] at *
    linarith
  rw [isValenceFeasible_def]
  exact Nat.cast_le (α := ℝ).mp <| by
    simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_one] using hreal

end ValenceDefs

/-! ### Section 2: Composition Polytope, Cone Slice, and Barycentric Projections -/

section PolytopeDefs

/-- The linear composition polytope
`P_val = {x ∈ ℝ^m_{≥ 0} | \sum_t (\sum_i D_{ti} x_i) / v_t ≤ \sum_i x_i + 1}`. -/
def compositionPolytope {p m : ℕ} (V : ValenceSchema p m) : Set (Fin m → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧
    ∑ t : Fin p, (∑ i : Fin m, (V.demandMat t i : ℝ) * x i) / (V.valence t : ℝ) ≤
      (∑ i : Fin m, x i) + 1}

@[simp, grind =]
theorem mem_compositionPolytope {p m : ℕ} (V : ValenceSchema p m) {x : Fin m → ℝ} :
    x ∈ compositionPolytope V ↔
      (∀ i, 0 ≤ x i) ∧
        ∑ t : Fin p, (∑ i : Fin m, (V.demandMat t i : ℝ) * x i) / (V.valence t : ℝ) ≤
          (∑ i : Fin m, x i) + 1 := Iff.rfl

/-- Single linear inequality characterization of `compositionPolytope`:
`x ∈ compositionPolytope V ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, linearCoeff V i * x i ≤ 1`. -/
theorem mem_compositionPolytope_iff_linearCoeff {p m : ℕ} (V : ValenceSchema p m)
    {x : Fin m → ℝ} :
    x ∈ compositionPolytope V ↔ (∀ i, 0 ≤ x i) ∧ ∑ i : Fin m, linearCoeff V i * x i ≤ 1 := by
  rw [mem_compositionPolytope, sum_demand_div_eq_linearCoeff_add]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `compositionPolytope V` is convex over `ℝ`. -/
theorem convex_compositionPolytope {p m : ℕ} (V : ValenceSchema p m) :
    Convex ℝ (compositionPolytope V) := by
  intro x hx y hy a b ha hb hab
  rw [mem_compositionPolytope_iff_linearCoeff] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  have hsum : (∑ i : Fin m, linearCoeff V i * (a • x + b • y) i) =
      a * (∑ i, linearCoeff V i * x i) + b * (∑ i, linearCoeff V i * y i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; nlinarith [hx.2, hy.2]

/-- `compositionPolytope V` is closed in `Fin m → ℝ`. -/
theorem isClosed_compositionPolytope {p m : ℕ} (V : ValenceSchema p m) :
    IsClosed (compositionPolytope V) := by
  have heq : compositionPolytope V = (⋂ i : Fin m, {x : Fin m → ℝ | 0 ≤ x i}) ∩
      {x : Fin m → ℝ | ∑ i : Fin m, linearCoeff V i * x i ≤ 1} := by
    ext x; rw [mem_compositionPolytope_iff_linearCoeff]; simp
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

/-- Every valence-feasible composition `α : Fin m → ℕ` embeds into `compositionPolytope V`. -/
theorem natCast_mem_compositionPolytope_of_isValenceFeasible {p m : ℕ} (V : ValenceSchema p m)
    {α : Fin m → ℕ} (hα : IsValenceFeasible V α) :
    (fun i ↦ (α i : ℝ)) ∈ compositionPolytope V := by
  refine ⟨fun i ↦ Nat.cast_nonneg (α i), ?_⟩
  calc
    ∑ t : Fin p, (∑ i : Fin m, (V.demandMat t i : ℝ) * (α i : ℝ)) / (V.valence t : ℝ)
      ≤ ∑ t : Fin p, (ceilDiv (degreeDemand V α t) (V.valence t) : ℝ) :=
        Finset.sum_le_sum fun t _ ↦ by
          simpa only [degreeDemand_apply, Nat.cast_sum, Nat.cast_mul] using
            div_le_ceilDiv (V.valence_pos t) (a := degreeDemand V α t)
    _ ≤ (∑ i : Fin m, (α i : ℝ)) + 1 := by
        simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_one] using Nat.cast_le (α := ℝ).mpr hα

/-- If `linearCoeff V i ≤ 0` for every block `i`, every nonnegative real vector lies in
`compositionPolytope V`. -/
theorem mem_compositionPolytope_of_all_nonpos {p m : ℕ} (V : ValenceSchema p m)
    (hle : ∀ i : Fin m, linearCoeff V i ≤ 0) {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) :
    x ∈ compositionPolytope V :=
  (mem_compositionPolytope_iff_linearCoeff V).mpr ⟨hx,
    (Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hle i) (hx i)).trans zero_le_one⟩

/-- The homogeneous asymptotic feasibility cone `{x ∈ ℝ^m_{≥ 0} | ∑ i, c_i x_i ≤ 0}`. -/
def coneSlicePolytope {p m : ℕ} (V : ValenceSchema p m) : Set (Fin m → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin m, linearCoeff V i * x i ≤ 0}

@[simp, grind =]
theorem mem_coneSlicePolytope {p m : ℕ} (V : ValenceSchema p m) {x : Fin m → ℝ} :
    x ∈ coneSlicePolytope V ↔ (∀ i, 0 ≤ x i) ∧ ∑ i : Fin m, linearCoeff V i * x i ≤ 0 := Iff.rfl

/-- `coneSlicePolytope V` is contained in `compositionPolytope V`. -/
theorem coneSlicePolytope_subset_compositionPolytope {p m : ℕ} (V : ValenceSchema p m) :
    coneSlicePolytope V ⊆ compositionPolytope V := fun _ hx ↦
  (mem_compositionPolytope_iff_linearCoeff V).mpr ⟨hx.1, hx.2.trans zero_le_one⟩

/-- The ambient `(m - 1)`-simplex slice `{x ∈ ℝ^m_{≥ 0} | ∑ i, x_i = 1}` in `ℝ^m`. -/
def ambientSimplexSlice (m : ℕ) : Set (Fin m → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin m, x i = 1}

@[simp, grind =]
theorem mem_ambientSimplexSlice {m : ℕ} {x : Fin m → ℝ} :
    x ∈ ambientSimplexSlice m ↔ (∀ i, 0 ≤ x i) ∧ ∑ i : Fin m, x i = 1 := Iff.rfl

/-- Barycentric embedding maps `stdSimplexSet n` into `ambientSimplexSlice (n + 1)`. -/
theorem baryCoord_mem_ambientSimplexSlice {n : ℕ} {u : Fin n → ℝ}
    (hu : u ∈ TauCeti.Hyperboloid.stdSimplexSet n) :
    TauCeti.Hyperboloid.baryCoord u ∈ ambientSimplexSlice (n + 1) :=
  ⟨TauCeti.Hyperboloid.baryCoord_nonneg_of_mem hu, TauCeti.Hyperboloid.sum_baryCoord u⟩

/-- The affine functional `u ↦ ∑ j, linearCoeff V j * baryCoord u j` on `Fin n → ℝ`. -/
noncomputable def coneLinearFun {p n : ℕ} (V : ValenceSchema p (n + 1)) (u : Fin n → ℝ) : ℝ :=
  ∑ j : Fin (n + 1), linearCoeff V j * TauCeti.Hyperboloid.baryCoord u j

/-- Definitional unfolding of `coneLinearFun`. -/
theorem coneLinearFun_def {p n : ℕ} (V : ValenceSchema p (n + 1)) (u : Fin n → ℝ) :
    coneLinearFun V u =
      ∑ j : Fin (n + 1), linearCoeff V j * TauCeti.Hyperboloid.baryCoord u j := rfl

/-- Explicit affine decomposition of `coneLinearFun` in coordinates of `u : Fin n → ℝ`. -/
theorem coneLinearFun_eq_linear {p n : ℕ} (V : ValenceSchema p (n + 1)) (u : Fin n → ℝ) :
    coneLinearFun V u =
      linearCoeff V 0 + ∑ i : Fin n, (linearCoeff V i.succ - linearCoeff V 0) * u i := by
  rw [coneLinearFun, Fin.sum_univ_succ, TauCeti.Hyperboloid.baryCoord_zero]
  simp only [TauCeti.Hyperboloid.baryCoord_succ]
  have hsub : linearCoeff V 0 * (1 - ∑ i : Fin n, u i) =
      linearCoeff V 0 - ∑ i : Fin n, linearCoeff V 0 * u i := by
    rw [mul_sub, mul_one, Finset.mul_sum]
  rw [hsub, sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
  exact congrArg (linearCoeff V 0 + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Affine combination identity for `coneLinearFun V`. -/
theorem coneLinearFun_affine_comb {p n : ℕ} (V : ValenceSchema p (n + 1))
    {a b : ℝ} (hab : a + b = 1) (u v : Fin n → ℝ) :
    coneLinearFun V (a • u + b • v) = a * coneLinearFun V u + b * coneLinearFun V v := by
  simp only [coneLinearFun_eq_linear, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc : a * linearCoeff V 0 + b * linearCoeff V 0 = linearCoeff V 0 := by
    rw [← add_mul, hab, one_mul]
  calc
    linearCoeff V 0 + ∑ i : Fin n, (linearCoeff V i.succ - linearCoeff V 0) * (a * u i + b * v i)
      = (a * linearCoeff V 0 + b * linearCoeff V 0) +
          ∑ i : Fin n, (a * ((linearCoeff V i.succ - linearCoeff V 0) * u i) +
            b * ((linearCoeff V i.succ - linearCoeff V 0) * v i)) := by
          rw [hc]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = a * (linearCoeff V 0 + ∑ i : Fin n, (linearCoeff V i.succ - linearCoeff V 0) * u i) +
          b * (linearCoeff V 0 + ∑ i : Fin n, (linearCoeff V i.succ - linearCoeff V 0) * v i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- `coneLinearFun V` is continuous on `Fin n → ℝ`. -/
theorem continuous_coneLinearFun {p n : ℕ} (V : ValenceSchema p (n + 1)) :
    Continuous (coneLinearFun V) := by
  have hb := TauCeti.Hyperboloid.continuous_baryCoord n
  rw [show coneLinearFun V =
      fun u ↦ ∑ j : Fin (n + 1), linearCoeff V j * TauCeti.Hyperboloid.baryCoord u j from rfl]
  fun_prop

/-- Threshold slice `{u ∈ stdSimplexSet n | coneLinearFun V u ≤ c}` parameterized by `c : ℝ`. -/
def projectedThresholdSlice {p n : ℕ} (V : ValenceSchema p (n + 1)) (c : ℝ) : Set (Fin n → ℝ) :=
  {u ∈ TauCeti.Hyperboloid.stdSimplexSet n | coneLinearFun V u ≤ c}

@[simp, grind =]
theorem mem_projectedThresholdSlice {p n : ℕ} (V : ValenceSchema p (n + 1)) {c : ℝ}
    {u : Fin n → ℝ} :
    u ∈ projectedThresholdSlice V c ↔
      u ∈ TauCeti.Hyperboloid.stdSimplexSet n ∧ coneLinearFun V u ≤ c := Iff.rfl

/-- Full-dimensional projection of the homogeneous cone slice `coneSlicePolytope V ∩ Δ_n` onto
`TauCeti.Hyperboloid.stdSimplexSet n ⊆ ℝ^n`. -/
def projectedConeSimplex {p n : ℕ} (V : ValenceSchema p (n + 1)) : Set (Fin n → ℝ) :=
  {u ∈ TauCeti.Hyperboloid.stdSimplexSet n | coneLinearFun V u ≤ 0}

@[simp, grind =]
theorem mem_projectedConeSimplex {p n : ℕ} (V : ValenceSchema p (n + 1)) {u : Fin n → ℝ} :
    u ∈ projectedConeSimplex V ↔
      u ∈ TauCeti.Hyperboloid.stdSimplexSet n ∧ coneLinearFun V u ≤ 0 := Iff.rfl

/-- `projectedThresholdSlice V 0` equals `projectedConeSimplex V`. -/
theorem projectedThresholdSlice_zero {p n : ℕ} (V : ValenceSchema p (n + 1)) :
    projectedThresholdSlice V 0 = projectedConeSimplex V := rfl

/-- Barycentric correspondence between `projectedConeSimplex V` and
`coneSlicePolytope V ∩ ambientSimplexSlice (n + 1)`. -/
theorem baryCoord_mem_coneSlicePolytope_iff {p n : ℕ} (V : ValenceSchema p (n + 1))
    {u : Fin n → ℝ} (hu : u ∈ TauCeti.Hyperboloid.stdSimplexSet n) :
    TauCeti.Hyperboloid.baryCoord u ∈ coneSlicePolytope V ∩ ambientSimplexSlice (n + 1) ↔
      u ∈ projectedConeSimplex V :=
  ⟨fun ⟨hc, _⟩ ↦ ⟨hu, hc.2⟩,
    fun h ↦ ⟨⟨TauCeti.Hyperboloid.baryCoord_nonneg_of_mem hu, h.2⟩,
      baryCoord_mem_ambientSimplexSlice hu⟩⟩

/-- Full-dimensional projection of the size-`S` scaled valence slice onto `stdSimplexSet n`. -/
noncomputable def projectedValPolytope {p n : ℕ} (V : ValenceSchema p (n + 1)) (S : ℕ) :
    Set (Fin n → ℝ) :=
  {u ∈ TauCeti.Hyperboloid.stdSimplexSet n | coneLinearFun V u ≤ 1 / (S : ℝ)}

@[simp, grind =]
theorem mem_projectedValPolytope {p n : ℕ} (V : ValenceSchema p (n + 1)) {S : ℕ}
    {u : Fin n → ℝ} :
    u ∈ projectedValPolytope V S ↔
      u ∈ TauCeti.Hyperboloid.stdSimplexSet n ∧ coneLinearFun V u ≤ 1 / (S : ℝ) := Iff.rfl

/-- `stdSimplexSet n` is convex over `ℝ`. -/
theorem convex_stdSimplexSet (n : ℕ) : Convex ℝ (TauCeti.Hyperboloid.stdSimplexSet n) := by
  intro u hu v hv a b ha hb hab
  rw [TauCeti.Hyperboloid.mem_stdSimplexSet] at hu hv ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩
  have hsum : (∑ i : Fin n, (a • u + b • v) i) = a * ∑ i, u i + b * ∑ i, v i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum]; nlinarith [hu.2, hv.2]

/-- Every `projectedThresholdSlice V c` is closed in `Fin n → ℝ`. -/
theorem isClosed_projectedThresholdSlice {p n : ℕ} (V : ValenceSchema p (n + 1)) (c : ℝ) :
    IsClosed (projectedThresholdSlice V c) :=
  (TauCeti.Hyperboloid.isClosed_stdSimplexSet n).inter
    (isClosed_le (continuous_coneLinearFun V) continuous_const)

/-- Every `projectedThresholdSlice V c` is compact in `Fin n → ℝ`. -/
theorem isCompact_projectedThresholdSlice {p n : ℕ} (V : ValenceSchema p (n + 1)) (c : ℝ) :
    IsCompact (projectedThresholdSlice V c) :=
  IsCompact.of_isClosed_subset (TauCeti.Hyperboloid.isCompact_stdSimplexSet n)
    (isClosed_projectedThresholdSlice V c) fun _ h ↦ h.1

/-- Every `projectedThresholdSlice V c` is Borel measurable. -/
theorem measurableSet_projectedThresholdSlice {p n : ℕ} (V : ValenceSchema p (n + 1)) (c : ℝ) :
    MeasurableSet (projectedThresholdSlice V c) :=
  (isClosed_projectedThresholdSlice V c).measurableSet

/-- Every `projectedThresholdSlice V c` is convex over `ℝ`. -/
theorem convex_projectedThresholdSlice {p n : ℕ} (V : ValenceSchema p (n + 1)) (c : ℝ) :
    Convex ℝ (projectedThresholdSlice V c) := by
  intro u hu v hv a b ha hb hab
  rw [mem_projectedThresholdSlice] at hu hv ⊢
  refine ⟨convex_stdSimplexSet n hu.1 hv.1 ha hb hab, ?_⟩
  rw [coneLinearFun_affine_comb V hab]
  calc
    a * coneLinearFun V u + b * coneLinearFun V v ≤ a * c + b * c :=
      add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
    _ = c := by linear_combination c * hab

end PolytopeDefs

/-! ### Section 3: Zero-False-Positive Soundness on Connected Multigraphs -/

section GraphSoundness

/-- **Graph Soundness (Abstract Degree-Sum Form)**: if a finite connected multigraph `G` admits a
vertex typing `vtype : V(G) → Fin p` whose per-type degree sums equal `degreeDemand V comp t`,
whose vertex degrees satisfy `G.degree v.1 ≤ V.valence (vtype v)`, and whose edge count equals
`∑ i, comp i`, then `comp` is valence-feasible. -/
theorem isValenceFeasible_of_connected_graph {α β : Type*} {p m : ℕ} (V : ValenceSchema p m)
    (G : Graph α β) [Fintype V(G)] [Finite E(G)] (hconn : G.Connected) (vtype : V(G) → Fin p)
    (comp : Fin m → ℕ)
    (hdeg_sum : ∀ t : Fin p,
      (∑ v ∈ Finset.univ.filter (fun v : V(G) ↦ vtype v = t), G.degree v.1) =
        degreeDemand V comp t)
    (hval : ∀ v : V(G), G.degree v.1 ≤ V.valence (vtype v))
    (hedge : E(G).ncard = ∑ i : Fin m, comp i) :
    IsValenceFeasible V comp := by
  classical
  have hceil : ∀ t : Fin p, ceilDiv (degreeDemand V comp t) (V.valence t) ≤
      (Finset.univ.filter (fun v : V(G) ↦ vtype v = t)).card := fun t ↦ by
    rw [ceilDiv_le_iff (V.valence_pos t), ← hdeg_sum t]
    calc
      ∑ v ∈ Finset.univ.filter (fun v : V(G) ↦ vtype v = t), G.degree v.1
        ≤ ∑ _v ∈ Finset.univ.filter (fun v : V(G) ↦ vtype v = t), V.valence t :=
          Finset.sum_le_sum fun v hv ↦ by
            simpa only [(Finset.mem_filter.mp hv).2] using hval v
      _ = (Finset.univ.filter (fun v : V(G) ↦ vtype v = t)).card * V.valence t := by
          simp [Finset.sum_const, smul_eq_mul]
  have hVsum : ∑ t : Fin p, (Finset.univ.filter (fun v : V(G) ↦ vtype v = t)).card =
      V(G).ncard := by
    rw [← Set.fintypeCard_eq_ncard, ← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _).symm
  have hcyc : V(G).ncard ≤ E(G).ncard + 1 := by
    have hle := G.ncard_vertexSet_le_ncard_edgeSet_add_componentCount
    rwa [Graph.componentCount_eq_one_iff.mpr hconn] at hle
  rw [isValenceFeasible_def]
  exact (Finset.sum_le_sum fun t _ ↦ hceil t).trans (by rw [hVsum, ← hedge]; exact hcyc)

/-- **Soundness (Zero False Positives)**: if `IsZombie V comp`, no finite connected multigraph `G`
can realize `comp` within the valence bounds. -/
theorem soundness_zero_false_positives {α β : Type*} {p m : ℕ} (V : ValenceSchema p m)
    {comp : Fin m → ℕ} (hz : IsZombie V comp) (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    (hconn : G.Connected) (vtype : V(G) → Fin p)
    (hdeg_sum : ∀ t : Fin p,
      (∑ v ∈ Finset.univ.filter (fun v : V(G) ↦ vtype v = t), G.degree v.1) =
        degreeDemand V comp t)
    (hval : ∀ v : V(G), G.degree v.1 ≤ V.valence (vtype v))
    (hedge : E(G).ncard = ∑ i : Fin m, comp i) : False :=
  hz (isValenceFeasible_of_connected_graph V G hconn vtype comp hdeg_sum hval hedge)

/-- Weighted endpoint degree of a vertex `v` in a multigraph `G` with edge bond-order weights
`w : E(G) → ℕ`. -/
noncomputable def weightedEndpointDeg {α β : Type*} (G : Graph α β) [Fintype E(G)]
    (w : E(G) → ℕ) (v : V(G)) : ℕ := by
  classical
  exact let o := Graph.Orientation.ofEdgeEnds G
    ∑ e : E(G), ((if o.head e = v then w e else 0) + (if o.tail e = v then w e else 0))

/-- **Graph Soundness (Bond-Order Weighted Multigraph Form)**: covers single and higher-order
bonds where each edge `e ∈ E(G)` carries a bond order `w e` contributing `V.demandMat t (etype e)`
to vertex type `t`. -/
theorem isValenceFeasible_of_connected_weightedGraph {α β : Type*} {p m : ℕ}
    (V : ValenceSchema p m) (G : Graph α β) [Finite V(G)] [Fintype E(G)] (hconn : G.Connected)
    (vtype : V(G) → Fin p) (etype : E(G) → Fin m) (w : E(G) → ℕ) (comp : Fin m → ℕ)
    (hcomp : ∀ i : Fin m, (Finset.univ.filter (fun e : E(G) ↦ etype e = i)).card = comp i)
    (hlink : ∀ (e : E(G)) (u v : V(G)), G.IsLink e.1 u.1 v.1 → ∀ t : Fin p,
      (if vtype u = t then w e else 0) + (if vtype v = t then w e else 0) =
        V.demandMat t (etype e))
    (hval : ∀ v : V(G), weightedEndpointDeg G w v ≤ V.valence (vtype v)) :
    IsValenceFeasible V comp := by
  classical
  have := Fintype.ofFinite V(G)
  let o := Graph.Orientation.ofEdgeEnds G
  have hedge : E(G).ncard = ∑ i : Fin m, comp i := by
    rw [← Set.fintypeCard_eq_ncard, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := etype) (t := Finset.univ)
        fun _ _ ↦ Finset.mem_univ _]
    exact Finset.sum_congr rfl fun i _ ↦ hcomp i
  have hceil : ∀ t : Fin p, ceilDiv (degreeDemand V comp t) (V.valence t) ≤
      (Finset.univ.filter (fun v : V(G) ↦ vtype v = t)).card := fun t ↦ by
    rw [ceilDiv_le_iff (V.valence_pos t)]
    let S : Finset V(G) := Finset.univ.filter fun v : V(G) ↦ vtype v = t
    have hsum_w : (∑ v ∈ S, weightedEndpointDeg G w v) = ∑ e : E(G), V.demandMat t (etype e) := by
      simp only [weightedEndpointDeg, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := S), Finset.sum_comm (s := S), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hhead : (∑ v ∈ S, if o.head e = v then w e else 0) =
          if o.head e ∈ S then w e else 0 := by
        split_ifs with hs
        · rw [Finset.sum_eq_single (o.head e) (fun _ _ hv ↦ by simp [Ne.symm hv])
            (fun hm ↦ absurd hs hm)]; simp
        · exact Finset.sum_eq_zero fun v hv ↦ by
            simp [show o.head e ≠ v from fun heq ↦ hs (heq ▸ hv)]
      have htail : (∑ v ∈ S, if o.tail e = v then w e else 0) =
          if o.tail e ∈ S then w e else 0 := by
        split_ifs with hs
        · rw [Finset.sum_eq_single (o.tail e) (fun _ _ hv ↦ by simp [Ne.symm hv])
            (fun hm ↦ absurd hs hm)]; simp
        · exact Finset.sum_eq_zero fun v hv ↦ by
            simp [show o.tail e ≠ v from fun heq ↦ hs (heq ▸ hv)]
      rw [hhead, htail, add_comm]
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using
        hlink e (o.tail e) (o.head e) (o.isLink e) t
    have hdem : degreeDemand V comp t = ∑ e : E(G), V.demandMat t (etype e) := by
      rw [degreeDemand_apply, ← Finset.sum_fiberwise (Finset.univ : Finset E(G)) etype
        (fun e ↦ V.demandMat t (etype e))]
      symm; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hconst : (∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ etype e = i),
          V.demandMat t (etype e)) =
          ∑ _e ∈ Finset.univ.filter (fun e : E(G) ↦ etype e = i), V.demandMat t i :=
        Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
      rw [hconst, Finset.sum_const, smul_eq_mul, hcomp i, mul_comm]
    rw [hdem, ← hsum_w]
    calc
      ∑ v ∈ S, weightedEndpointDeg G w v ≤ ∑ _v ∈ S, V.valence t :=
        Finset.sum_le_sum fun v hv ↦ by
          simpa only [(Finset.mem_filter.mp hv).2] using hval v
      _ = S.card * V.valence t := by simp [Finset.sum_const, smul_eq_mul]
  have hVsum : ∑ t : Fin p, (Finset.univ.filter (fun v : V(G) ↦ vtype v = t)).card =
      V(G).ncard := by
    rw [← Set.fintypeCard_eq_ncard, ← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _).symm
  have hcyc : V(G).ncard ≤ E(G).ncard + 1 := by
    have hle := G.ncard_vertexSet_le_ncard_edgeSet_add_componentCount
    rwa [Graph.componentCount_eq_one_iff.mpr hconn] at hle
  rw [isValenceFeasible_def]
  exact (Finset.sum_le_sum fun t _ ↦ hceil t).trans (by rw [hVsum, ← hedge]; exact hcyc)

/-- **Graph Soundness (Edge-Typed Unweighted Realization Form)**: special case `w ≡ 1` of
`isValenceFeasible_of_connected_weightedGraph` using `G.degree`. -/
theorem isValenceFeasible_of_connected_typedGraph {α β : Type*} {p m : ℕ} (V : ValenceSchema p m)
    (G : Graph α β) [Finite V(G)] [Fintype E(G)] (hconn : G.Connected)
    (vtype : V(G) → Fin p) (etype : E(G) → Fin m) (comp : Fin m → ℕ)
    (hcomp : ∀ i : Fin m, (Finset.univ.filter (fun e : E(G) ↦ etype e = i)).card = comp i)
    (hlink : ∀ (e : E(G)) (u w : V(G)), G.IsLink e.1 u.1 w.1 → ∀ t : Fin p,
      (if vtype u = t then 1 else 0) + (if vtype w = t then 1 else 0) = V.demandMat t (etype e))
    (hval : ∀ v : V(G), G.degree v.1 ≤ V.valence (vtype v)) :
    IsValenceFeasible V comp := by
  refine isValenceFeasible_of_connected_weightedGraph V G hconn vtype etype (fun _ ↦ 1) comp
    hcomp hlink fun v ↦ ?_
  classical
  let o := Graph.Orientation.ofEdgeEnds G
  have hdeg : weightedEndpointDeg G (fun _ ↦ 1) v = G.degree v.1 := by
    rw [weightedEndpointDeg, Finset.sum_add_distrib, ← o.indegree_add_outdegree_eq_degree v,
      o.indegree_def, o.outdegree_def, Finset.card_filter, Finset.card_filter]
  exact hdeg ▸ hval v

end GraphSoundness

/-! ### Section 4: Composition Slices, Stars-and-Bars, and Equality Criteria -/

section CountingAndBounds

/-- The finite set of all nonnegative integer compositions `α : Fin m → ℕ` of total size `S`. -/
def compSlice (m S : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (S + 1)).filter fun α ↦ ∑ i : Fin m, α i = S

@[simp, grind =]
theorem mem_compSlice {m S : ℕ} {α : Fin m → ℕ} :
    α ∈ compSlice m S ↔ ∑ i : Fin m, α i = S := by
  rw [compSlice, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  exact Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)).trans_eq h)

/-- Stars-and-bars cardinality of `compSlice m S`: `(compSlice m S).card = Nat.multichoose m S`. -/
theorem card_compSlice_eq_multichoose :
    ∀ m S : ℕ, (compSlice m S).card = Nat.multichoose m S
  | 0, 0 => by
    rw [Nat.multichoose_zero_right, Finset.card_eq_one]
    exact ⟨Fin.elim0, by ext α; simp [Subsingleton.elim α Fin.elim0]⟩
  | 0, S + 1 => by
    rw [Nat.multichoose_zero_succ, Finset.card_eq_zero]; ext α; simp
  | m + 1, 0 => by
    rw [Nat.multichoose_zero_right, Finset.card_eq_one]
    refine ⟨0, by ext α; simp only [mem_compSlice, Finset.mem_singleton, Finset.sum_eq_zero_iff,
      Finset.mem_univ, true_implies]; exact ⟨funext, fun h i ↦ by simp [h]⟩⟩
  | m + 1, S + 1 => by
    rw [Nat.multichoose_succ_succ, ← card_compSlice_eq_multichoose m (S + 1),
      ← card_compSlice_eq_multichoose (m + 1) S]
    let A0 := (compSlice (m + 1) (S + 1)).filter fun α : Fin (m + 1) → ℕ ↦ α 0 = 0
    let Apos := (compSlice (m + 1) (S + 1)).filter fun α : Fin (m + 1) → ℕ ↦ α 0 ≠ 0
    have hsplit : (compSlice (m + 1) (S + 1)).card = A0.card + Apos.card :=
      (Finset.card_filter_add_card_filter_not (fun α : Fin (m + 1) → ℕ ↦ α 0 = 0)).symm
    have hA0 : A0.card = (compSlice m (S + 1)).card := by
      refine Finset.card_bij (fun α _ ↦ Fin.tail α) ?_ ?_ ?_
      · intro α hα; rw [Finset.mem_filter, mem_compSlice] at hα
        rw [mem_compSlice, ← hα.1, Fin.sum_univ_succ, hα.2, zero_add]; rfl
      · intro α₁ hα₁ α₂ hα₂ heq; rw [Finset.mem_filter] at hα₁ hα₂
        ext i; exact Fin.cases (hα₁.2.trans hα₂.2.symm) (fun j ↦ congrFun heq j) i
      · intro β hβ; rw [mem_compSlice] at hβ
        refine ⟨Fin.cons 0 β, Finset.mem_filter.mpr ⟨mem_compSlice.mpr ?_, rfl⟩, by simp⟩
        rw [Fin.sum_univ_succ, Fin.cons_zero, zero_add]; simpa [Fin.cons_succ] using hβ
    have hApos : Apos.card = (compSlice (m + 1) S).card := by
      refine Finset.card_bij (fun α _ i ↦ if i = 0 then α 0 - 1 else α i) ?_ ?_ ?_
      · intro α hα; rw [Finset.mem_filter, mem_compSlice] at hα
        rw [mem_compSlice]; have hs := hα.1; rw [Fin.sum_univ_succ] at hs ⊢
        simp only [↓reduceIte, Fin.succ_ne_zero]; have hpos := Nat.pos_of_ne_zero hα.2; omega
      · intro α₁ hα₁ α₂ hα₂ heq; rw [Finset.mem_filter] at hα₁ hα₂
        ext i; by_cases hi : i = 0
        · subst hi; have h0 := congrFun heq 0; simp only [↓reduceIte] at h0
          have h1 := Nat.pos_of_ne_zero hα₁.2; have h2 := Nat.pos_of_ne_zero hα₂.2; omega
        · simpa [hi] using congrFun heq i
      · intro β hβ; rw [mem_compSlice] at hβ
        refine ⟨fun i ↦ if i = 0 then β 0 + 1 else β i,
          Finset.mem_filter.mpr ⟨mem_compSlice.mpr ?_, by simp⟩, ?_⟩
        · rw [Fin.sum_univ_succ] at hβ ⊢; simp only [↓reduceIte, Fin.succ_ne_zero]; omega
        · ext i; by_cases hi : i = 0 <;> simp [hi]
    rw [hsplit, hA0, hApos]

/-- Stars-and-bars binomial formula for `0 < m`:
`(compSlice m S).card = (S + m - 1).choose (m - 1)`. -/
theorem card_compSlice_eq_choose {m : ℕ} (hm : 0 < m) (S : ℕ) :
    (compSlice m S).card = (S + m - 1).choose (m - 1) := by
  rw [card_compSlice_eq_multichoose, Nat.multichoose_eq,
    show m + S - 1 = S + (m - 1) by omega, Nat.choose_symm_add,
    show S + (m - 1) = S + m - 1 by omega]

/-- The finite set of valence-feasible compositions of size `S`. -/
def feasibleSlice {p m : ℕ} (V : ValenceSchema p m) (S : ℕ) : Finset (Fin m → ℕ) :=
  (compSlice m S).filter fun α ↦ IsValenceFeasible V α

/-- Definitional unfolding of `feasibleSlice`. -/
theorem feasibleSlice_def {p m : ℕ} (V : ValenceSchema p m) (S : ℕ) :
    feasibleSlice V S = (compSlice m S).filter fun α ↦ IsValenceFeasible V α := rfl

@[simp, grind =]
theorem mem_feasibleSlice {p m : ℕ} (V : ValenceSchema p m) {S : ℕ} {α : Fin m → ℕ} :
    α ∈ feasibleSlice V S ↔ ∑ i : Fin m, α i = S ∧ IsValenceFeasible V α := by
  rw [feasibleSlice, Finset.mem_filter, mem_compSlice]

/-- Exact number `E_P^ceil(S)` of valence-feasible compositions of size `S`. -/
def feasibleCount {p m : ℕ} (V : ValenceSchema p m) (S : ℕ) : ℕ := (feasibleSlice V S).card

/-- Definitional unfolding of `feasibleCount`. -/
theorem feasibleCount_def {p m : ℕ} (V : ValenceSchema p m) (S : ℕ) :
    feasibleCount V S = (feasibleSlice V S).card := rfl

/-- The finite set of compositions of size `S` lying in `compositionPolytope V`. -/
noncomputable def linearFeasibleSlice {p m : ℕ} (V : ValenceSchema p m) (S : ℕ) :
    Finset (Fin m → ℕ) := by
  classical
  exact (compSlice m S).filter fun α ↦ (fun i ↦ (α i : ℝ)) ∈ compositionPolytope V

/-- Definitional unfolding of `linearFeasibleSlice`. -/
theorem linearFeasibleSlice_def {p m : ℕ} (V : ValenceSchema p m) (S : ℕ) :
    linearFeasibleSlice V S =
      let _ := Classical.propDecidable
      (compSlice m S).filter fun α ↦ (fun i ↦ (α i : ℝ)) ∈ compositionPolytope V := by
  classical
  ext α
  simp [linearFeasibleSlice]

@[simp, grind =]
theorem mem_linearFeasibleSlice {p m : ℕ} (V : ValenceSchema p m) {S : ℕ} {α : Fin m → ℕ} :
    α ∈ linearFeasibleSlice V S ↔
      ∑ i : Fin m, α i = S ∧ (fun i ↦ (α i : ℝ)) ∈ compositionPolytope V := by
  classical
  simp [linearFeasibleSlice]

/-- Rational characterization of membership in `linearFeasibleSlice`. -/
theorem mem_linearFeasibleSlice_iff_rat {p m : ℕ} (V : ValenceSchema p m) {S : ℕ}
    {α : Fin m → ℕ} :
    α ∈ linearFeasibleSlice V S ↔
      ∑ i : Fin m, α i = S ∧ ∑ i : Fin m, linearCoeffRat V i * (α i : ℚ) ≤ 1 := by
  rw [mem_linearFeasibleSlice, mem_compositionPolytope_iff_linearCoeff]
  refine and_congr_right fun _ ↦ ?_
  have hnn : ∀ i : Fin m, (0 : ℝ) ≤ (α i : ℝ) := fun i ↦ Nat.cast_nonneg _
  simp only [and_iff_right hnn, ← linearCoeffRat_cast]; exact_mod_cast Iff.rfl

/-- Number `E_P^lin(S)` of compositions of size `S` lying in `compositionPolytope V`. -/
noncomputable def linearFeasibleCount {p m : ℕ} (V : ValenceSchema p m) (S : ℕ) : ℕ :=
  (linearFeasibleSlice V S).card

/-- Definitional unfolding of `linearFeasibleCount`. -/
theorem linearFeasibleCount_def {p m : ℕ} (V : ValenceSchema p m) (S : ℕ) :
    linearFeasibleCount V S = (linearFeasibleSlice V S).card := rfl

/-- Number of zombie compositions of size `S`. -/
def zombieCount {p m : ℕ} (V : ValenceSchema p m) (S : ℕ) : ℕ :=
  ((compSlice m S).filter fun α ↦ IsZombie V α).card

/-- Definitional unfolding of `zombieCount`. -/
theorem zombieCount_def {p m : ℕ} (V : ValenceSchema p m) (S : ℕ) :
    zombieCount V S = ((compSlice m S).filter fun α ↦ IsZombie V α).card := rfl

/-- Partition of size-`S` compositions into valence-feasible and zombie compositions. -/
theorem feasibleCount_add_zombieCount {p m : ℕ} (V : ValenceSchema p m) (S : ℕ) :
    feasibleCount V S + zombieCount V S = (compSlice m S).card :=
  Finset.card_filter_add_card_filter_not (fun α ↦ IsValenceFeasible V α)

/-- Exact subtraction formula `zombieCount V S = (S + m - 1).choose (m - 1) - feasibleCount V S`
for `0 < m`. -/
theorem zombieCount_eq_choose_sub {p m : ℕ} (hm : 0 < m) (V : ValenceSchema p m) (S : ℕ) :
    zombieCount V S = (S + m - 1).choose (m - 1) - feasibleCount V S := by
  have h := feasibleCount_add_zombieCount V S; rw [card_compSlice_eq_choose hm S] at h; omega

/-- Finite-size zombie fraction `z(S) = 1 - feasibleCount V S / (compSlice m S).card`. -/
noncomputable def zombieFraction {p m : ℕ} (V : ValenceSchema p m) (S : ℕ) : ℝ :=
  1 - (feasibleCount V S : ℝ) / ((compSlice m S).card : ℝ)

/-- Definitional unfolding of `zombieFraction`. -/
theorem zombieFraction_def {p m : ℕ} (V : ValenceSchema p m) (S : ℕ) :
    zombieFraction V S = 1 - (feasibleCount V S : ℝ) / ((compSlice m S).card : ℝ) := rfl

/-- Explicit binomial formula for `zombieFraction` when `0 < m`. -/
theorem zombieFraction_eq_choose {p m : ℕ} (hm : 0 < m) (V : ValenceSchema p m) (S : ℕ) :
    zombieFraction V S =
      1 - (feasibleCount V S : ℝ) / (((S + m - 1).choose (m - 1) : ℕ) : ℝ) := by
  rw [zombieFraction, card_compSlice_eq_choose hm S]

/-- Asymptotic zombie fraction
`z_∞ = 1 - Vol(projectedConeSimplex V) / Vol(stdSimplexSet n)`. -/
noncomputable def asymptoticZombieFraction {p n : ℕ} (V : ValenceSchema p (n + 1)) : ℝ :=
  1 - MeasureTheory.Measure.real MeasureTheory.volume (projectedConeSimplex V) /
    MeasureTheory.Measure.real MeasureTheory.volume (TauCeti.Hyperboloid.stdSimplexSet n)

/-- Definitional unfolding of `asymptoticZombieFraction`. -/
theorem asymptoticZombieFraction_def {p n : ℕ} (V : ValenceSchema p (n + 1)) :
    asymptoticZombieFraction V =
      1 - MeasureTheory.Measure.real MeasureTheory.volume (projectedConeSimplex V) /
        MeasureTheory.Measure.real MeasureTheory.volume
          (TauCeti.Hyperboloid.stdSimplexSet n) := rfl

/-- Exact ceiling feasibility counts at most the linear-polytope integer slice count. -/
theorem feasibleCount_le_linearFeasibleCount {p m : ℕ} (V : ValenceSchema p m) (S : ℕ) :
    feasibleCount V S ≤ linearFeasibleCount V S := by
  rw [feasibleCount, linearFeasibleCount]
  refine Finset.card_le_card fun α hα ↦ ?_
  rw [mem_feasibleSlice] at hα
  exact (mem_linearFeasibleSlice V).mpr
    ⟨hα.1, natCast_mem_compositionPolytope_of_isValenceFeasible V hα.2⟩

/-- `linearFeasibleCount V S ≤ (S + m - 1).choose (m - 1)` when `0 < m`. -/
theorem linearFeasibleCount_le_choose {p m : ℕ} (hm : 0 < m) (V : ValenceSchema p m) (S : ℕ) :
    linearFeasibleCount V S ≤ (S + m - 1).choose (m - 1) := by
  rw [← card_compSlice_eq_choose hm S]
  classical
  exact Finset.card_filter_le _ _

/-- `feasibleCount V S ≤ (S + m - 1).choose (m - 1)` when `0 < m`. -/
theorem zombie_stars_and_bars_bound {p m : ℕ} (hm : 0 < m) (V : ValenceSchema p m) (S : ℕ) :
    feasibleCount V S ≤ (S + m - 1).choose (m - 1) :=
  (feasibleCount_le_linearFeasibleCount V S).trans (linearFeasibleCount_le_choose hm V S)

/-- If every block satisfies `linearCoeff V i ≤ 0`, every size-`S` composition lies in
`compositionPolytope V`. -/
theorem linearFeasibleCount_eq_multichoose_of_all_nonpos {p m : ℕ} (V : ValenceSchema p m)
    (hle : ∀ i : Fin m, linearCoeff V i ≤ 0) (S : ℕ) :
    linearFeasibleCount V S = Nat.multichoose m S := by
  classical
  rw [linearFeasibleCount, ← card_compSlice_eq_multichoose, linearFeasibleSlice,
    Finset.filter_eq_self.mpr]
  exact fun _ _ ↦ mem_compositionPolytope_of_all_nonpos V hle fun _ ↦ Nat.cast_nonneg _

/-- Single-`S` converse bound: if `linearFeasibleCount V S = Nat.multichoose m S`,
then `(S : ℝ) * linearCoeff V i ≤ 1` for every block `i`. -/
theorem linearCoeff_le_inv_of_linearFeasibleCount_eq {p m : ℕ} (V : ValenceSchema p m) {S : ℕ}
    (heq : linearFeasibleCount V S = Nat.multichoose m S) (i : Fin m) :
    (S : ℝ) * linearCoeff V i ≤ 1 := by
  classical
  have hsub : linearFeasibleSlice V S ⊆ compSlice m S := Finset.filter_subset _ _
  rw [linearFeasibleCount, ← card_compSlice_eq_multichoose] at heq
  have hfull : linearFeasibleSlice V S = compSlice m S := Finset.eq_of_subset_of_card_le hsub heq.ge
  let α : Fin m → ℕ := fun j ↦ if j = i then S else 0
  have hmem : α ∈ linearFeasibleSlice V S := hfull ▸ (mem_compSlice.mpr (by simp [α]))
  have hlin :=
    (mem_compositionPolytope_iff_linearCoeff V).mp ((mem_linearFeasibleSlice V).mp hmem).2
  simpa [α, mul_comm (S : ℝ)] using hlin.2

/-- Exact all-`S` equality characterization for the linear relaxation:
`(∀ S, linearFeasibleCount V S = (S + m - 1).choose (m - 1)) ↔ (∀ i, linearCoeff V i ≤ 0)`
for `0 < m`. -/
theorem linearFeasibleCount_eq_choose_iff_all_nonpos {p m : ℕ} (hm : 0 < m)
    (V : ValenceSchema p m) :
    (∀ S : ℕ, linearFeasibleCount V S = (S + m - 1).choose (m - 1)) ↔
      (∀ i : Fin m, linearCoeff V i ≤ 0) := by
  refine ⟨fun h i ↦ by_contra fun hgt ↦ ?_, fun hle S ↦ ?_⟩
  · push Not at hgt
    obtain ⟨S, hS⟩ := exists_nat_gt (1 / linearCoeff V i)
    let S' := max S 1
    have heq' : linearFeasibleCount V S' = Nat.multichoose m S' := by
      rw [h S', (card_compSlice_eq_choose hm S').symm, card_compSlice_eq_multichoose]
    have hbd := linearCoeff_le_inv_of_linearFeasibleCount_eq V heq' i
    have hmul : 1 < (S' : ℝ) * linearCoeff V i :=
      (div_lt_iff₀ hgt).mp (hS.trans_le (by exact_mod_cast le_max_left S 1))
    linarith
  · rw [← card_compSlice_eq_choose hm S, card_compSlice_eq_multichoose]
    exact linearFeasibleCount_eq_multichoose_of_all_nonpos V hle S

/-- If `feasibleCount V S = (S + m - 1).choose (m - 1)` for all `S`, then
`∀ i, linearCoeff V i ≤ 0`. -/
theorem all_linearCoeff_nonpos_of_forall_feasibleCount_eq_choose {p m : ℕ} (hm : 0 < m)
    (V : ValenceSchema p m) (h : ∀ S : ℕ, feasibleCount V S = (S + m - 1).choose (m - 1)) :
    ∀ i : Fin m, linearCoeff V i ≤ 0 :=
  (linearFeasibleCount_eq_choose_iff_all_nonpos hm V).mp fun S ↦
    le_antisymm (linearFeasibleCount_le_choose hm V S)
      ((h S).symm.trans_le (feasibleCount_le_linearFeasibleCount V S))

/-- When every vertex type has valence `1`, `feasibleCount V S = (S + m - 1).choose (m - 1)` for
all `S` iff `∀ i, linearCoeff V i ≤ 0`. -/
theorem feasibleCount_eq_choose_iff_of_valence_one {p m : ℕ} (hm : 0 < m) (V : ValenceSchema p m)
    (hval : ∀ t : Fin p, V.valence t = 1) :
    (∀ S : ℕ, feasibleCount V S = (S + m - 1).choose (m - 1)) ↔
      (∀ i : Fin m, linearCoeff V i ≤ 0) := by
  have heq_cnt : ∀ S : ℕ, feasibleCount V S = linearFeasibleCount V S := fun S ↦
    le_antisymm (feasibleCount_le_linearFeasibleCount V S) <| by
      rw [linearFeasibleCount, feasibleCount]
      refine Finset.card_le_card fun α hα ↦ ?_
      rw [mem_linearFeasibleSlice] at hα
      refine (mem_feasibleSlice V).mpr ⟨hα.1, isValenceFeasible_of_linear_margin V ?_⟩
      have h0 : (∑ t : Fin p, ((V.valence t : ℝ) - 1) / (V.valence t : ℝ)) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by simp [hval t]
      rw [h0, sub_zero]
      exact ((mem_compositionPolytope_iff_linearCoeff V).mp hα.2).2
  simpa only [heq_cnt] using linearFeasibleCount_eq_choose_iff_all_nonpos hm V

end CountingAndBounds

end Papers.arxiv_2606_21363
