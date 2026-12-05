/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daksh Pandey, "Metric preservation under
   approximate algebraic laws", arXiv:2610.24927, https://arxiv.org/abs/2610.24927. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.TakahashiConvex
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Associativity Obstructions in Metric Averaging and Two-Defect Diameter Bounds

Formalization of the associativity obstructions for weighted averaging operations and the
two-parameter quantitative stability diameter bounds from Daksh Pandey, *Metric preservation under
approximate algebraic laws* (`arXiv:2610.24927v1`), in `namespace Papers.arxiv_2610_24927`.

## Main declarations

* `IsWeightedAvgOp`: predicate asserting positive weights `a, b > 0` with `a + b = 1`,
  idempotence `m x x = x`, and separate `(a, b)`-Lipschitz continuity, with
  `isWeightedAvgOp_def`, `isWeightedAvgOp_iff`, and projection lemmas.
* `eAssocDefect`, `assocDefect`: extended-real and real uniform associativity defects, with
  `eAssocDefect_eq_zero_iff`, `assocDefect_nonneg`, `bddAbove_assocDefect_range`,
  `dist_assoc_le_assocDefect`, `assocDefect_le_iff`, `eAssocDefect_eq_ofReal_assocDefect`, and
  `assocDefect_eq_zero_iff`.
* `dist_left_weightedAvg_eq`, `dist_right_weightedAvg_eq` (and explicit-hypothesis versions
  `dist_left_eq_of_weighted_bounds`, `dist_right_eq_of_weighted_bounds`): forced distance division
  `dist x (m x y) = b * dist x y` and `dist (m x y) y = a * dist x y`.
* `eq_left_of_idem_assoc_snd_lipschitz`, `eq_right_of_idem_assoc_fst_lipschitz`,
  `subsingleton_of_idem_assoc_contractive`, `nonempty_unique_of_idem_assoc_contractive`: collapse
  under exact idempotence, associativity, and strict coordinate contractions.
* `mul_diam_le_assocDefect`, `assocDefect_le_two_mul_diam`, `associativity_obstruction_bounds`,
  `associativity_obstruction_bounds_of_bounds`: sharp bounds
  `a * b * diam M ≤ assocDefect m ≤ 2 * a * b * diam M`.
* `boundedSpace_coe_of_isBounded`, `diam_univ_subtype`, `normedConvexAvg`,
  `isWeightedAvgOp_normedConvexAvg`, `assocDefect_normedConvexAvg_eq`, `diam_univ_unitInterval`,
  `assocDefect_normedConvexAvg_unitInterval`: lower sharpness on nonempty bounded convex subsets of
  real seminormed spaces and on `[0, 1]`.
* `UnitMetricTripod`, `tripodMidpoint`, `diam_univ_unitMetricTripod`,
  `isWeightedAvgOp_tripodMidpoint`, `assocDefect_tripodMidpoint`,
  `assocDefect_tripodMidpoint_eq_two_mul`, and the diameter-one scaled variant `HalfMetricTripod`,
  `halfTripodMidpoint`, `diam_univ_halfMetricTripod`, `isWeightedAvgOp_halfTripodMidpoint`,
  `assocDefect_halfTripodMidpoint`, `assocDefect_halfTripodMidpoint_eq_two_mul`: upper sharpness
  for `a = b = 1 / 2` via geodesic midpoint interpolation on bounded metric tripods.
* `robust_dist_left_le`, `robust_dist_right_le`, `boundedSpace_of_two_defects`, `robust_diam_le`,
  `robust_diam_le_of_assocDefect`, `robust_diam_le_normalized`,
  `robust_diam_le_normalized_of_assocDefect`, `two_parameter_frontier_half`, `constHalfOp`,
  `assocDefect_constHalfOp`, `dist_constHalfOp_le`, `dist_constHalfOp_self_le`: two-defect
  diameter bounds under approximate idempotence and approximate associativity, together with the
  constant midpoint benchmark on `[0, 1]`.

## Source correspondence

* `main.tex` (`arXiv:2610.24927v1`):
  - Section 4 (`\label{sec:obstructions}`): `\label{eq:weights}`–`\label{eq:associativity-defect}`,
    Lemma 4.1 (`\label{lem:division-of-distance}`, `\label{eq:division-of-distance}`),
    Proposition 4.2 (`\label{prop:strict-assoc-collapse}`),
    Theorem 4.3 (`\label{thm:associativity-obstruction}`, `\label{eq:sharp-associativity-bounds}`).
  - Section 6.1–6.2: `\label{eq:approx-weights}`–`\label{eq:approx-associativity}`,
    Proposition 6.1 (`\label{prop:robust-diameter}`, `\label{eq:robust-left}`,
    `\label{eq:robust-right}`, `\label{eq:robust-diameter-general}`,
    `\label{eq:robust-diameter-normalized}`),
    Remark 6.2 (`\label{rem:two-parameter-frontier}`).
-/

@[expose] public section

namespace Papers.arxiv_2610_24927

open Metric Set
open scoped ENNReal

/-! ### Weighted Averaging Operations and Uniform Associativity Defect -/

section WeightedAvgDefs

variable {M : Type*} [PseudoMetricSpace M]

/-- A binary operation `m : M → M → M` is a weighted averaging operation with weights `a, b : ℝ`
if `0 < a`, `0 < b`, `a + b = 1`, `m` is idempotent (`m x x = x`), and `m` satisfies the
coordinatewise Lipschitz bound `dist (m x y) (m x' y') ≤ a * dist x x' + b * dist y y'`. -/
def IsWeightedAvgOp (a b : ℝ) (m : M → M → M) : Prop :=
  0 < a ∧ 0 < b ∧ a + b = 1 ∧ (∀ x : M, m x x = x) ∧
    ∀ x y x' y' : M, dist (m x y) (m x' y') ≤ a * dist x x' + b * dist y y'

/-- Definitional unfolding of `IsWeightedAvgOp`. -/
theorem isWeightedAvgOp_def (a b : ℝ) (m : M → M → M) :
    IsWeightedAvgOp a b m =
      (0 < a ∧ 0 < b ∧ a + b = 1 ∧ (∀ x : M, m x x = x) ∧
        ∀ x y x' y' : M, dist (m x y) (m x' y') ≤ a * dist x x' + b * dist y y') :=
  rfl

/-- Logical characterization of `IsWeightedAvgOp`. -/
@[simp, grind =]
theorem isWeightedAvgOp_iff {a b : ℝ} {m : M → M → M} :
    IsWeightedAvgOp a b m ↔
      0 < a ∧ 0 < b ∧ a + b = 1 ∧ (∀ x : M, m x x = x) ∧
        ∀ x y x' y' : M, dist (m x y) (m x' y') ≤ a * dist x x' + b * dist y y' :=
  Iff.rfl

namespace IsWeightedAvgOp

variable {a b : ℝ} {m : M → M → M}

/-- Positivity of the first coordinate weight `a`. -/
theorem a_pos (hm : IsWeightedAvgOp a b m) : 0 < a := hm.1

/-- Positivity of the second coordinate weight `b`. -/
theorem b_pos (hm : IsWeightedAvgOp a b m) : 0 < b := hm.2.1

/-- Normalization `a + b = 1` of the coordinate weights. -/
theorem add_eq_one (hm : IsWeightedAvgOp a b m) : a + b = 1 := hm.2.2.1

/-- Idempotence `m x x = x` of a weighted averaging operation. -/
theorem idem (hm : IsWeightedAvgOp a b m) (x : M) : m x x = x := hm.2.2.2.1 x

/-- Coordinatewise Lipschitz bound `dist (m x y) (m x' y') ≤ a * dist x x' + b * dist y y'`. -/
theorem dist_le (hm : IsWeightedAvgOp a b m) (x y x' y' : M) :
    dist (m x y) (m x' y') ≤ a * dist x x' + b * dist y y' :=
  hm.2.2.2.2 x y x' y'

end IsWeightedAvgOp

/-- Extended-real uniform associativity defect
`⨆ x y z, edist (m (m x y) z) (m x (m y z))` in `ℝ≥0∞`, valid even on unbounded spaces. -/
noncomputable def eAssocDefect (m : M → M → M) : ℝ≥0∞ :=
  ⨆ (x : M) (y : M) (z : M), edist (m (m x y) z) (m x (m y z))

/-- Definitional unfolding of `eAssocDefect`. -/
theorem eAssocDefect_def (m : M → M → M) :
    eAssocDefect m = ⨆ (x : M) (y : M) (z : M), edist (m (m x y) z) (m x (m y z)) :=
  rfl

/-- Real-valued uniform associativity defect
`sSup (Set.range fun p : M × M × M ↦ dist (m (m p.1 p.2.1) p.2.2) (m p.1 (m p.2.1 p.2.2)))`. -/
noncomputable def assocDefect (m : M → M → M) : ℝ :=
  sSup (Set.range fun p : M × M × M ↦ dist (m (m p.1 p.2.1) p.2.2) (m p.1 (m p.2.1 p.2.2)))

/-- Definitional unfolding of `assocDefect`. -/
theorem assocDefect_def (m : M → M → M) :
    assocDefect m =
      sSup (Set.range fun p : M × M × M ↦
        dist (m (m p.1 p.2.1) p.2.2) (m p.1 (m p.2.1 p.2.2))) :=
  rfl

/-- The real uniform associativity defect is always nonnegative. -/
theorem assocDefect_nonneg (m : M → M → M) : 0 ≤ assocDefect m :=
  Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ dist_nonneg)

end WeightedAvgDefs

section AssocDefectAPI

/-- On a metric space (possibly unbounded), `eAssocDefect m = 0` if and only if `m` is strictly
associative. -/
theorem eAssocDefect_eq_zero_iff {M : Type*} [MetricSpace M] (m : M → M → M) :
    eAssocDefect m = 0 ↔ ∀ x y z : M, m (m x y) z = m x (m y z) := by
  refine ⟨fun h x y z ↦ edist_eq_zero.mp (le_antisymm ?_ bot_le), fun h ↦ ?_⟩
  · rw [← h]
    exact le_iSup_of_le x (le_iSup_of_le y
      (le_iSup (fun z' ↦ edist (m (m x y) z') (m x (m y z'))) z))
  · exact le_antisymm
      (iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun z ↦ by rw [h x y z, edist_self]) bot_le

variable {M : Type*} [PseudoMetricSpace M] [BoundedSpace M]

/-- On a bounded pseudometric space, the range of associator distances is bounded above. -/
theorem bddAbove_assocDefect_range (m : M → M → M) :
    BddAbove (Set.range fun p : M × M × M ↦
      dist (m (m p.1 p.2.1) p.2.2) (m p.1 (m p.2.1 p.2.2))) := by
  obtain ⟨C, hC⟩ := Metric.boundedSpace_iff.mp ‹BoundedSpace M›
  refine ⟨C, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact hC _ _

/-- On a bounded pseudometric space, every associator distance is bounded by `assocDefect m`. -/
theorem dist_assoc_le_assocDefect (m : M → M → M) (x y z : M) :
    dist (m (m x y) z) (m x (m y z)) ≤ assocDefect m :=
  le_csSup (bddAbove_assocDefect_range m) ⟨(x, y, z), rfl⟩

/-- On a nonempty bounded pseudometric space, `assocDefect m ≤ α` if and only if every associator
distance is at most `α`. -/
theorem assocDefect_le_iff [Nonempty M] (m : M → M → M) {α : ℝ} :
    assocDefect m ≤ α ↔ ∀ x y z : M, dist (m (m x y) z) (m x (m y z)) ≤ α := by
  refine ⟨fun h x y z ↦ (dist_assoc_le_assocDefect m x y z).trans h, fun h ↦ ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  exact h p.1 p.2.1 p.2.2

/-- On a nonempty bounded pseudometric space, `eAssocDefect m = ENNReal.ofReal (assocDefect m)`. -/
theorem eAssocDefect_eq_ofReal_assocDefect [Nonempty M] (m : M → M → M) :
    eAssocDefect m = ENNReal.ofReal (assocDefect m) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun z ↦ ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (dist_assoc_le_assocDefect m x y z)
  · obtain ⟨C, hC⟩ := Metric.boundedSpace_iff.mp ‹BoundedSpace M›
    have hle : eAssocDefect m ≤ ENNReal.ofReal C := by
      refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun z ↦ ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hC _ _)
    have htop : eAssocDefect m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    rw [ENNReal.ofReal_le_iff_le_toReal htop]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨⟨x, y, z⟩, rfl⟩
    dsimp only
    rw [dist_edist]
    exact ENNReal.toReal_mono htop (le_iSup_of_le x (le_iSup_of_le y
      (le_iSup (fun z' ↦ edist (m (m x y) z') (m x (m y z'))) z)))

end AssocDefectAPI

/-- On a nonempty bounded metric space, `assocDefect m = 0` if and only if `m` is strictly
associative. -/
theorem assocDefect_eq_zero_iff {M : Type*} [MetricSpace M] [Nonempty M] [BoundedSpace M]
    (m : M → M → M) :
    assocDefect m = 0 ↔ ∀ x y z : M, m (m x y) z = m x (m y z) := by
  refine ⟨fun h x y z ↦ ?_, fun h ↦ ?_⟩
  · exact eq_of_dist_eq_zero (le_antisymm (h ▸ dist_assoc_le_assocDefect m x y z) dist_nonneg)
  · exact le_antisymm ((assocDefect_le_iff m).mpr fun x y z ↦ by rw [h x y z, dist_self])
      (assocDefect_nonneg m)

/-! ### Forced Division of Distance -/

section DivisionOfDistance

variable {M : Type*} [PseudoMetricSpace M]

private theorem dist_division_aux {a b : ℝ} {m : M → M → M} (hidem : ∀ x : M, m x x = x)
    (hlip : ∀ x y x' y' : M, dist (m x y) (m x' y') ≤ a * dist x x' + b * dist y y')
    (x y : M) :
    dist x (m x y) ≤ b * dist x y ∧ dist (m x y) y ≤ a * dist x y := by
  have h1 : dist x (m x y) ≤ b * dist x y := by
    calc dist x (m x y) = dist (m x x) (m x y) := by rw [hidem]
      _ ≤ a * dist x x + b * dist x y := hlip x x x y
      _ = b * dist x y := by rw [dist_self, mul_zero, zero_add]
  have h2 : dist (m x y) y ≤ a * dist x y := by
    calc dist (m x y) y = dist (m x y) (m y y) := by rw [hidem]
      _ ≤ a * dist x y + b * dist y y := hlip x y y y
      _ = a * dist x y := by rw [dist_self, mul_zero, add_zero]
  exact ⟨h1, h2⟩

/-- Explicit-hypothesis form of the left distance-division identity `dist x (m x y) = b * dist x y`
under idempotence and separate `(a, b)`-Lipschitz continuity with `a + b = 1`. -/
theorem dist_left_eq_of_weighted_bounds {a b : ℝ} {m : M → M → M}
    (hab : a + b = 1) (hidem : ∀ x : M, m x x = x)
    (hlip : ∀ x y x' y' : M, dist (m x y) (m x' y') ≤ a * dist x x' + b * dist y y')
    (x y : M) :
    dist x (m x y) = b * dist x y := by
  obtain ⟨h1, h2⟩ := dist_division_aux hidem hlip x y
  have htri : dist x y ≤ dist x (m x y) + dist (m x y) y := dist_triangle x (m x y) y
  have hsum : b * dist x y + a * dist x y = dist x y := by
    rw [← add_mul, add_comm, hab, one_mul]
  linarith

/-- Explicit-hypothesis form of the right distance-division identity `dist (m x y) y = a * dist x y`
under idempotence and separate `(a, b)`-Lipschitz continuity with `a + b = 1`. -/
theorem dist_right_eq_of_weighted_bounds {a b : ℝ} {m : M → M → M}
    (hab : a + b = 1) (hidem : ∀ x : M, m x x = x)
    (hlip : ∀ x y x' y' : M, dist (m x y) (m x' y') ≤ a * dist x x' + b * dist y y')
    (x y : M) :
    dist (m x y) y = a * dist x y := by
  obtain ⟨h1, h2⟩ := dist_division_aux hidem hlip x y
  have htri : dist x y ≤ dist x (m x y) + dist (m x y) y := dist_triangle x (m x y) y
  have hsum : b * dist x y + a * dist x y = dist x y := by
    rw [← add_mul, add_comm, hab, one_mul]
  linarith

/-- Left distance-division identity `dist x (m x y) = b * dist x y` for any weighted averaging
operation `IsWeightedAvgOp a b m`. -/
theorem dist_left_weightedAvg_eq {a b : ℝ} {m : M → M → M}
    (hm : IsWeightedAvgOp a b m) (x y : M) :
    dist x (m x y) = b * dist x y :=
  dist_left_eq_of_weighted_bounds hm.add_eq_one hm.idem hm.dist_le x y

/-- Right distance-division identity `dist (m x y) y = a * dist x y` for any weighted averaging
operation `IsWeightedAvgOp a b m`. -/
theorem dist_right_weightedAvg_eq {a b : ℝ} {m : M → M → M}
    (hm : IsWeightedAvgOp a b m) (x y : M) :
    dist (m x y) y = a * dist x y :=
  dist_right_eq_of_weighted_bounds hm.add_eq_one hm.idem hm.dist_le x y

end DivisionOfDistance

/-! ### Exact Structural Incompatibilities -/

section StrictAssocCollapse

variable {M : Type*} [MetricSpace M]

/-- If `m` is idempotent, associative, and strictly `b`-Lipschitz in its second argument with
`b < 1`, then `m x y = x` for all `x, y : M`. -/
theorem eq_left_of_idem_assoc_snd_lipschitz {m : M → M → M} {b : ℝ}
    (hidem : ∀ x : M, m x x = x) (hassoc : ∀ x y z : M, m (m x y) z = m x (m y z))
    (hb : b < 1) (hlip : ∀ x y y' : M, dist (m x y) (m x y') ≤ b * dist y y') (x y : M) :
    m x y = x := by
  have hmp : m x (m x y) = m x y := by rw [← hassoc, hidem]
  have hle : dist (m x y) x ≤ b * dist (m x y) x := by
    calc dist (m x y) x = dist (m x (m x y)) (m x x) := by rw [hmp, hidem]
      _ ≤ b * dist (m x y) x := hlip x (m x y) x
  exact eq_of_dist_eq_zero
    (le_antisymm (by nlinarith [dist_nonneg (x := m x y) (y := x)]) dist_nonneg)

/-- If `m` is idempotent, associative, and strictly `a`-Lipschitz in its first argument with
`a < 1`, then `m x y = y` for all `x, y : M`. -/
theorem eq_right_of_idem_assoc_fst_lipschitz {m : M → M → M} {a : ℝ}
    (hidem : ∀ x : M, m x x = x) (hassoc : ∀ x y z : M, m (m x y) z = m x (m y z))
    (ha : a < 1) (hlip : ∀ x x' y : M, dist (m x y) (m x' y) ≤ a * dist x x') (x y : M) :
    m x y = y := by
  have hmp : m (m x y) y = m x y := by rw [hassoc, hidem]
  have hle : dist (m x y) y ≤ a * dist (m x y) y := by
    calc dist (m x y) y = dist (m (m x y) y) (m y y) := by rw [hmp, hidem]
      _ ≤ a * dist (m x y) y := hlip (m x y) y y
  exact eq_of_dist_eq_zero
    (le_antisymm (by nlinarith [dist_nonneg (x := m x y) (y := y)]) dist_nonneg)

/-- If `m` is idempotent, associative, and strictly contractive in both coordinates (`a < 1` and
`b < 1`), then `M` is a subsingleton. -/
theorem subsingleton_of_idem_assoc_contractive {m : M → M → M} {a b : ℝ}
    (hidem : ∀ x : M, m x x = x) (hassoc : ∀ x y z : M, m (m x y) z = m x (m y z))
    (ha : a < 1) (hb : b < 1)
    (hlip₁ : ∀ x x' y : M, dist (m x y) (m x' y) ≤ a * dist x x')
    (hlip₂ : ∀ x y y' : M, dist (m x y) (m x y') ≤ b * dist y y') :
    Subsingleton M :=
  ⟨fun x y ↦
    (eq_left_of_idem_assoc_snd_lipschitz hidem hassoc hb hlip₂ x y).symm.trans
      (eq_right_of_idem_assoc_fst_lipschitz hidem hassoc ha hlip₁ x y)⟩

/-- If `M` is nonempty and admits an idempotent associative operation that is strictly contractive
in both coordinates, then `M` is a singleton (`Nonempty (Unique M)`). -/
theorem nonempty_unique_of_idem_assoc_contractive [Nonempty M] {m : M → M → M} {a b : ℝ}
    (hidem : ∀ x : M, m x x = x) (hassoc : ∀ x y z : M, m (m x y) z = m x (m y z))
    (ha : a < 1) (hb : b < 1)
    (hlip₁ : ∀ x x' y : M, dist (m x y) (m x' y) ≤ a * dist x x')
    (hlip₂ : ∀ x y y' : M, dist (m x y) (m x y') ≤ b * dist y y') :
    Nonempty (Unique M) := by
  have hsub : Subsingleton M :=
    subsingleton_of_idem_assoc_contractive hidem hassoc ha hb hlip₁ hlip₂
  exact ⟨⟨⟨Classical.arbitrary M⟩, fun x ↦ hsub.elim x _⟩⟩

end StrictAssocCollapse

/-! ### Sharp Associativity-Defect Bounds -/

section ObstructionBounds

variable {M : Type*} [PseudoMetricSpace M] [BoundedSpace M]

/-- Lower associativity-defect bound `a * b * Metric.diam (Set.univ : Set M) ≤ assocDefect m` for
any weighted averaging operation on a bounded metric space. -/
theorem mul_diam_le_assocDefect {a b : ℝ} {m : M → M → M} (hm : IsWeightedAvgOp a b m) :
    a * b * Metric.diam (Set.univ : Set M) ≤ assocDefect m := by
  have habpos : 0 < a * b := mul_pos hm.a_pos hm.b_pos
  have hpair : ∀ x y : M, dist x y ≤ assocDefect m / (a * b) := by
    intro x y
    rw [le_div_iff₀ habpos, mul_comm _ (a * b)]
    have hid : a * b * dist x y = dist (m (m x x) y) (m x (m x y)) := by
      rw [hm.idem, dist_comm (m x y) (m x (m x y)), dist_right_weightedAvg_eq hm x (m x y),
        dist_left_weightedAvg_eq hm x y]
      ring
    rw [hid]
    exact dist_assoc_le_assocDefect m x x y
  have hdiam : Metric.diam (Set.univ : Set M) ≤ assocDefect m / (a * b) :=
    Metric.diam_le_of_forall_dist_le (div_nonneg (assocDefect_nonneg m) habpos.le)
      fun x _ y _ ↦ hpair x y
  rwa [← le_div_iff₀' habpos]

variable [Nonempty M]

/-- Upper associativity-defect bound `assocDefect m ≤ 2 * a * b * Metric.diam (Set.univ : Set M)`
for any weighted averaging operation on a nonempty bounded metric space. -/
theorem assocDefect_le_two_mul_diam {a b : ℝ} {m : M → M → M} (hm : IsWeightedAvgOp a b m) :
    assocDefect m ≤ 2 * a * b * Metric.diam (Set.univ : Set M) := by
  rw [assocDefect_le_iff]
  intro x y z
  have htri : dist (m (m x y) z) (m x (m y z)) ≤
      dist (m (m x y) z) (m x z) + dist (m x z) (m x (m y z)) :=
    dist_triangle _ (m x z) _
  have hleft : dist (m (m x y) z) (m x z) ≤ a * b * dist x y := by
    calc dist (m (m x y) z) (m x z)
        ≤ a * dist (m x y) x + b * dist z z := hm.dist_le (m x y) z x z
      _ = a * dist x (m x y) := by rw [dist_self, mul_zero, add_zero, dist_comm]
      _ = a * (b * dist x y) := by rw [dist_left_weightedAvg_eq hm x y]
      _ = a * b * dist x y := (mul_assoc a b _).symm
  have hright : dist (m x z) (m x (m y z)) ≤ a * b * dist y z := by
    calc dist (m x z) (m x (m y z))
        ≤ a * dist x x + b * dist z (m y z) := hm.dist_le x z x (m y z)
      _ = b * dist (m y z) z := by rw [dist_self, mul_zero, zero_add, dist_comm]
      _ = b * (a * dist y z) := by rw [dist_right_weightedAvg_eq hm y z]
      _ = a * b * dist y z := by ring
  have habnn : 0 ≤ a * b := (mul_pos hm.a_pos hm.b_pos).le
  have hdx : dist x y ≤ Metric.diam (Set.univ : Set M) :=
    Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (Set.mem_univ x) (Set.mem_univ y)
  have hdz : dist y z ≤ Metric.diam (Set.univ : Set M) :=
    Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (Set.mem_univ y) (Set.mem_univ z)
  calc dist (m (m x y) z) (m x (m y z))
      ≤ a * b * dist x y + a * b * dist y z := htri.trans (add_le_add hleft hright)
    _ ≤ a * b * Metric.diam (Set.univ : Set M) + a * b * Metric.diam (Set.univ : Set M) :=
      add_le_add (mul_le_mul_of_nonneg_left hdx habnn) (mul_le_mul_of_nonneg_left hdz habnn)
    _ = 2 * a * b * Metric.diam (Set.univ : Set M) := by ring

/-- Combined two-sided associativity obstruction bounds
`a * b * Metric.diam (Set.univ : Set M) ≤ assocDefect m` and
`assocDefect m ≤ 2 * a * b * Metric.diam (Set.univ : Set M)`. -/
theorem associativity_obstruction_bounds {a b : ℝ} {m : M → M → M}
    (hm : IsWeightedAvgOp a b m) :
    a * b * Metric.diam (Set.univ : Set M) ≤ assocDefect m ∧
      assocDefect m ≤ 2 * a * b * Metric.diam (Set.univ : Set M) :=
  ⟨mul_diam_le_assocDefect hm, assocDefect_le_two_mul_diam hm⟩

/-- Explicit-hypothesis form of the two-sided associativity obstruction bounds. -/
theorem associativity_obstruction_bounds_of_bounds {a b : ℝ} {m : M → M → M}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hidem : ∀ x : M, m x x = x)
    (hlip : ∀ x y x' y' : M, dist (m x y) (m x' y') ≤ a * dist x x' + b * dist y y') :
    a * b * Metric.diam (Set.univ : Set M) ≤ assocDefect m ∧
      assocDefect m ≤ 2 * a * b * Metric.diam (Set.univ : Set M) :=
  associativity_obstruction_bounds ⟨ha, hb, hab, hidem, hlip⟩

end ObstructionBounds

/-! ### Lower Sharpness on Normed Convex Subsets -/

section LowerSharpness

/-- Any bounded subset `s` of a pseudometric space gives a `BoundedSpace` subtype. -/
theorem boundedSpace_coe_of_isBounded {M : Type*} [PseudoMetricSpace M] {s : Set M}
    (hs : Bornology.IsBounded s) : BoundedSpace s :=
  hs.boundedSpace_val

/-- The diameter of `Set.univ` in the subtype `s` equals the diameter of `s` in the ambient
pseudometric space. -/
theorem diam_univ_subtype {M : Type*} [PseudoMetricSpace M] (s : Set M) :
    Metric.diam (Set.univ : Set s) = Metric.diam s := by
  have hiso : Isometry ((↑) : s → M) := isometry_subtype_coe
  rw [← hiso.diam_range, Subtype.range_coe]

/-- Weighted affine average `(x, y) ↦ a • x + b • y` restricted to a convex subset `K` of a real
seminormed space. -/
def normedConvexAvg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hKconv : Convex ℝ K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x y : K) : K :=
  ⟨a • x.1 + b • y.1, hKconv x.2 y.2 ha hb hab⟩

/-- Definitional unfolding of `normedConvexAvg`. -/
theorem normedConvexAvg_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hKconv : Convex ℝ K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x y : K) :
    normedConvexAvg hKconv ha hb hab x y = ⟨a • x.1 + b • y.1, hKconv x.2 y.2 ha hb hab⟩ :=
  rfl

/-- Ambient value of `normedConvexAvg`. -/
@[simp, grind =]
theorem coe_normedConvexAvg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hKconv : Convex ℝ K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x y : K) :
    (normedConvexAvg hKconv ha hb hab x y : E) = a • (x : E) + b • (y : E) :=
  rfl

/-- Weighted affine averaging on any convex subset `K` of a real seminormed space satisfies
`IsWeightedAvgOp a b` whenever `0 < a`, `0 < b`, and `a + b = 1`. -/
theorem isWeightedAvgOp_normedConvexAvg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hKconv : Convex ℝ K) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    IsWeightedAvgOp a b (normedConvexAvg hKconv ha.le hb.le hab) := by
  refine ⟨ha, hb, hab, fun x ↦ Subtype.ext ?_, fun x y x' y' ↦ ?_⟩
  · simp only [coe_normedConvexAvg]
    rw [← add_smul, hab, one_smul]
  · change dist (a • (x : E) + b • (y : E)) (a • (x' : E) + b • (y' : E)) ≤
      a * dist (x : E) (x' : E) + b * dist (y : E) (y' : E)
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show (a • (x : E) + b • (y : E)) - (a • (x' : E) + b • (y' : E)) =
        a • ((x : E) - (x' : E)) + b • ((y : E) - (y' : E)) by
        rw [smul_sub, smul_sub]; abel]
    calc ‖a • ((x : E) - (x' : E)) + b • ((y : E) - (y' : E))‖
        ≤ ‖a • ((x : E) - (x' : E))‖ + ‖b • ((y : E) - (y' : E))‖ := norm_add_le _ _
      _ = a * ‖(x : E) - (x' : E)‖ + b * ‖(y : E) - (y' : E)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]

/-- Lower sharpness: on any nonempty bounded convex subset `K` of a real seminormed space, the
weighted affine average `normedConvexAvg` achieves exact associativity defect
`a * b * Metric.diam (Set.univ : Set K)`. -/
theorem assocDefect_normedConvexAvg_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hKne : K.Nonempty) (hKbdd : Bornology.IsBounded K) (hKconv : Convex ℝ K)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    assocDefect (normedConvexAvg hKconv ha.le hb.le hab) =
      a * b * Metric.diam (Set.univ : Set K) := by
  have hne : Nonempty K := hKne.to_subtype
  have hbdd : BoundedSpace K := boundedSpace_coe_of_isBounded hKbdd
  have hm : IsWeightedAvgOp a b (normedConvexAvg hKconv ha.le hb.le hab) :=
    isWeightedAvgOp_normedConvexAvg hKconv ha hb hab
  refine le_antisymm ?_ (mul_diam_le_assocDefect hm)
  rw [assocDefect_le_iff]
  intro x y z
  have ha1 : a * a - a = -(a * b) := by nlinarith [hab]
  have hb1 : b - b * b = a * b := by nlinarith [hab]
  have hdiff : ((normedConvexAvg hKconv ha.le hb.le hab
      (normedConvexAvg hKconv ha.le hb.le hab x y) z : K) : E) -
      ((normedConvexAvg hKconv ha.le hb.le hab x
      (normedConvexAvg hKconv ha.le hb.le hab y z) : K) : E) =
      (a * b) • ((z : E) - (x : E)) := by
    simp only [coe_normedConvexAvg, smul_add, smul_smul]
    have hy : (b * a) • (y : E) = (a * b) • (y : E) := by rw [mul_comm]
    calc (a * a) • (x : E) + (a * b) • (y : E) + b • (z : E) -
          (a • (x : E) + ((b * a) • (y : E) + (b * b) • (z : E)))
        = (a * a - a) • (x : E) + (b - b * b) • (z : E) := by
          rw [hy, sub_smul, sub_smul]; abel
      _ = -(a * b) • (x : E) + (a * b) • (z : E) := by rw [ha1, hb1, neg_smul]
      _ = (a * b) • ((z : E) - (x : E)) := by rw [smul_sub, neg_smul]; abel
  have hdist : dist (normedConvexAvg hKconv ha.le hb.le hab
      (normedConvexAvg hKconv ha.le hb.le hab x y) z)
      (normedConvexAvg hKconv ha.le hb.le hab x
      (normedConvexAvg hKconv ha.le hb.le hab y z)) = a * b * dist z x := by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hdiff, norm_smul,
      Real.norm_of_nonneg (mul_pos ha hb).le]
  rw [hdist]
  exact mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (Set.mem_univ z) (Set.mem_univ x))
    (mul_pos ha hb).le

/-- The closed unit interval `Set.Icc (0 : ℝ) 1` has diameter `1`. -/
theorem diam_univ_unitInterval :
    Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = 1 := by
  rw [diam_univ_subtype, Real.diam_Icc zero_le_one, sub_zero]

/-- On `Set.Icc (0 : ℝ) 1`, weighted affine averaging attains associativity defect `a * b`. -/
theorem assocDefect_normedConvexAvg_unitInterval {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    assocDefect (normedConvexAvg (convex_Icc (0 : ℝ) 1) ha.le hb.le hab) = a * b := by
  rw [assocDefect_normedConvexAvg_eq ⟨0, left_mem_Icc.mpr zero_le_one⟩ (Metric.isBounded_Icc 0 1)
    (convex_Icc (0 : ℝ) 1) ha hb hab, diam_univ_unitInterval, mul_one]

end LowerSharpness

/-! ### Upper Sharpness on Metric Tripods -/

section UpperSharpness

private noncomputable def tripodHalf : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private lemma tripodHalf_val : (tripodHalf : ℝ) = 1 / 2 := rfl

private lemma one_sub_tripodHalf_val : 1 - (tripodHalf : ℝ) = 1 / 2 := by norm_num [tripodHalf_val]

private lemma eq_ray_half_of_dist_origin_ray {b : Fin 3} {s : ℝ} (hs : 0 < s) {p : MetricTripod}
    (hp₁ : dist MetricTripod.origin p = s / 2)
    (hp₂ : dist (MetricTripod.ray b s hs) p = s / 2) :
    p = MetricTripod.ray b (s / 2) (half_pos hs) := by
  cases p with
  | origin => rw [dist_self] at hp₁; linarith
  | ray c q hq =>
    rw [MetricTripod.dist_origin_ray] at hp₁
    by_cases hcb : b = c
    · subst hcb; subst hp₁; rfl
    · rw [MetricTripod.dist_ray_ray_ne hcb] at hp₂; linarith

private lemma eq_ray_sub_half_of_dist_ray_ray_ne {a b : Fin 3} (hab : a ≠ b) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : s < r) {p : MetricTripod}
    (hp₁ : dist (MetricTripod.ray a r hr) p = (r + s) / 2)
    (hp₂ : dist (MetricTripod.ray b s hs) p = (r + s) / 2) :
    p = MetricTripod.ray a ((r - s) / 2) (half_pos (sub_pos.mpr hrs)) := by
  cases p with
  | origin => rw [MetricTripod.dist_ray_origin] at hp₁; linarith
  | ray c q hq =>
    by_cases hac : a = c
    · subst hac
      rw [MetricTripod.dist_ray_ray_ne (Ne.symm hab)] at hp₂
      have hqeq : q = (r - s) / 2 := by linarith
      subst hqeq; rfl
    · rw [MetricTripod.dist_ray_ray_ne hac] at hp₁; linarith

private lemma combo_origin_ray_half (W : TakahashiConvexStructure MetricTripod) (b : Fin 3)
    {s : ℝ} (hs : 0 < s) :
    W.combo MetricTripod.origin (MetricTripod.ray b s hs) tripodHalf =
      MetricTripod.ray b (s / 2) (half_pos hs) := by
  refine eq_ray_half_of_dist_origin_ray hs ?_ ?_
  · have h := W.dist_left_combo_eq MetricTripod.origin (MetricTripod.ray b s hs) tripodHalf
    rw [one_sub_tripodHalf_val, MetricTripod.dist_origin_ray] at h; linarith
  · have h := W.dist_right_combo_eq MetricTripod.origin (MetricTripod.ray b s hs) tripodHalf
    rw [tripodHalf_val, MetricTripod.dist_origin_ray] at h; linarith

private lemma combo_ray_origin_half (W : TakahashiConvexStructure MetricTripod) (a : Fin 3)
    {r : ℝ} (hr : 0 < r) :
    W.combo (MetricTripod.ray a r hr) MetricTripod.origin tripodHalf =
      MetricTripod.ray a (r / 2) (half_pos hr) := by
  refine eq_ray_half_of_dist_origin_ray hr ?_ ?_
  · have h := W.dist_right_combo_eq (MetricTripod.ray a r hr) MetricTripod.origin tripodHalf
    rw [tripodHalf_val, MetricTripod.dist_ray_origin] at h; linarith
  · have h := W.dist_left_combo_eq (MetricTripod.ray a r hr) MetricTripod.origin tripodHalf
    rw [one_sub_tripodHalf_val, MetricTripod.dist_ray_origin] at h; linarith

private lemma combo_ray_ray_ne_eq_half (W : TakahashiConvexStructure MetricTripod)
    {a b : Fin 3} (hab : a ≠ b) {r : ℝ} (hr₁ hr₂ : 0 < r) :
    W.combo (MetricTripod.ray a r hr₁) (MetricTripod.ray b r hr₂) tripodHalf =
      MetricTripod.origin := by
  convert MetricTripod.combo_ray_ray_half_of_ne W hab hr₁
  exact tripodHalf_val

private lemma combo_ray_ray_same_half (W : TakahashiConvexStructure MetricTripod) (a : Fin 3)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    W.combo (MetricTripod.ray a r hr) (MetricTripod.ray a s hs) tripodHalf =
      MetricTripod.ray a ((r + s) / 2) (by positivity) := by
  have hp₁ := W.dist_left_combo_eq (MetricTripod.ray a r hr) (MetricTripod.ray a s hs) tripodHalf
  have hp₂ := W.dist_right_combo_eq (MetricTripod.ray a r hr) (MetricTripod.ray a s hs) tripodHalf
  rw [one_sub_tripodHalf_val, MetricTripod.dist_ray_ray_same] at hp₁
  rw [tripodHalf_val, MetricTripod.dist_ray_ray_same] at hp₂
  cases hp : W.combo (MetricTripod.ray a r hr) (MetricTripod.ray a s hs) tripodHalf with
  | origin =>
    rw [hp, MetricTripod.dist_ray_origin] at hp₁ hp₂
    rcases le_or_gt r s with hrs | hrs
    · rw [abs_of_nonpos (sub_nonpos.mpr hrs)] at hp₁ hp₂; linarith
    · rw [abs_of_pos (sub_pos.mpr hrs)] at hp₁ hp₂; linarith
  | ray c q hq =>
    by_cases hac : a = c
    · subst hac
      rw [hp, MetricTripod.dist_ray_ray_same] at hp₁ hp₂
      have hqeq : q = (r + s) / 2 := by
        rcases le_or_gt r s with hrs | hrs
        · rw [abs_of_nonpos (sub_nonpos.mpr hrs)] at hp₁ hp₂
          rcases le_or_gt r q with hrq | hrq <;> rcases le_or_gt q s with hqs | hqs
          · rw [abs_of_nonpos (sub_nonpos.mpr hrq)] at hp₁
            rw [abs_of_nonneg (sub_nonneg.mpr hqs)] at hp₂; linarith
          · rw [abs_of_nonpos (sub_nonpos.mpr hrq)] at hp₁
            rw [abs_of_neg (sub_neg.mpr hqs)] at hp₂; linarith
          · rw [abs_of_pos (sub_pos.mpr hrq)] at hp₁
            rw [abs_of_nonneg (sub_nonneg.mpr hqs)] at hp₂; linarith
          · rw [abs_of_pos (sub_pos.mpr hrq)] at hp₁
            rw [abs_of_neg (sub_neg.mpr hqs)] at hp₂; linarith
        · rw [abs_of_pos (sub_pos.mpr hrs)] at hp₁ hp₂
          rcases le_or_gt s q with hsq | hsq <;> rcases le_or_gt q r with hqr | hqr
          · rw [abs_of_nonneg (sub_nonneg.mpr hqr)] at hp₁
            rw [abs_of_nonpos (sub_nonpos.mpr hsq)] at hp₂; linarith
          · rw [abs_of_neg (sub_neg.mpr hqr)] at hp₁
            rw [abs_of_nonpos (sub_nonpos.mpr hsq)] at hp₂; linarith
          · rw [abs_of_nonneg (sub_nonneg.mpr hqr)] at hp₁
            rw [abs_of_pos (sub_pos.mpr hsq)] at hp₂; linarith
          · rw [abs_of_neg (sub_neg.mpr hqr)] at hp₁
            rw [abs_of_pos (sub_pos.mpr hsq)] at hp₂; linarith
      subst hqeq; rfl
    · rw [hp, MetricTripod.dist_ray_ray_ne hac] at hp₁ hp₂
      rcases le_or_gt r s with hrs | hrs
      · rw [abs_of_nonpos (sub_nonpos.mpr hrs)] at hp₁ hp₂; linarith
      · rw [abs_of_pos (sub_pos.mpr hrs)] at hp₁ hp₂; linarith

private lemma combo_ray_ray_ne_gt_half (W : TakahashiConvexStructure MetricTripod)
    {a b : Fin 3} (hab : a ≠ b) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : s < r) :
    W.combo (MetricTripod.ray a r hr) (MetricTripod.ray b s hs) tripodHalf =
      MetricTripod.ray a ((r - s) / 2) (half_pos (sub_pos.mpr hrs)) := by
  refine eq_ray_sub_half_of_dist_ray_ray_ne hab hr hs hrs ?_ ?_
  · have h := W.dist_left_combo_eq (MetricTripod.ray a r hr) (MetricTripod.ray b s hs) tripodHalf
    rw [one_sub_tripodHalf_val, MetricTripod.dist_ray_ray_ne hab] at h; linarith
  · have h := W.dist_right_combo_eq (MetricTripod.ray a r hr) (MetricTripod.ray b s hs) tripodHalf
    rw [tripodHalf_val, MetricTripod.dist_ray_ray_ne hab] at h; linarith

private lemma combo_ray_ray_ne_lt_half (W : TakahashiConvexStructure MetricTripod)
    {a b : Fin 3} (hab : a ≠ b) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r < s) :
    W.combo (MetricTripod.ray a r hr) (MetricTripod.ray b s hs) tripodHalf =
      MetricTripod.ray b ((s - r) / 2) (half_pos (sub_pos.mpr hrs)) := by
  refine eq_ray_sub_half_of_dist_ray_ray_ne (Ne.symm hab) hs hr hrs ?_ ?_
  · have h := W.dist_right_combo_eq (MetricTripod.ray a r hr) (MetricTripod.ray b s hs) tripodHalf
    rw [tripodHalf_val, MetricTripod.dist_ray_ray_ne hab] at h; linarith
  · have h := W.dist_left_combo_eq (MetricTripod.ray a r hr) (MetricTripod.ray b s hs) tripodHalf
    rw [one_sub_tripodHalf_val, MetricTripod.dist_ray_ray_ne hab] at h; linarith

private theorem combo_half_comm (W : TakahashiConvexStructure MetricTripod) (x y : MetricTripod) :
    W.combo x y tripodHalf = W.combo y x tripodHalf := by
  cases x with
  | origin => cases y with
    | origin => rfl
    | ray b s hs => rw [combo_origin_ray_half, combo_ray_origin_half]
  | ray a r hr => cases y with
    | origin => rw [combo_ray_origin_half, combo_origin_ray_half]
    | ray b s hs =>
      by_cases hab : a = b
      · subst hab
        rw [combo_ray_ray_same_half, combo_ray_ray_same_half]
        simp only [MetricTripod.ray.injEq, true_and]; ring
      · rcases lt_trichotomy r s with hrs | rfl | hrs
        · rw [combo_ray_ray_ne_lt_half W hab hr hs hrs,
            combo_ray_ray_ne_gt_half W (Ne.symm hab) hs hr hrs]
        · rw [combo_ray_ray_ne_eq_half W hab hr hs,
            combo_ray_ray_ne_eq_half W (Ne.symm hab) hs hr]
        · rw [combo_ray_ray_ne_gt_half W hab hr hs hrs,
            combo_ray_ray_ne_lt_half W (Ne.symm hab) hs hr hrs]

private lemma dist_combo_half_ray_origin (W : TakahashiConvexStructure MetricTripod)
    (a : Fin 3) {r : ℝ} (hr : 0 < r) (z : MetricTripod) :
    dist (W.combo (MetricTripod.ray a r hr) z tripodHalf)
      (W.combo MetricTripod.origin z tripodHalf) = 1 / 2 * r := by
  cases z with
  | origin =>
    rw [combo_ray_origin_half, W.combo_self, MetricTripod.dist_ray_origin]; ring
  | ray c t ht =>
    rw [combo_origin_ray_half]
    by_cases hac : a = c
    · subst hac
      rw [combo_ray_ray_same_half, MetricTripod.dist_ray_ray_same,
        show (r + t) / 2 - t / 2 = r / 2 by ring, abs_of_pos (half_pos hr)]; ring
    · rcases lt_trichotomy r t with hrt | rfl | hrt
      · rw [combo_ray_ray_ne_lt_half W hac hr ht hrt, MetricTripod.dist_ray_ray_same,
          show (t - r) / 2 - t / 2 = -(r / 2) by ring, abs_neg, abs_of_pos (half_pos hr)]; ring
      · rw [combo_ray_ray_ne_eq_half W hac hr ht, MetricTripod.dist_origin_ray]; ring
      · rw [combo_ray_ray_ne_gt_half W hac hr ht hrt, MetricTripod.dist_ray_ray_ne hac,
          show (r - t) / 2 + t / 2 = r / 2 by ring]; ring

private lemma dist_combo_half_ray_ray_same_diff_z (W : TakahashiConvexStructure MetricTripod)
    {a c : Fin 3} (hac : a ≠ c) {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    dist (W.combo (MetricTripod.ray a r hr) (MetricTripod.ray c t ht) tripodHalf)
      (W.combo (MetricTripod.ray a s hs) (MetricTripod.ray c t ht) tripodHalf) =
      1 / 2 * |r - s| := by
  wlog hrs : r ≤ s generalizing r s
  · rw [dist_comm, abs_sub_comm]
    exact this hs hr (le_of_not_ge hrs)
  rw [abs_of_nonpos (sub_nonpos.mpr hrs)]
  rcases lt_trichotomy r t with hrt | hrt | hrt <;>
    rcases lt_trichotomy s t with hst | hst | hts
  · rw [combo_ray_ray_ne_lt_half W hac hr ht hrt, combo_ray_ray_ne_lt_half W hac hs ht hst,
      MetricTripod.dist_ray_ray_same,
      show (t - r) / 2 - (t - s) / 2 = -(r - s) / 2 by ring,
      abs_of_nonneg (by linarith)]; ring
  · subst hst
    rw [combo_ray_ray_ne_lt_half W hac hr ht hrt,
      combo_ray_ray_ne_eq_half W hac hs ht, MetricTripod.dist_ray_origin]; ring
  · rw [combo_ray_ray_ne_lt_half W hac hr ht hrt, combo_ray_ray_ne_gt_half W hac hs ht hts,
      MetricTripod.dist_ray_ray_ne (Ne.symm hac)]; ring
  · linarith
  · subst hrt hst
    rw [combo_ray_ray_ne_eq_half W hac hr ht, dist_self]; ring
  · subst hrt
    rw [combo_ray_ray_ne_eq_half W hac hr ht,
      combo_ray_ray_ne_gt_half W hac hs ht hts, MetricTripod.dist_origin_ray]; ring
  · linarith
  · linarith
  · rw [combo_ray_ray_ne_gt_half W hac hr ht hrt, combo_ray_ray_ne_gt_half W hac hs ht hts,
      MetricTripod.dist_ray_ray_same,
      show (r - t) / 2 - (s - t) / 2 = (r - s) / 2 by ring,
      abs_of_nonpos (by linarith)]; ring

private lemma dist_combo_half_ray_ray_same (W : TakahashiConvexStructure MetricTripod)
    (a : Fin 3) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (z : MetricTripod) :
    dist (W.combo (MetricTripod.ray a r hr) z tripodHalf)
      (W.combo (MetricTripod.ray a s hs) z tripodHalf) = 1 / 2 * |r - s| := by
  cases z with
  | origin =>
    rw [combo_ray_origin_half, combo_ray_origin_half, MetricTripod.dist_ray_ray_same,
      show r / 2 - s / 2 = (1 / 2) * (r - s) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  | ray c t ht =>
    by_cases hac : a = c
    · subst hac
      rw [combo_ray_ray_same_half, combo_ray_ray_same_half, MetricTripod.dist_ray_ray_same,
        show (r + t) / 2 - (s + t) / 2 = (1 / 2) * (r - s) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    · exact dist_combo_half_ray_ray_same_diff_z W hac hr hs ht

private lemma dist_combo_half_left_le (W : TakahashiConvexStructure MetricTripod)
    (x y z : MetricTripod) :
    dist (W.combo x z tripodHalf) (W.combo y z tripodHalf) ≤ 1 / 2 * dist x y := by
  cases x with
  | origin => cases y with
    | origin => simp
    | ray b s hs =>
      rw [dist_comm, dist_combo_half_ray_origin W b hs z, MetricTripod.dist_origin_ray]
  | ray a r hr => cases y with
    | origin =>
      rw [dist_combo_half_ray_origin W a hr z, MetricTripod.dist_ray_origin]
    | ray b s hs =>
      by_cases hab : a = b
      · subst hab
        rw [dist_combo_half_ray_ray_same W a hr hs z, MetricTripod.dist_ray_ray_same]
      · calc dist (W.combo (MetricTripod.ray a r hr) z tripodHalf)
              (W.combo (MetricTripod.ray b s hs) z tripodHalf)
            ≤ dist (W.combo (MetricTripod.ray a r hr) z tripodHalf)
                (W.combo MetricTripod.origin z tripodHalf) +
              dist (W.combo MetricTripod.origin z tripodHalf)
                (W.combo (MetricTripod.ray b s hs) z tripodHalf) :=
              dist_triangle _ (W.combo MetricTripod.origin z tripodHalf) _
          _ = 1 / 2 * r + 1 / 2 * s := by
            rw [dist_combo_half_ray_origin W a hr z, dist_comm (W.combo MetricTripod.origin z _),
              dist_combo_half_ray_origin W b hs z]
          _ = 1 / 2 * dist (MetricTripod.ray a r hr) (MetricTripod.ray b s hs) := by
            rw [MetricTripod.dist_ray_ray_ne hab]; ring

private theorem dist_combo_half_le (W : TakahashiConvexStructure MetricTripod)
    (x y x' y' : MetricTripod) :
    dist (W.combo x y tripodHalf) (W.combo x' y' tripodHalf) ≤
      1 / 2 * dist x x' + 1 / 2 * dist y y' := by
  have h1 : dist (W.combo x y tripodHalf) (W.combo x' y tripodHalf) ≤ 1 / 2 * dist x x' :=
    dist_combo_half_left_le W x x' y
  have h2 : dist (W.combo x' y tripodHalf) (W.combo x' y' tripodHalf) ≤ 1 / 2 * dist y y' := by
    rw [combo_half_comm W x' y, combo_half_comm W x' y']
    exact dist_combo_half_left_le W y y' x'
  exact (dist_triangle _ (W.combo x' y tripodHalf) _).trans (add_le_add h1 h2)

/-- Any closed ball around `MetricTripod.origin` is closed under geodesic convex combinations. -/
theorem combo_mem_closedBall_origin {r : ℝ} {x y : MetricTripod}
    (hx : x ∈ Metric.closedBall MetricTripod.origin r)
    (hy : y ∈ Metric.closedBall MetricTripod.origin r) (t : unitInterval) :
    MetricTripod.takahashiConvexStructure.combo x y t ∈
      Metric.closedBall MetricTripod.origin r := by
  rw [Metric.mem_closedBall, dist_comm] at hx hy ⊢
  have h := MetricTripod.takahashiConvexStructure.dist_combo_le
    MetricTripod.origin x y t
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  nlinarith

/-- The closed ball of radius `1` around `MetricTripod.origin`, modelling three geodesic segments
of length `1` glued at a common endpoint `origin`. -/
def UnitMetricTripod : Type := Metric.closedBall MetricTripod.origin 1

instance : MetricSpace UnitMetricTripod :=
  inferInstanceAs (MetricSpace (Metric.closedBall MetricTripod.origin 1))

instance : CompleteSpace UnitMetricTripod :=
  Metric.isClosed_closedBall.completeSpace_coe

instance : BoundedSpace UnitMetricTripod :=
  Metric.isBounded_closedBall.boundedSpace_val

instance : Nonempty UnitMetricTripod :=
  ⟨⟨MetricTripod.origin, Metric.mem_closedBall_self zero_le_one⟩⟩

instance : Nontrivial UnitMetricTripod :=
  ⟨⟨⟨MetricTripod.origin, Metric.mem_closedBall_self zero_le_one⟩,
    ⟨MetricTripod.ray 0 1 zero_lt_one, by rw [Metric.mem_closedBall, MetricTripod.dist_ray_origin]⟩,
    fun h ↦ by cases h⟩⟩

namespace UnitMetricTripod

/-- Underlying point in `MetricTripod`. -/
def toTripod (x : UnitMetricTripod) : MetricTripod := x.1

/-- Distance in `UnitMetricTripod` agrees with distance in `MetricTripod`. -/
@[simp, grind =]
theorem dist_toTripod (x y : UnitMetricTripod) : dist x.toTripod y.toTripod = dist x y :=
  rfl

/-- The central branch point of `UnitMetricTripod`. -/
def origin : UnitMetricTripod :=
  ⟨MetricTripod.origin, Metric.mem_closedBall_self zero_le_one⟩

/-- The outer endpoint at distance `1` along arm `i : Fin 3`. -/
def outer (i : Fin 3) : UnitMetricTripod :=
  ⟨MetricTripod.ray i 1 zero_lt_one, by rw [Metric.mem_closedBall, MetricTripod.dist_ray_origin]⟩

@[simp, grind =]
theorem toTripod_origin : origin.toTripod = MetricTripod.origin := rfl

@[simp, grind =]
theorem toTripod_outer (i : Fin 3) :
    (outer i).toTripod = MetricTripod.ray i 1 zero_lt_one := rfl

end UnitMetricTripod

/-- The diameter of `UnitMetricTripod` is `2`. -/
theorem diam_univ_unitMetricTripod : Metric.diam (Set.univ : Set UnitMetricTripod) = 2 := by
  refine le_antisymm ?_ ?_
  · change Metric.diam (Set.univ : Set (Metric.closedBall MetricTripod.origin 1)) ≤ 2
    rw [diam_univ_subtype]
    simpa only [mul_one] using Metric.diam_closedBall (x := MetricTripod.origin) zero_le_one
  · have hdist : dist (UnitMetricTripod.outer 0) (UnitMetricTripod.outer 1) = 2 := by
      rw [← UnitMetricTripod.dist_toTripod, UnitMetricTripod.toTripod_outer,
        UnitMetricTripod.toTripod_outer, MetricTripod.dist_ray_ray_ne (by decide)]
      norm_num
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (Set.mem_univ _) (Set.mem_univ _)

/-- Geodesic midpoint operation on `UnitMetricTripod`. -/
noncomputable def tripodMidpoint (x y : UnitMetricTripod) : UnitMetricTripod :=
  ⟨MetricTripod.takahashiConvexStructure.combo x.1 y.1 ⟨1 / 2, by constructor <;> norm_num⟩,
    combo_mem_closedBall_origin x.2 y.2 _⟩

/-- Definitional unfolding of `tripodMidpoint`. -/
theorem tripodMidpoint_def (x y : UnitMetricTripod) :
    tripodMidpoint x y =
      ⟨MetricTripod.takahashiConvexStructure.combo x.1 y.1 ⟨1 / 2, by constructor <;> norm_num⟩,
        combo_mem_closedBall_origin x.2 y.2 _⟩ :=
  rfl

/-- Underlying tripod value of `tripodMidpoint`. -/
@[simp, grind =]
theorem toTripod_tripodMidpoint (x y : UnitMetricTripod) :
    (tripodMidpoint x y).toTripod =
      MetricTripod.takahashiConvexStructure.combo x.toTripod y.toTripod
        ⟨1 / 2, by constructor <;> norm_num⟩ :=
  rfl

/-- Geodesic midpoint interpolation on `UnitMetricTripod` is a weighted averaging operation with
weights `a = b = 1 / 2`. -/
theorem isWeightedAvgOp_tripodMidpoint : IsWeightedAvgOp (1 / 2) (1 / 2) tripodMidpoint := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun x ↦ Subtype.ext ?_, fun x y x' y' ↦ ?_⟩
  · exact MetricTripod.takahashiConvexStructure.combo_self x.1 _
  · exact dist_combo_half_le MetricTripod.takahashiConvexStructure x.1 y.1 x'.1 y'.1

/-- Upper sharpness: geodesic midpoint interpolation on `UnitMetricTripod` has uniform
associativity defect `1`. -/
theorem assocDefect_tripodMidpoint : assocDefect tripodMidpoint = 1 := by
  refine le_antisymm ?_ ?_
  · have h := assocDefect_le_two_mul_diam isWeightedAvgOp_tripodMidpoint
    rw [diam_univ_unitMetricTripod] at h
    linarith
  · let x := UnitMetricTripod.outer 0
    let y := UnitMetricTripod.outer 1
    let z := UnitMetricTripod.outer 2
    have hxy : (tripodMidpoint x y).toTripod = MetricTripod.origin := by
      rw [toTripod_tripodMidpoint, UnitMetricTripod.toTripod_outer, UnitMetricTripod.toTripod_outer]
      exact combo_ray_ray_ne_eq_half MetricTripod.takahashiConvexStructure
        (by decide : (0 : Fin 3) ≠ 1) zero_lt_one zero_lt_one
    have hyz : (tripodMidpoint y z).toTripod = MetricTripod.origin := by
      rw [toTripod_tripodMidpoint, UnitMetricTripod.toTripod_outer, UnitMetricTripod.toTripod_outer]
      exact combo_ray_ray_ne_eq_half MetricTripod.takahashiConvexStructure
        (by decide : (1 : Fin 3) ≠ 2) zero_lt_one zero_lt_one
    have hL : (tripodMidpoint (tripodMidpoint x y) z).toTripod =
        MetricTripod.ray 2 (1 / 2) (by norm_num) := by
      rw [toTripod_tripodMidpoint, hxy, UnitMetricTripod.toTripod_outer]
      exact combo_origin_ray_half MetricTripod.takahashiConvexStructure 2 zero_lt_one
    have hR : (tripodMidpoint x (tripodMidpoint y z)).toTripod =
        MetricTripod.ray 0 (1 / 2) (by norm_num) := by
      rw [toTripod_tripodMidpoint, hyz, UnitMetricTripod.toTripod_outer]
      exact combo_ray_origin_half MetricTripod.takahashiConvexStructure 0 zero_lt_one
    have hdist : dist (tripodMidpoint (tripodMidpoint x y) z)
        (tripodMidpoint x (tripodMidpoint y z)) = 1 := by
      rw [← UnitMetricTripod.dist_toTripod, hL, hR, MetricTripod.dist_ray_ray_ne (by decide)]
      norm_num
    rw [← hdist]
    exact dist_assoc_le_assocDefect tripodMidpoint x y z

/-- Geodesic midpoint interpolation on `UnitMetricTripod` attains the upper obstruction bound
`2 * (1 / 2) * (1 / 2) * Metric.diam (Set.univ : Set UnitMetricTripod)`. -/
theorem assocDefect_tripodMidpoint_eq_two_mul :
    assocDefect tripodMidpoint =
      2 * (1 / 2) * (1 / 2) * Metric.diam (Set.univ : Set UnitMetricTripod) := by
  rw [assocDefect_tripodMidpoint, diam_univ_unitMetricTripod]
  norm_num

/-- Scaled metric tripod of radius `1 / 2` (diameter `1`) around `MetricTripod.origin`. -/
noncomputable def HalfMetricTripod : Type := Metric.closedBall MetricTripod.origin (1 / 2)

instance : MetricSpace HalfMetricTripod :=
  inferInstanceAs (MetricSpace (Metric.closedBall MetricTripod.origin (1 / 2)))

instance : CompleteSpace HalfMetricTripod :=
  Metric.isClosed_closedBall.completeSpace_coe

instance : BoundedSpace HalfMetricTripod :=
  Metric.isBounded_closedBall.boundedSpace_val

instance : Nonempty HalfMetricTripod :=
  ⟨⟨MetricTripod.origin, Metric.mem_closedBall_self (by norm_num)⟩⟩

instance : Nontrivial HalfMetricTripod :=
  ⟨⟨⟨MetricTripod.origin, Metric.mem_closedBall_self (by norm_num)⟩,
    ⟨MetricTripod.ray 0 (1 / 2) (by norm_num), by
      rw [Metric.mem_closedBall, MetricTripod.dist_ray_origin]⟩,
    fun h ↦ by cases h⟩⟩

namespace HalfMetricTripod

/-- Underlying point in `MetricTripod`. -/
def toTripod (x : HalfMetricTripod) : MetricTripod := x.1

/-- Distance in `HalfMetricTripod` agrees with distance in `MetricTripod`. -/
@[simp, grind =]
theorem dist_toTripod (x y : HalfMetricTripod) : dist x.toTripod y.toTripod = dist x y :=
  rfl

/-- The central branch point of `HalfMetricTripod`. -/
noncomputable def origin : HalfMetricTripod :=
  ⟨MetricTripod.origin, Metric.mem_closedBall_self (by norm_num)⟩

/-- The outer endpoint at distance `1 / 2` along arm `i : Fin 3`. -/
noncomputable def outer (i : Fin 3) : HalfMetricTripod :=
  ⟨MetricTripod.ray i (1 / 2) (by norm_num), by
    rw [Metric.mem_closedBall, MetricTripod.dist_ray_origin]⟩

@[simp, grind =]
theorem toTripod_origin : origin.toTripod = MetricTripod.origin := rfl

@[simp, grind =]
theorem toTripod_outer (i : Fin 3) :
    (outer i).toTripod = MetricTripod.ray i (1 / 2) (by norm_num) := rfl

end HalfMetricTripod

/-- The diameter of `HalfMetricTripod` is `1`. -/
theorem diam_univ_halfMetricTripod : Metric.diam (Set.univ : Set HalfMetricTripod) = 1 := by
  refine le_antisymm ?_ ?_
  · change Metric.diam (Set.univ : Set (Metric.closedBall MetricTripod.origin (1 / 2))) ≤ 1
    rw [diam_univ_subtype]
    simpa only [mul_one_div, div_self (two_ne_zero : (2 : ℝ) ≠ 0)] using
      Metric.diam_closedBall (x := MetricTripod.origin) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  · have hdist : dist (HalfMetricTripod.outer 0) (HalfMetricTripod.outer 1) = 1 := by
      rw [← HalfMetricTripod.dist_toTripod, HalfMetricTripod.toTripod_outer,
        HalfMetricTripod.toTripod_outer, MetricTripod.dist_ray_ray_ne (by decide)]
      norm_num
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (Set.mem_univ _) (Set.mem_univ _)

/-- Geodesic midpoint operation on `HalfMetricTripod`. -/
noncomputable def halfTripodMidpoint (x y : HalfMetricTripod) : HalfMetricTripod :=
  ⟨MetricTripod.takahashiConvexStructure.combo x.1 y.1 ⟨1 / 2, by constructor <;> norm_num⟩,
    combo_mem_closedBall_origin x.2 y.2 _⟩

/-- Definitional unfolding of `halfTripodMidpoint`. -/
theorem halfTripodMidpoint_def (x y : HalfMetricTripod) :
    halfTripodMidpoint x y =
      ⟨MetricTripod.takahashiConvexStructure.combo x.1 y.1 ⟨1 / 2, by constructor <;> norm_num⟩,
        combo_mem_closedBall_origin x.2 y.2 _⟩ :=
  rfl

/-- Underlying tripod value of `halfTripodMidpoint`. -/
@[simp, grind =]
theorem toTripod_halfTripodMidpoint (x y : HalfMetricTripod) :
    (halfTripodMidpoint x y).toTripod =
      MetricTripod.takahashiConvexStructure.combo x.toTripod y.toTripod
        ⟨1 / 2, by constructor <;> norm_num⟩ :=
  rfl

/-- Geodesic midpoint interpolation on `HalfMetricTripod` is a weighted averaging operation with
weights `a = b = 1 / 2`. -/
theorem isWeightedAvgOp_halfTripodMidpoint :
    IsWeightedAvgOp (1 / 2) (1 / 2) halfTripodMidpoint := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun x ↦ Subtype.ext ?_, fun x y x' y' ↦ ?_⟩
  · exact MetricTripod.takahashiConvexStructure.combo_self x.1 _
  · exact dist_combo_half_le MetricTripod.takahashiConvexStructure x.1 y.1 x'.1 y'.1

/-- Geodesic midpoint interpolation on `HalfMetricTripod` has associativity defect `1 / 2`. -/
theorem assocDefect_halfTripodMidpoint : assocDefect halfTripodMidpoint = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · have h := assocDefect_le_two_mul_diam isWeightedAvgOp_halfTripodMidpoint
    rw [diam_univ_halfMetricTripod] at h
    linarith
  · let x := HalfMetricTripod.outer 0
    let y := HalfMetricTripod.outer 1
    let z := HalfMetricTripod.outer 2
    have hxy : (halfTripodMidpoint x y).toTripod = MetricTripod.origin := by
      rw [toTripod_halfTripodMidpoint, HalfMetricTripod.toTripod_outer,
        HalfMetricTripod.toTripod_outer]
      exact combo_ray_ray_ne_eq_half MetricTripod.takahashiConvexStructure
        (by decide : (0 : Fin 3) ≠ 1) (by norm_num) (by norm_num)
    have hyz : (halfTripodMidpoint y z).toTripod = MetricTripod.origin := by
      rw [toTripod_halfTripodMidpoint, HalfMetricTripod.toTripod_outer,
        HalfMetricTripod.toTripod_outer]
      exact combo_ray_ray_ne_eq_half MetricTripod.takahashiConvexStructure
        (by decide : (1 : Fin 3) ≠ 2) (by norm_num) (by norm_num)
    have hL : (halfTripodMidpoint (halfTripodMidpoint x y) z).toTripod =
        MetricTripod.ray 2 ((1 / 2) / 2) (by norm_num) := by
      rw [toTripod_halfTripodMidpoint, hxy, HalfMetricTripod.toTripod_outer]
      exact combo_origin_ray_half MetricTripod.takahashiConvexStructure 2 (by norm_num)
    have hR : (halfTripodMidpoint x (halfTripodMidpoint y z)).toTripod =
        MetricTripod.ray 0 ((1 / 2) / 2) (by norm_num) := by
      rw [toTripod_halfTripodMidpoint, hyz, HalfMetricTripod.toTripod_outer]
      exact combo_ray_origin_half MetricTripod.takahashiConvexStructure 0 (by norm_num)
    have hdist : dist (halfTripodMidpoint (halfTripodMidpoint x y) z)
        (halfTripodMidpoint x (halfTripodMidpoint y z)) = 1 / 2 := by
      rw [← HalfMetricTripod.dist_toTripod, hL, hR, MetricTripod.dist_ray_ray_ne (by decide)]
      norm_num
    rw [← hdist]
    exact dist_assoc_le_assocDefect halfTripodMidpoint x y z

/-- Geodesic midpoint interpolation on `HalfMetricTripod` attains the upper obstruction bound
`2 * (1 / 2) * (1 / 2) * Metric.diam (Set.univ : Set HalfMetricTripod)`. -/
theorem assocDefect_halfTripodMidpoint_eq_two_mul :
    assocDefect halfTripodMidpoint =
      2 * (1 / 2) * (1 / 2) * Metric.diam (Set.univ : Set HalfMetricTripod) := by
  rw [assocDefect_halfTripodMidpoint, diam_univ_halfMetricTripod]
  norm_num

end UpperSharpness

/-! ### Approximate Idempotence and Quantitative Stability Bounds -/

section QuantitativeStability

variable {M : Type*} [PseudoMetricSpace M]

/-- Left quantitative stability bound `(1 - b) * dist (m x y) x ≤ α + (1 + a) * ε` under
separate `(a, b)`-Lipschitz continuity, `ε`-approximate idempotence, and `α`-approximate
associativity. -/
theorem robust_dist_left_le {a b ε α : ℝ} {m : M → M → M} (ha : 0 ≤ a)
    (hlip : ∀ x y x' y' : M, dist (m x y) (m x' y') ≤ a * dist x x' + b * dist y y')
    (hε : ∀ x : M, dist (m x x) x ≤ ε)
    (hα : ∀ x y z : M, dist (m (m x y) z) (m x (m y z)) ≤ α) (x y : M) :
    (1 - b) * dist (m x y) x ≤ α + (1 + a) * ε := by
  set p := m x y
  have h1 : dist (m (m x x) y) (m x p) ≤ α := hα x x y
  have h2 : dist (m (m x x) y) p ≤ a * ε := by
    calc dist (m (m x x) y) (m x y) ≤ a * dist (m x x) x + b * dist y y := hlip (m x x) y x y
      _ = a * dist (m x x) x := by rw [dist_self, mul_zero, add_zero]
      _ ≤ a * ε := mul_le_mul_of_nonneg_left (hε x) ha
  have h3 : dist p (m x p) ≤ α + a * ε := by
    calc dist p (m x p) ≤ dist p (m (m x x) y) + dist (m (m x x) y) (m x p) :=
          dist_triangle p (m (m x x) y) (m x p)
      _ = dist (m (m x x) y) p + dist (m (m x x) y) (m x p) := by rw [dist_comm p]
      _ ≤ a * ε + α := add_le_add h2 h1
      _ = α + a * ε := add_comm _ _
  have h4 : dist p x ≤ (α + a * ε) + b * dist p x + ε := by
    have hpx : dist p x ≤ dist p (m x p) + dist (m x p) (m x x) + dist (m x x) x := by
      linarith [dist_triangle p (m x x) x, dist_triangle p (m x p) (m x x)]
    have hmp : dist (m x p) (m x x) ≤ b * dist p x := by
      simpa only [dist_self, mul_zero, zero_add] using hlip x p x x
    linarith [hε x]
  linarith

/-- Right quantitative stability bound `(1 - a) * dist (m x y) y ≤ α + (1 + b) * ε` under
separate `(a, b)`-Lipschitz continuity, `ε`-approximate idempotence, and `α`-approximate
associativity. -/
theorem robust_dist_right_le {a b ε α : ℝ} {m : M → M → M} (hb : 0 ≤ b)
    (hlip : ∀ x y x' y' : M, dist (m x y) (m x' y') ≤ a * dist x x' + b * dist y y')
    (hε : ∀ x : M, dist (m x x) x ≤ ε)
    (hα : ∀ x y z : M, dist (m (m x y) z) (m x (m y z)) ≤ α) (x y : M) :
    (1 - a) * dist (m x y) y ≤ α + (1 + b) * ε := by
  set p := m x y
  have h1 : dist (m p y) (m x (m y y)) ≤ α := hα x y y
  have h2 : dist (m x (m y y)) p ≤ b * ε := by
    calc dist (m x (m y y)) (m x y) ≤ a * dist x x + b * dist (m y y) y := hlip x (m y y) x y
      _ = b * dist (m y y) y := by rw [dist_self, mul_zero, zero_add]
      _ ≤ b * ε := mul_le_mul_of_nonneg_left (hε y) hb
  have h3 : dist p (m p y) ≤ α + b * ε := by
    calc dist p (m p y) ≤ dist p (m x (m y y)) + dist (m x (m y y)) (m p y) :=
          dist_triangle p (m x (m y y)) (m p y)
      _ = dist (m x (m y y)) p + dist (m p y) (m x (m y y)) := by
          rw [dist_comm p, dist_comm (m p y)]
      _ ≤ b * ε + α := add_le_add h2 h1
      _ = α + b * ε := add_comm _ _
  have h4 : dist p y ≤ (α + b * ε) + a * dist p y + ε := by
    have hpy : dist p y ≤ dist p (m p y) + dist (m p y) (m y y) + dist (m y y) y := by
      linarith [dist_triangle p (m y y) y, dist_triangle p (m p y) (m y y)]
    have hmp : dist (m p y) (m y y) ≤ a * dist p y := by
      simpa only [dist_self, mul_zero, add_zero] using hlip p y y y
    linarith [hε y]
  linarith

private lemma dist_le_two_defects_bound {a b ε α : ℝ} {m : M → M → M}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hlip : ∀ x y x' y' : M, dist (m x y) (m x' y') ≤ a * dist x x' + b * dist y y')
    (hε : ∀ x : M, dist (m x x) x ≤ ε)
    (hα : ∀ x y z : M, dist (m (m x y) z) (m x (m y z)) ≤ α) (x y : M) :
    dist x y ≤ (1 / (1 - b) + 1 / (1 - a)) * α + ((1 + a) / (1 - b) + (1 + b) / (1 - a)) * ε := by
  have hL : dist (m x y) x ≤ (α + (1 + a) * ε) / (1 - b) := by
    rw [le_div_iff₀ (sub_pos.mpr hb₁), mul_comm _ (1 - b)]
    exact robust_dist_left_le ha₀ hlip hε hα x y
  have hR : dist (m x y) y ≤ (α + (1 + b) * ε) / (1 - a) := by
    rw [le_div_iff₀ (sub_pos.mpr ha₁), mul_comm _ (1 - a)]
    exact robust_dist_right_le hb₀ hlip hε hα x y
  calc dist x y ≤ dist x (m x y) + dist (m x y) y := dist_triangle x (m x y) y
    _ = dist (m x y) x + dist (m x y) y := by rw [dist_comm x]
    _ ≤ (α + (1 + a) * ε) / (1 - b) + (α + (1 + b) * ε) / (1 - a) := add_le_add hL hR
    _ = (1 / (1 - b) + 1 / (1 - a)) * α + ((1 + a) / (1 - b) + (1 + b) / (1 - a)) * ε := by
      ring

/-- Any pseudometric space carrying a separately `(a, b)`-Lipschitz operation (`0 ≤ a, b < 1`)
with uniformly bounded idempotence and associativity defects is automatically bounded. -/
theorem boundedSpace_of_two_defects {a b ε α : ℝ} {m : M → M → M}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hlip : ∀ x y x' y' : M, dist (m x y) (m x' y') ≤ a * dist x x' + b * dist y y')
    (hε : ∀ x : M, dist (m x x) x ≤ ε)
    (hα : ∀ x y z : M, dist (m (m x y) z) (m x (m y z)) ≤ α) :
    BoundedSpace M :=
  Metric.boundedSpace_iff.mpr
    ⟨_, fun x y ↦ dist_le_two_defects_bound ha₀ ha₁ hb₀ hb₁ hlip hε hα x y⟩

/-- General two-defect diameter bound under `0 ≤ a, b < 1`, `ε`-approximate idempotence, and
`α`-approximate associativity. -/
theorem robust_diam_le [Nonempty M] {a b ε α : ℝ} {m : M → M → M}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hlip : ∀ x y x' y' : M, dist (m x y) (m x' y') ≤ a * dist x x' + b * dist y y')
    (hε : ∀ x : M, dist (m x x) x ≤ ε)
    (hα : ∀ x y z : M, dist (m (m x y) z) (m x (m y z)) ≤ α) :
    Metric.diam (Set.univ : Set M) ≤
      (1 / (1 - b) + 1 / (1 - a)) * α + ((1 + a) / (1 - b) + (1 + b) / (1 - a)) * ε :=
  Metric.diam_le_of_forall_dist_le_of_nonempty Set.univ_nonempty
    fun x _ y _ ↦ dist_le_two_defects_bound ha₀ ha₁ hb₀ hb₁ hlip hε hα x y

/-- Bounded-space corollary of `robust_diam_le` taking `assocDefect m ≤ α` directly. -/
theorem robust_diam_le_of_assocDefect [Nonempty M] [BoundedSpace M] {a b ε α : ℝ} {m : M → M → M}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hlip : ∀ x y x' y' : M, dist (m x y) (m x' y') ≤ a * dist x x' + b * dist y y')
    (hε : ∀ x : M, dist (m x x) x ≤ ε) (hα : assocDefect m ≤ α) :
    Metric.diam (Set.univ : Set M) ≤
      (1 / (1 - b) + 1 / (1 - a)) * α + ((1 + a) / (1 - b) + (1 + b) / (1 - a)) * ε :=
  robust_diam_le ha₀ ha₁ hb₀ hb₁ hlip hε
    (fun x y z ↦ (dist_assoc_le_assocDefect m x y z).trans hα)

/-- Normalized two-defect diameter bound
`a * b * Metric.diam (Set.univ : Set M) ≤ α + (1 + 2 * a * b) * ε` when `a, b > 0` and
`a + b = 1`. -/
theorem robust_diam_le_normalized [Nonempty M] {a b ε α : ℝ} {m : M → M → M}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hlip : ∀ x y x' y' : M, dist (m x y) (m x' y') ≤ a * dist x x' + b * dist y y')
    (hε : ∀ x : M, dist (m x x) x ≤ ε)
    (hα : ∀ x y z : M, dist (m (m x y) z) (m x (m y z)) ≤ α) :
    a * b * Metric.diam (Set.univ : Set M) ≤ α + (1 + 2 * a * b) * ε := by
  have hgen := robust_diam_le ha.le (by linarith) hb.le (by linarith) hlip hε hα
  have h1b : 1 - b = a := by linarith
  have h1a : 1 - a = b := by linarith
  rw [h1b, h1a] at hgen
  have habpos : 0 < a * b := mul_pos ha hb
  have hmul := mul_le_mul_of_nonneg_left hgen habpos.le
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hrhs : a * b * ((1 / a + 1 / b) * α + ((1 + a) / a + (1 + b) / b) * ε) =
      α + (1 + 2 * a * b) * ε := by
    have hcoeff₁ : a * b * (1 / a + 1 / b) = 1 := by
      field_simp; linarith
    have hcoeff₂ : a * b * ((1 + a) / a + (1 + b) / b) = 1 + 2 * a * b := by
      field_simp
      calc b * (1 + a) + a * (1 + b) = (a + b) + a * b * 2 := by ring
        _ = 1 + a * b * 2 := by rw [hab]
    calc a * b * ((1 / a + 1 / b) * α + ((1 + a) / a + (1 + b) / b) * ε)
        = (a * b * (1 / a + 1 / b)) * α + (a * b * ((1 + a) / a + (1 + b) / b)) * ε := by ring
      _ = α + (1 + 2 * a * b) * ε := by rw [hcoeff₁, hcoeff₂, one_mul]
  linarith

/-- Normalized two-defect diameter bound taking `assocDefect m ≤ α` on a bounded space. -/
theorem robust_diam_le_normalized_of_assocDefect [Nonempty M] [BoundedSpace M]
    {a b ε α : ℝ} {m : M → M → M}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hlip : ∀ x y x' y' : M, dist (m x y) (m x' y') ≤ a * dist x x' + b * dist y y')
    (hε : ∀ x : M, dist (m x x) x ≤ ε) (hα : assocDefect m ≤ α) :
    a * b * Metric.diam (Set.univ : Set M) ≤ α + (1 + 2 * a * b) * ε :=
  robust_diam_le_normalized ha hb hab hlip hε
    (fun x y z ↦ (dist_assoc_le_assocDefect m x y z).trans hα)

/-- Equal-weight diameter-one specialization of the two-defect frontier:
`1 / 4 ≤ α + 3 / 2 * ε`. -/
theorem two_parameter_frontier_half [Nonempty M] [BoundedSpace M]
    {ε α : ℝ} {m : M → M → M}
    (hdiam : Metric.diam (Set.univ : Set M) = 1)
    (hlip : ∀ x y x' y' : M,
      dist (m x y) (m x' y') ≤ (1 / 2) * dist x x' + (1 / 2) * dist y y')
    (hε : ∀ x : M, dist (m x x) x ≤ ε) (hα : assocDefect m ≤ α) :
    (1 / 4 : ℝ) ≤ α + (3 / 2 : ℝ) * ε := by
  have h := robust_diam_le_normalized_of_assocDefect
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hlip hε hα
  rw [hdiam] at h
  linarith

/-- Constant midpoint operation `constHalfOp _ _ = 1 / 2` on `Set.Icc (0 : ℝ) 1`. -/
noncomputable def constHalfOp : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
  fun _ _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional unfolding of `constHalfOp`. -/
theorem constHalfOp_def :
    constHalfOp = fun _ _ : Set.Icc (0 : ℝ) 1 ↦
      (⟨1 / 2, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) :=
  rfl

/-- Evaluation of `constHalfOp` at arbitrary inputs. -/
@[simp, grind =]
theorem constHalfOp_apply (x y : Set.Icc (0 : ℝ) 1) :
    ((constHalfOp x y : Set.Icc (0 : ℝ) 1) : ℝ) = 1 / 2 :=
  rfl

/-- The constant midpoint operation on `[0, 1]` is strictly associative (`assocDefect = 0`). -/
theorem assocDefect_constHalfOp : assocDefect constHalfOp = 0 := by
  rw [assocDefect_eq_zero_iff]
  intro x y z
  rfl

/-- The constant midpoint operation on `[0, 1]` satisfies the `(a, b)`-Lipschitz bound for all
nonnegative weights `a, b ≥ 0`. -/
theorem dist_constHalfOp_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x y x' y' : Set.Icc (0 : ℝ) 1) :
    dist (constHalfOp x y) (constHalfOp x' y') ≤ a * dist x x' + b * dist y y' := by
  have heq : constHalfOp x y = constHalfOp x' y' := rfl
  rw [heq, dist_self]
  exact add_nonneg (mul_nonneg ha dist_nonneg) (mul_nonneg hb dist_nonneg)

/-- The constant midpoint operation on `[0, 1]` has uniform idempotence defect at most `1 / 2`. -/
theorem dist_constHalfOp_self_le (x : Set.Icc (0 : ℝ) 1) :
    dist (constHalfOp x x) x ≤ 1 / 2 := by
  change |(1 / 2 : ℝ) - (x : ℝ)| ≤ 1 / 2
  exact abs_le.mpr ⟨by linarith [x.2.2], by linarith [x.2.1]⟩

end QuantitativeStability

end Papers.arxiv_2610_24927
