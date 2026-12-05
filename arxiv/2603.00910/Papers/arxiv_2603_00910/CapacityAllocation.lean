module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theophilus Amaefuna, Hitesh Vaidya,
   Anshuman Chhabra, Ankur Mali, "Curvature-Weighted Capacity Allocation: A Minimum Description
   Length Framework for Layer-Adaptive Large Language Model Optimization", arXiv:2603.00910
   (v3), https://arxiv.org/abs/2603.00910. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.Analysis.Convex.Strong

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Curvature-Weighted Capacity Allocation

This module formalizes Section 2.3, Section 3.1 Allocation, Section 3.3 integer rounding, and
the appendix proof from `camera_ready.tex` of:

* Theophilus Amaefuna, Hitesh Vaidya, Anshuman Chhabra, Ankur Mali,
  *Curvature-Weighted Capacity Allocation: A Minimum Description Length Framework for
  Layer-Adaptive Large Language Model Optimization*, arXiv:2603.00910v3.

## Main declarations

* `normQualityScore`, `normQualityScore_nonneg`, `sum_normQualityScore_eq_one`,
  `normQualityScore_mem_stdSimplex`, `normQualityScore_mem_stdSimplex_of_pos`,
  `normQualityScore_smul`, `normQualityScore_pos_iff`, `smoothedQualityScore`,
  `smoothedQualityScore_def`, `smoothedQualityScore_pos`, `smoothedQualityScore_le_one`,
  `smoothedQualityScore_ge_div`, `sum_smoothedQualityScore_eq_one`,
  `smoothedQualityScore_mem_stdSimplex`: normalized and $\varepsilon_q$-smoothed curvature layer
  quality scores.
* `allocFeasibleSet`, `convex_allocFeasibleSet`, `isCompact_allocFeasibleSet`,
  `floor_alloc_feasible`, `allocEuclideanFeasibleSet`, `convex_allocEuclideanFeasibleSet`,
  `isCompact_allocEuclideanFeasibleSet`: budget-constrained orthant feasible set, integer-floor
  feasibility preservation, and Euclidean lift.
* `mdlAllocObj`, `mdlAllocObj_def`, `mdlAllocObj_apply`, `allocObj_eq_mdlAllocObj`,
  `allocObj`, `logAllocObj`, `strictConcaveOn_log_one_add`, `convexOn_allocObj`,
  `strictConvexOn_allocObj`, `existsUnique_isMinOn_allocObj`: abstract MDL allocation template,
  logarithmic allocation objective, convexity, strict convexity, and minimizer uniqueness.
* `allocWaterfill`, `allocLagrangian`, `allocWaterfill_marginal_eq_of_pos`,
  `logAlloc_marginal_eq_of_pos`, `alloc_kkt_sufficient`, `existsUnique_alloc_kkt_multiplier`,
  `alloc_closed_form_theorem`, `alloc_unconstrained_feasible_iff`, `alloc_strong_duality`,
  `allocWaterfill_strictMonoOn_active`, `allocWaterfill_lt_of_le_cost`,
  `allocWaterfill_lt_of_lt_of_eq_cost`: curvature-weighted water-filling closed form, KKT
  sufficiency, unique Lagrange multiplier existence, unconstrained regime characterization,
  Lagrangian strong duality, and active-set monotonicity.

## Source correspondence

* `\label{eq:mdl_alloc}`: `mdlAllocObj`, `mdlAllocObj_def`, `mdlAllocObj_apply`,
  `allocObj_eq_mdlAllocObj`.
* `\label{eq:qk}`: `normQualityScore`, `normQualityScore_nonneg`, `sum_normQualityScore_eq_one`,
  `normQualityScore_mem_stdSimplex`, `normQualityScore_mem_stdSimplex_of_pos`,
  `normQualityScore_smul`, `normQualityScore_pos_iff`.
* Section 2.3 smoothed simplex weights (`camera_ready.tex`): `smoothedQualityScore`,
  `smoothedQualityScore_def`, `smoothedQualityScore_pos`, `smoothedQualityScore_le_one`,
  `smoothedQualityScore_ge_div`, `sum_smoothedQualityScore_eq_one`,
  `smoothedQualityScore_mem_stdSimplex`.
* `\label{eq:Budget}`: `allocFeasibleSet`, `convex_allocFeasibleSet`, `isCompact_allocFeasibleSet`,
  `allocEuclideanFeasibleSet`.
* Section 3.3 integer rounding (`camera_ready.tex`): `floor_alloc_feasible`.
* `\label{eq:alloc_program}`: `allocObj`, `logAllocObj`, `convexOn_allocObj`,
  `strictConvexOn_allocObj`, `existsUnique_isMinOn_allocObj`.
* `\label{eq:alloc_closed}`, `\label{eq:alloc_sol}`: `allocWaterfill`, `allocLagrangian`,
  `allocWaterfill_marginal_eq_of_pos`, `logAlloc_marginal_eq_of_pos`, `alloc_kkt_sufficient`,
  `existsUnique_alloc_kkt_multiplier`, `alloc_closed_form_theorem`.
* `\label{thm:alloc}`, `\label{proof:theorem2}`: `convexOn_allocObj`, `strictConvexOn_allocObj`,
  `existsUnique_isMinOn_allocObj`, `alloc_closed_form_theorem`, `alloc_unconstrained_feasible_iff`,
  `alloc_strong_duality`, `allocWaterfill_strictMonoOn_active`, `allocWaterfill_lt_of_le_cost`,
  `allocWaterfill_lt_of_lt_of_eq_cost`.

## Formalization notes

The $\beta$-regime asymptotics ($\beta = 0$, $\beta = 1$, $\beta \to \infty$) and concrete
benchmark witness live in `Papers.arxiv_2603_00910.AllocationRegimes`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_00910

section QualityScores

variable {K : ℕ}

/-- Normalized curvature quality score $q_k = \zeta_k^2 / \sum_{j=1}^K \zeta_j^2$ for layer `k`.
Totalized division returns `0` when the denominator vanishes. -/
@[expose]
noncomputable def normQualityScore (ζSq : Fin K → ℝ) (k : Fin K) : ℝ :=
  ζSq k / ∑ j, ζSq j

@[grind =]
theorem normQualityScore_def (ζSq : Fin K → ℝ) (k : Fin K) :
    normQualityScore ζSq k = ζSq k / ∑ j, ζSq j :=
  rfl

/-- Normalized quality scores are nonnegative whenever all raw layer gains `ζSq j` are
nonnegative. -/
theorem normQualityScore_nonneg {ζSq : Fin K → ℝ} (hζ : ∀ j, 0 ≤ ζSq j) (k : Fin K) :
    0 ≤ normQualityScore ζSq k :=
  div_nonneg (hζ k) (Finset.sum_nonneg fun j _ ↦ hζ j)

/-- Every normalized quality score is at most `1` when all raw layer gains are nonnegative. -/
theorem normQualityScore_le_one {ζSq : Fin K → ℝ} (hζ : ∀ j, 0 ≤ ζSq j) (k : Fin K) :
    normQualityScore ζSq k ≤ 1 := by
  rw [normQualityScore_def]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ hζ j) with hsum | hsum
  · rw [← hsum, div_zero]
    exact zero_le_one
  · exact (div_le_one hsum).mpr (Finset.single_le_sum (fun j _ ↦ hζ j) (Finset.mem_univ k))

/-- Normalized quality scores sum to `1` whenever the total raw curvature gain is nonzero. -/
theorem sum_normQualityScore_eq_one {ζSq : Fin K → ℝ} (hsum : ∑ j, ζSq j ≠ 0) :
    ∑ k, normQualityScore ζSq k = 1 := by
  simp only [normQualityScore_def, ← Finset.sum_div, div_self hsum]

/-- Normalized quality scores sum to `1` when all gains are nonnegative and at least one is
strictly positive. -/
theorem sum_normQualityScore_eq_one_of_pos {ζSq : Fin K → ℝ}
    (hζ : ∀ j, 0 ≤ ζSq j) (hpos : ∃ j, 0 < ζSq j) :
    ∑ k, normQualityScore ζSq k = 1 := by
  obtain ⟨j₀, hj₀⟩ := hpos
  have hsum : 0 < ∑ j, ζSq j :=
    lt_of_lt_of_le hj₀ (Finset.single_le_sum (fun j _ ↦ hζ j) (Finset.mem_univ j₀))
  exact sum_normQualityScore_eq_one hsum.ne'

/-- Normalized quality scores are invariant under positive scalar rescaling of the curvature
gains. -/
theorem normQualityScore_smul {a : ℝ} (ha : 0 < a) (ζSq : Fin K → ℝ) (k : Fin K) :
    normQualityScore (a • ζSq) k = normQualityScore ζSq k := by
  simp only [normQualityScore_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_div_mul_left (ζSq k) (∑ j, ζSq j) ha.ne'

/-- Normalized quality scores are invariant under any nonzero scalar rescaling of the curvature
gains. -/
theorem normQualityScore_smul_of_ne_zero {a : ℝ} (ha : a ≠ 0) (ζSq : Fin K → ℝ) (k : Fin K) :
    normQualityScore (a • ζSq) k = normQualityScore ζSq k := by
  simp only [normQualityScore_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_div_mul_left (ζSq k) (∑ j, ζSq j) ha

/-- When all raw layer gains are nonnegative, the normalized quality score `normQualityScore ζSq k`
is strictly positive if and only if the raw layer gain `ζSq k` is strictly positive. -/
theorem normQualityScore_pos_iff {ζSq : Fin K → ℝ} (hζ : ∀ j, 0 ≤ ζSq j) (k : Fin K) :
    0 < normQualityScore ζSq k ↔ 0 < ζSq k := by
  rw [normQualityScore_def]
  constructor
  · intro hk
    by_contra hle
    push Not at hle
    have hzk : ζSq k = 0 := le_antisymm hle (hζ k)
    simp [hzk] at hk
  · intro hk
    have hsum : 0 < ∑ j, ζSq j :=
      lt_of_lt_of_le hk (Finset.single_le_sum (fun j _ ↦ hζ j) (Finset.mem_univ k))
    exact div_pos hk hsum

/-- Normalized quality scores lie in the standard simplex
`Set.range (fun t : Convexity.StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ))` whenever all
raw gains are nonnegative and their sum is nonzero. -/
theorem normQualityScore_mem_stdSimplex {ζSq : Fin K → ℝ}
    (hζ : ∀ j, 0 ≤ ζSq j) (hsum : ∑ j, ζSq j ≠ 0) :
    normQualityScore ζSq ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)) :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨normQualityScore_nonneg hζ, sum_normQualityScore_eq_one hsum⟩

/-- Normalized quality scores lie in the standard simplex
`Set.range (fun t : Convexity.StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ))` whenever all
raw gains are nonnegative and at least one is strictly positive. -/
theorem normQualityScore_mem_stdSimplex_of_pos {ζSq : Fin K → ℝ}
    (hζ : ∀ j, 0 ≤ ζSq j) (hpos : ∃ j, 0 < ζSq j) :
    normQualityScore ζSq ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)) :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨normQualityScore_nonneg hζ, sum_normQualityScore_eq_one_of_pos hζ hpos⟩

/-- Smoothed simplex curvature quality score
$q_k^{(\varepsilon)} = (\zeta_k^2 + \varepsilon_q) / (\sum_{j=1}^K \zeta_j^2 + K \varepsilon_q)$
for layer `k`. -/
@[expose]
noncomputable def smoothedQualityScore {K : ℕ} (ζSq : Fin K → ℝ) (ε_q : ℝ) (k : Fin K) : ℝ :=
  (ζSq k + ε_q) / (∑ j, ζSq j + (K : ℝ) * ε_q)

@[grind =]
theorem smoothedQualityScore_def (ζSq : Fin K → ℝ) (ε_q : ℝ) (k : Fin K) :
    smoothedQualityScore ζSq ε_q k = (ζSq k + ε_q) / (∑ j, ζSq j + (K : ℝ) * ε_q) :=
  rfl

/-- Smoothed quality scores are strictly positive whenever all raw gains `ζSq j` are nonnegative
and `0 < ε_q` (since `k : Fin K` ensures `0 < K`). -/
theorem smoothedQualityScore_pos {ζSq : Fin K → ℝ} {ε_q : ℝ} (hζ : ∀ j, 0 ≤ ζSq j)
    (hε : 0 < ε_q) (k : Fin K) : 0 < smoothedQualityScore ζSq ε_q k := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr k.pos
  have hnum : 0 < ζSq k + ε_q := add_pos_of_nonneg_of_pos (hζ k) hε
  have hden : 0 < ∑ j, ζSq j + (K : ℝ) * ε_q :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ hζ j) (mul_pos hK hε)
  exact div_pos hnum hden

/-- Every smoothed quality score is at most `1` when all raw gains are nonnegative and
`0 ≤ ε_q`. -/
theorem smoothedQualityScore_le_one {ζSq : Fin K → ℝ} {ε_q : ℝ} (hζ : ∀ j, 0 ≤ ζSq j)
    (hε : 0 ≤ ε_q) (k : Fin K) : smoothedQualityScore ζSq ε_q k ≤ 1 := by
  rw [smoothedQualityScore_def]
  have hden_nonneg : 0 ≤ ∑ j, ζSq j + (K : ℝ) * ε_q :=
    add_nonneg (Finset.sum_nonneg fun j _ ↦ hζ j) (mul_nonneg (Nat.cast_nonneg K) hε)
  rcases eq_or_lt_of_le hden_nonneg with hden | hden
  · rw [← hden, div_zero]
    exact zero_le_one
  · refine (div_le_one hden).mpr (add_le_add
      (Finset.single_le_sum (fun j _ ↦ hζ j) (Finset.mem_univ k)) ?_)
    have hK : (1 : ℝ) ≤ K := by exact_mod_cast Nat.succ_le_of_lt k.pos
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hε

/-- Uniform positive lower bound on smoothed quality scores:
$\varepsilon_q / (\sum_j \zeta_j^2 + K \varepsilon_q) \le q_k^{(\varepsilon)}$. -/
theorem smoothedQualityScore_ge_div {ζSq : Fin K → ℝ} {ε_q : ℝ} (hζ : ∀ j, 0 ≤ ζSq j)
    (hε : 0 < ε_q) (k : Fin K) :
    ε_q / (∑ j, ζSq j + (K : ℝ) * ε_q) ≤ smoothedQualityScore ζSq ε_q k := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr k.pos
  have hden : 0 ≤ ∑ j, ζSq j + (K : ℝ) * ε_q :=
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ hζ j) (mul_pos hK hε)).le
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (hζ k)) hden

/-- Smoothed quality scores sum to `1` when `K ≠ 0`, all raw gains are nonnegative, and
`0 < ε_q`. -/
theorem sum_smoothedQualityScore_eq_one [NeZero K] {ζSq : Fin K → ℝ} {ε_q : ℝ}
    (hζ : ∀ j, 0 ≤ ζSq j) (hε : 0 < ε_q) : ∑ k, smoothedQualityScore ζSq ε_q k = 1 := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hden : 0 < ∑ j, ζSq j + (K : ℝ) * ε_q :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ hζ j) (mul_pos hK hε)
  simp only [smoothedQualityScore_def, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_self hden.ne']

/-- Smoothed quality scores lie in the standard simplex
`Set.range (fun t : Convexity.StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ))` when `K ≠ 0`,
all raw gains are nonnegative, and `0 < ε_q`. -/
theorem smoothedQualityScore_mem_stdSimplex [NeZero K] {ζSq : Fin K → ℝ} {ε_q : ℝ}
    (hζ : ∀ j, 0 ≤ ζSq j) (hε : 0 < ε_q) :
    smoothedQualityScore ζSq ε_q ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)) :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨fun k ↦ (smoothedQualityScore_pos hζ hε k).le, sum_smoothedQualityScore_eq_one hζ hε⟩

end QualityScores

section FeasibleSet

variable {K : ℕ}

/-- Budget-constrained nonnegative capacity allocation feasible set
$\{e \in \mathbb{R}^K : \forall k,\, e_k \ge 0 \text{ and } \sum_{k=1}^K c_k e_k \le B\}$. -/
@[expose]
def allocFeasibleSet (c : Fin K → ℝ) (B : ℝ) : Set (Fin K → ℝ) :=
  {e | (∀ k, 0 ≤ e k) ∧ ∑ k, c k * e k ≤ B}

@[grind =]
theorem mem_allocFeasibleSet_iff {c : Fin K → ℝ} {B : ℝ} {e : Fin K → ℝ} :
    e ∈ allocFeasibleSet c B ↔ (∀ k, 0 ≤ e k) ∧ ∑ k, c k * e k ≤ B :=
  Iff.rfl

/-- The zero allocation belongs to `allocFeasibleSet c B` whenever the budget `B` is
nonnegative. -/
theorem zero_mem_allocFeasibleSet (c : Fin K → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    (0 : Fin K → ℝ) ∈ allocFeasibleSet c B := by
  simp [mem_allocFeasibleSet_iff, hB]

/-- When all per-unit layer costs `c k` are nonnegative, `allocFeasibleSet c B` is nonempty if and
only if `0 ≤ B`. -/
theorem nonempty_allocFeasibleSet_iff {c : Fin K → ℝ} (hc : ∀ k, 0 ≤ c k) (B : ℝ) :
    (allocFeasibleSet c B).Nonempty ↔ 0 ≤ B := by
  refine ⟨fun ⟨e, he, hsum⟩ ↦ ?_, fun hB ↦ ⟨0, zero_mem_allocFeasibleSet c hB⟩⟩
  exact (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k) (he k)).trans hsum

/-- Slater's condition witness for the capacity allocation program: when `K > 0`, all per-unit
costs `c k` are strictly positive, and `0 < B`, there exists a strictly positive allocation
satisfying the budget constraint with strict inequality. -/
theorem exists_strictlyFeasible_alloc [NeZero K] {c : Fin K → ℝ} {B : ℝ}
    (hc : ∀ k, 0 < c k) (hB : 0 < B) :
    ∃ e : Fin K → ℝ, (∀ k, 0 < e k) ∧ ∑ k, c k * e k < B := by
  refine ⟨fun k ↦ B / (2 * (K : ℝ) * c k), fun k ↦ ?_, ?_⟩
  · have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
    exact div_pos hB (mul_pos (mul_pos two_pos hK) (hc k))
  · have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
    have hterm : ∀ k : Fin K, c k * (B / (2 * (K : ℝ) * c k)) = B / (2 * (K : ℝ)) := by
      intro k
      field_simp [(hc k).ne', hK]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum : (K : ℝ) * (B / (2 * (K : ℝ))) = B / 2 := by field_simp [hK]
    rw [hsum]
    linarith

/-- The allocation feasible set `allocFeasibleSet c B` is convex. -/
theorem convex_allocFeasibleSet (c : Fin K → ℝ) (B : ℝ) : Convex ℝ (allocFeasibleSet c B) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_allocFeasibleSet_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hx.1 k)) (mul_nonneg hb (hy.1 k)), ?_⟩
  calc
    ∑ k, c k * (a * x k + b * y k)
      = a * ∑ k, c k * x k + b * ∑ k, c k * y k := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
          (Finset.sum_congr rfl fun k _ ↦ ?_) <;> ring
    _ ≤ a * B + b * B := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
        (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = B := by rw [← add_mul, hab, one_mul]

/-- The allocation feasible set `allocFeasibleSet c B` is closed in `Fin K → ℝ`. -/
theorem isClosed_allocFeasibleSet (c : Fin K → ℝ) (B : ℝ) :
    IsClosed (allocFeasibleSet c B) := by
  have heq : allocFeasibleSet c B =
      (⋂ k : Fin K, {e : Fin K → ℝ | 0 ≤ e k}) ∩
        {e : Fin K → ℝ | ∑ k, c k * e k ≤ B} := by
    ext e
    simp [mem_allocFeasibleSet_iff]
  rw [heq]
  refine (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)).inter ?_
  exact isClosed_le (by fun_prop) continuous_const

/-- The allocation feasible set `allocFeasibleSet c B` is compact whenever all per-unit costs
`c k` are strictly positive. -/
theorem isCompact_allocFeasibleSet {c : Fin K → ℝ} (hc : ∀ k, 0 < c k) (B : ℝ) :
    IsCompact (allocFeasibleSet c B) := by
  have hbox : IsCompact (Set.univ.pi fun k : Fin K ↦ Set.Icc (0 : ℝ) (B / c k)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_allocFeasibleSet c B) fun e he k _ ↦ ?_
  rw [mem_allocFeasibleSet_iff] at he
  refine ⟨he.1 k, (le_div_iff₀ (hc k)).mpr ?_⟩
  rw [mul_comm]
  exact (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hc j).le (he.1 j))
    (Finset.mem_univ k)).trans he.2

/-- Integer rounding $m_k = \lfloor e_k \rfloor$ preserves membership in `allocFeasibleSet c B`
and does not increase total resource usage $\sum_k c_k m_k \le \sum_k c_k e_k$ whenever all
per-unit costs `c k` are nonnegative. -/
theorem floor_alloc_feasible {c e : Fin K → ℝ} {B : ℝ} (hc : ∀ k, 0 ≤ c k)
    (he : e ∈ allocFeasibleSet c B) :
    (fun k ↦ (⌊e k⌋ : ℝ)) ∈ allocFeasibleSet c B ∧
      ∑ k, c k * (⌊e k⌋ : ℝ) ≤ ∑ k, c k * e k := by
  have hsum : ∑ k, c k * (⌊e k⌋ : ℝ) ≤ ∑ k, c k * e k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (Int.floor_le (e k)) (hc k)
  refine ⟨⟨fun k ↦ Int.cast_nonneg (Int.floor_nonneg.mpr (he.1 k)), hsum.trans he.2⟩, hsum⟩

/-- Euclidean lift of `allocFeasibleSet c B` into `EuclideanSpace ℝ (Fin K)`. -/
@[expose]
def allocEuclideanFeasibleSet (c : Fin K → ℝ) (B : ℝ) : Set (EuclideanSpace ℝ (Fin K)) :=
  WithLp.ofLp ⁻¹' allocFeasibleSet c B

@[grind =]
theorem mem_allocEuclideanFeasibleSet_iff {c : Fin K → ℝ} {B : ℝ}
    {e : EuclideanSpace ℝ (Fin K)} :
    e ∈ allocEuclideanFeasibleSet c B ↔ (∀ k, 0 ≤ e k) ∧ ∑ k, c k * e k ≤ B :=
  Iff.rfl

theorem toLp_mem_allocEuclideanFeasibleSet_iff {c : Fin K → ℝ} {B : ℝ} {e : Fin K → ℝ} :
    WithLp.toLp 2 e ∈ allocEuclideanFeasibleSet c B ↔ e ∈ allocFeasibleSet c B :=
  Iff.rfl

/-- `allocEuclideanFeasibleSet c B` is the image of `allocFeasibleSet c B` under `WithLp.toLp 2`. -/
theorem image_toLp_allocFeasibleSet (c : Fin K → ℝ) (B : ℝ) :
    WithLp.toLp 2 '' allocFeasibleSet c B = allocEuclideanFeasibleSet c B := by
  ext e
  simp only [Set.mem_image, mem_allocEuclideanFeasibleSet_iff, mem_allocFeasibleSet_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro he
    exact ⟨e.ofLp, he, @WithLp.toLp_ofLp 2 (Fin K → ℝ) e⟩

/-- The Euclidean feasible set `allocEuclideanFeasibleSet c B` is convex. -/
theorem convex_allocEuclideanFeasibleSet (c : Fin K → ℝ) (B : ℝ) :
    Convex ℝ (allocEuclideanFeasibleSet c B) := by
  rw [← image_toLp_allocFeasibleSet]
  exact (convex_allocFeasibleSet c B).linear_image
    (WithLp.linearEquiv 2 ℝ (Fin K → ℝ)).symm.toLinearMap

/-- The Euclidean feasible set `allocEuclideanFeasibleSet c B` is closed in
`EuclideanSpace ℝ (Fin K)`. -/
theorem isClosed_allocEuclideanFeasibleSet (c : Fin K → ℝ) (B : ℝ) :
    IsClosed (allocEuclideanFeasibleSet c B) :=
  (isClosed_allocFeasibleSet c B).preimage
    (PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin K ↦ ℝ))

/-- The Euclidean feasible set `allocEuclideanFeasibleSet c B` is compact whenever all per-unit
costs `c k` are strictly positive. -/
theorem isCompact_allocEuclideanFeasibleSet {c : Fin K → ℝ} (hc : ∀ k, 0 < c k) (B : ℝ) :
    IsCompact (allocEuclideanFeasibleSet c B) := by
  rw [← image_toLp_allocFeasibleSet]
  exact (isCompact_allocFeasibleSet hc B).image
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin K ↦ ℝ))

end FeasibleSet

section Objective

variable {K : ℕ}

/-- Abstract Minimum Description Length (MDL) capacity allocation objective
$\sum_{k=1}^K \bigl[\mathrm{Cl}(\theta_{e_k}) - \Delta_{e_k}\mathrm{Cl}(D \mid \theta)\bigr]$. -/
@[expose]
def mdlAllocObj {K : ℕ} (clAlloc deltaFit : Fin K → ℝ → ℝ) (e : Fin K → ℝ) : ℝ :=
  ∑ k, (clAlloc k (e k) - deltaFit k (e k))

/-- Unapplied definitional equality for `mdlAllocObj`. -/
theorem mdlAllocObj_def {K : ℕ} (clAlloc deltaFit : Fin K → ℝ → ℝ) :
    mdlAllocObj clAlloc deltaFit = fun e ↦ ∑ k, (clAlloc k (e k) - deltaFit k (e k)) :=
  rfl

@[grind =]
theorem mdlAllocObj_apply {K : ℕ} (clAlloc deltaFit : Fin K → ℝ → ℝ) (e : Fin K → ℝ) :
    mdlAllocObj clAlloc deltaFit e = ∑ k, (clAlloc k (e k) - deltaFit k (e k)) :=
  rfl

/-- General capacity allocation objective
$\sum_{k=1}^K \bigl[\alpha c_k e_k - \gamma q_k^{\beta} \phi(e_k)\bigr]$. -/
@[expose]
noncomputable def allocObj (q c : Fin K → ℝ) (α γ β : ℝ) (φ : ℝ → ℝ) (e : Fin K → ℝ) : ℝ :=
  ∑ k, (α * c k * e k - γ * q k ^ β * φ (e k))

@[grind =]
theorem allocObj_def (q c : Fin K → ℝ) (α γ β : ℝ) (φ : ℝ → ℝ) (e : Fin K → ℝ) :
    allocObj q c α γ β φ e = ∑ k, (α * c k * e k - γ * q k ^ β * φ (e k)) :=
  rfl

/-- `allocObj` instantiates `mdlAllocObj` with linear model complexity $\alpha c_k e_k$ and
diminishing-returns data-fit gain $\gamma q_k^\beta \phi(e_k)$. -/
theorem allocObj_eq_mdlAllocObj (q c : Fin K → ℝ) (α γ β : ℝ) (φ : ℝ → ℝ) (e : Fin K → ℝ) :
    allocObj q c α γ β φ e =
      mdlAllocObj (fun k x ↦ α * c k * x) (fun k x ↦ γ * q k ^ β * φ x) e :=
  rfl

/-- Canonical logarithmic-return capacity allocation objective with $\phi(x) = \log(1 + x)$. -/
@[expose]
noncomputable def logAllocObj (q c : Fin K → ℝ) (α γ β : ℝ) (e : Fin K → ℝ) : ℝ :=
  allocObj q c α γ β (fun x ↦ Real.log (1 + x)) e

@[grind =]
theorem logAllocObj_def (q c : Fin K → ℝ) (α γ β : ℝ) (e : Fin K → ℝ) :
    logAllocObj q c α γ β e = ∑ k, (α * c k * e k - γ * q k ^ β * Real.log (1 + e k)) :=
  rfl

/-- The diminishing-returns utility $x \mapsto \log(1 + x)$ is strictly concave on $[0, \infty)$. -/
theorem strictConcaveOn_log_one_add :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ Real.log (1 + x)) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h1x : 1 + x ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi]; linarith [Set.mem_Ici.mp hx]
  have h1y : 1 + y ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi]; linarith [Set.mem_Ici.mp hy]
  have hne : 1 + x ≠ 1 + y := fun h ↦ hxy (add_left_cancel h)
  have hcalc : a * (1 + x) + b * (1 + y) = 1 + (a * x + b * y) := by
    linear_combination hab
  have h0 := strictConcaveOn_log_Ioi.2 h1x h1y hne ha hb hab
  simp only [smul_eq_mul] at h0 ⊢
  rwa [hcalc] at h0

/-- The diminishing-returns utility $x \mapsto \log(1 + x)$ is concave on $[0, \infty)$. -/
theorem concaveOn_log_one_add :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ Real.log (1 + x)) :=
  strictConcaveOn_log_one_add.concaveOn

private lemma convexOn_nonnegOrthant_single {w₀ w₁ : ℝ} {φ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ (Set.Ici (0 : ℝ)) φ) (hw₁ : 0 ≤ w₁) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ w₀ * x - w₁ * φ x) := by
  have hlin : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ w₀ * x) :=
    (LinearMap.mul ℝ ℝ w₀).convexOn (convex_Ici 0)
  have hneg : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ -(w₁ * φ x)) := by
    refine ((hφ.neg).smul hw₁).congr fun x _ ↦ ?_
    simp
  exact (hlin.add hneg).congr fun x _ ↦ (sub_eq_add_neg _ _).symm

private lemma convex_nonnegOrthant (K : ℕ) :
    Convex ℝ {e : Fin K → ℝ | ∀ k, 0 ≤ e k} := by
  have hpi : Convex ℝ (Set.univ.pi fun _ : Fin K ↦ Set.Ici (0 : ℝ)) :=
    convex_pi fun _ _ ↦ convex_Ici 0
  have heq : (Set.univ.pi fun _ : Fin K ↦ Set.Ici (0 : ℝ)) =
      {e : Fin K → ℝ | ∀ k, 0 ≤ e k} := by
    ext e
    simp [Pi.le_def]
  rwa [heq] at hpi

private lemma convexOn_finset_sum {s : Set (Fin K → ℝ)} (hs : Convex ℝ s)
    (f : Fin K → (Fin K → ℝ) → ℝ) (hf : ∀ k, ConvexOn ℝ s (f k)) :
    ConvexOn ℝ s (fun e ↦ ∑ k, f k e) := by
  refine Finset.induction_on (Finset.univ : Finset (Fin K)) ?_ ?_
  · simpa using convexOn_const 0 hs
  · intro k t hk ih
    exact ((hf k).add ih).congr fun e _ ↦ by rw [Pi.add_apply, Finset.sum_insert hk]

/-- The general capacity allocation objective `allocObj q c α γ β φ` is convex on the nonnegative
orthant `{e : Fin K → ℝ | ∀ k, 0 ≤ e k}` whenever `φ` is concave on `[0, \infty)` and
`0 ≤ α`, `0 ≤ γ`, `∀ k, 0 ≤ c k`, and `∀ k, 0 ≤ q k`. -/
theorem convexOn_allocObj {q c : Fin K → ℝ} {α γ β : ℝ} {φ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ (Set.Ici (0 : ℝ)) φ) (_hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (_hc : ∀ k, 0 ≤ c k) (hq : ∀ k, 0 ≤ q k) :
    ConvexOn ℝ {e : Fin K → ℝ | ∀ k, 0 ≤ e k} (allocObj q c α γ β φ) := by
  have hs : Convex ℝ {e : Fin K → ℝ | ∀ k, 0 ≤ e k} := convex_nonnegOrthant K
  refine convexOn_finset_sum hs
    (fun k (e : Fin K → ℝ) ↦ α * c k * e k - γ * q k ^ β * φ (e k)) fun k ↦ ?_
  have hw₁ : 0 ≤ γ * q k ^ β := mul_nonneg hγ (Real.rpow_nonneg (hq k) β)
  have h1d := convexOn_nonnegOrthant_single (w₀ := α * c k) hφ hw₁
  let pk : (Fin K → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj k
  exact (h1d.comp_linearMap pk).subset (fun _ he ↦ he k) hs

/-- The general capacity allocation objective `allocObj q c α γ β φ` is convex on
`allocFeasibleSet c B`. -/
theorem convexOn_allocObj_feasible {q c : Fin K → ℝ} {α γ β B : ℝ} {φ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ (Set.Ici (0 : ℝ)) φ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hc : ∀ k, 0 ≤ c k) (hq : ∀ k, 0 ≤ q k) :
    ConvexOn ℝ (allocFeasibleSet c B) (allocObj q c α γ β φ) :=
  (convexOn_allocObj hφ hα hγ hc hq).subset (fun _ he ↦ he.1) (convex_allocFeasibleSet c B)

/-- The logarithmic allocation objective `logAllocObj q c α γ β` is convex on the nonnegative
orthant `{e : Fin K → ℝ | ∀ k, 0 ≤ e k}`. -/
theorem convexOn_logAllocObj {q c : Fin K → ℝ} {α γ β : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hc : ∀ k, 0 ≤ c k) (hq : ∀ k, 0 ≤ q k) :
    ConvexOn ℝ {e : Fin K → ℝ | ∀ k, 0 ≤ e k} (logAllocObj q c α γ β) :=
  convexOn_allocObj concaveOn_log_one_add hα hγ hc hq

/-- The logarithmic allocation objective `logAllocObj q c α γ β` is convex on
`allocFeasibleSet c B`. -/
theorem convexOn_logAllocObj_feasible {q c : Fin K → ℝ} {α γ β B : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hc : ∀ k, 0 ≤ c k) (hq : ∀ k, 0 ≤ q k) :
    ConvexOn ℝ (allocFeasibleSet c B) (logAllocObj q c α γ β) :=
  convexOn_allocObj_feasible concaveOn_log_one_add hα hγ hc hq

private lemma strictConvexOn_nonnegOrthant_single {w₀ w₁ : ℝ} {φ : ℝ → ℝ}
    (hφ : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) φ) (hw₁ : 0 < w₁) :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ w₀ * x - w₁ * φ x) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h1 := hφ.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  have hlin : w₀ * (a * x + b * y) = a * (w₀ * x) + b * (w₀ * y) := by ring
  nlinarith

/-- When `φ` is strictly concave on `[0, \infty)`, `0 < γ`, and `∀ k, 0 < q k`, the allocation
objective `allocObj q c α γ β φ` is strictly convex on `{e : Fin K → ℝ | ∀ k, 0 ≤ e k}`. -/
theorem strictConvexOn_allocObj {q c : Fin K → ℝ} {α γ β : ℝ} {φ : ℝ → ℝ}
    (hφ : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) φ) (hγ : 0 < γ) (hq : ∀ k, 0 < q k) :
    StrictConvexOn ℝ {e : Fin K → ℝ | ∀ k, 0 ≤ e k} (allocObj q c α γ β φ) := by
  have hs : Convex ℝ {e : Fin K → ℝ | ∀ k, 0 ≤ e k} := convex_nonnegOrthant K
  refine ⟨hs, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hne : ∃ k₀ : Fin K, x k₀ ≠ y k₀ := by
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  obtain ⟨k₀, hk₀⟩ := hne
  have hterm_le : ∀ k ∈ Finset.univ,
      α * c k * (a • x + b • y) k - γ * q k ^ β * φ ((a • x + b • y) k) ≤
        a * (α * c k * x k - γ * q k ^ β * φ (x k)) +
          b * (α * c k * y k - γ * q k ^ β * φ (y k)) := by
    intro k _
    have hconv := convexOn_nonnegOrthant_single (w₀ := α * c k) hφ.concaveOn
      (mul_pos hγ (Real.rpow_pos_of_pos (hq k) β)).le
    simpa [smul_eq_mul] using hconv.2 (hx k) (hy k) ha.le hb.le hab
  have hterm_lt :
      α * c k₀ * (a • x + b • y) k₀ - γ * q k₀ ^ β * φ ((a • x + b • y) k₀) <
        a * (α * c k₀ * x k₀ - γ * q k₀ ^ β * φ (x k₀)) +
          b * (α * c k₀ * y k₀ - γ * q k₀ ^ β * φ (y k₀)) := by
    have hsconv := strictConvexOn_nonnegOrthant_single (w₀ := α * c k₀) hφ
      (mul_pos hγ (Real.rpow_pos_of_pos (hq k₀) β))
    simpa [smul_eq_mul] using hsconv.2 (hx k₀) (hy k₀) hk₀ ha hb hab
  have hsum_lt := Finset.sum_lt_sum hterm_le ⟨k₀, Finset.mem_univ k₀, hterm_lt⟩
  simpa only [allocObj_def, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum_lt

/-- When `φ` is strictly concave on `[0, \infty)`, `0 < γ`, and `∀ k, 0 < q k`, the allocation
objective `allocObj q c α γ β φ` is strictly convex on `allocFeasibleSet c B`. -/
theorem strictConvexOn_allocObj_feasible {q c : Fin K → ℝ} {α γ β B : ℝ} {φ : ℝ → ℝ}
    (hφ : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) φ) (hγ : 0 < γ) (hq : ∀ k, 0 < q k) :
    StrictConvexOn ℝ (allocFeasibleSet c B) (allocObj q c α γ β φ) :=
  (strictConvexOn_allocObj hφ hγ hq).subset (fun _ he ↦ he.1)
    (convex_allocFeasibleSet c B)

private lemma continuousOn_finset_sum' {X : Type*} [TopologicalSpace X] {s : Set X}
    (f : Fin K → X → ℝ) (hf : ∀ k, ContinuousOn (f k) s) :
    ContinuousOn (fun x ↦ ∑ k, f k x) s := by
  refine Finset.induction_on (Finset.univ : Finset (Fin K)) ?_ ?_
  · simpa using (continuousOn_const : ContinuousOn (fun _ : X ↦ (0 : ℝ)) s)
  · intro k t hk ih
    exact ((hf k).add ih).congr fun x _ ↦ by rw [Pi.add_apply, Finset.sum_insert hk]

/-- Continuity of `allocObj q c α γ β φ` on `allocFeasibleSet c B` when `φ` is continuous on
`[0, \infty)`. -/
theorem continuousOn_allocObj {q c : Fin K → ℝ} {α γ β B : ℝ} {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Ici (0 : ℝ))) :
    ContinuousOn (allocObj q c α γ β φ) (allocFeasibleSet c B) := by
  refine continuousOn_finset_sum' (fun k (e : Fin K → ℝ) ↦
    α * c k * e k - γ * q k ^ β * φ (e k)) fun k ↦ ?_
  have hlin : ContinuousOn (fun e : Fin K → ℝ ↦ α * c k * e k) (allocFeasibleSet c B) :=
    (continuous_const.mul (continuous_apply k)).continuousOn
  have hcomp : ContinuousOn (fun e : Fin K → ℝ ↦ φ (e k)) (allocFeasibleSet c B) :=
    hφ.comp (continuous_apply k).continuousOn fun e he ↦ he.1 k
  exact hlin.sub (continuousOn_const.mul hcomp)

private lemma eq_of_strictConvexOn_isMinOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ s f) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) (hminx : IsMinOn f s x) (hminy : IsMinOn f s y) :
    x = y := by
  by_contra hxy
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ s :=
    hf.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have h1 : f x ≤ f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := hminx hmid
  have h2 : f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) <
      (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • f y :=
    hf.2 hx hy hxy (by norm_num) (by norm_num) (by norm_num)
  have h3 : f y ≤ f x := hminy hx
  simp only [smul_eq_mul] at h2
  linarith

/-- Existence and uniqueness of the global minimizer of `allocObj q c α γ β φ` over
`allocFeasibleSet c B` under strict concavity and continuity of `φ`, positivity of `γ`, `q`,
and `c`, and nonnegativity of `B`. -/
theorem existsUnique_isMinOn_allocObj {q c : Fin K → ℝ} {α γ β B : ℝ} {φ : ℝ → ℝ}
    (hφ_sconc : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) φ)
    (hφ_cont : ContinuousOn φ (Set.Ici (0 : ℝ)))
    (hγ : 0 < γ) (hc : ∀ k, 0 < c k) (hq : ∀ k, 0 < q k) (hB : 0 ≤ B) :
    ∃! e : Fin K → ℝ, e ∈ allocFeasibleSet c B ∧
      IsMinOn (allocObj q c α γ β φ) (allocFeasibleSet c B) e := by
  have hcomp : IsCompact (allocFeasibleSet c B) := isCompact_allocFeasibleSet hc B
  have hne : (allocFeasibleSet c B).Nonempty := ⟨0, zero_mem_allocFeasibleSet c hB⟩
  have hcont : ContinuousOn (allocObj q c α γ β φ) (allocFeasibleSet c B) :=
    continuousOn_allocObj hφ_cont
  obtain ⟨eStar, heStar_mem, heStar_min⟩ := hcomp.exists_isMinOn hne hcont
  have hsconv := strictConvexOn_allocObj_feasible (c := c) (α := α) (β := β) (B := B)
    hφ_sconc hγ hq
  refine ⟨eStar, ⟨heStar_mem, heStar_min⟩, fun e ⟨he_mem, he_min⟩ ↦ ?_⟩
  exact eq_of_strictConvexOn_isMinOn hsconv he_mem heStar_mem he_min heStar_min

/-- Existence and uniqueness of the global minimizer of `logAllocObj q c α γ β` over
`allocFeasibleSet c B` when `∀ k, 0 < q k`. -/
theorem existsUnique_isMinOn_logAllocObj {q c : Fin K → ℝ} {α γ β B : ℝ}
    (hγ : 0 < γ) (hc : ∀ k, 0 < c k) (hq : ∀ k, 0 < q k) (hB : 0 ≤ B) :
    ∃! e : Fin K → ℝ, e ∈ allocFeasibleSet c B ∧
      IsMinOn (logAllocObj q c α γ β) (allocFeasibleSet c B) e := by
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x)) (Set.Ici (0 : ℝ)) := by
    refine ContinuousOn.log (continuous_const.add continuous_id).continuousOn fun x hx ↦ ?_
    simp only [Set.mem_Ici] at hx
    linarith
  exact existsUnique_isMinOn_allocObj strictConcaveOn_log_one_add hcont hγ hc hq hB

end Objective

section WaterfillKKT

variable {K : ℕ}

/-- Curvature-weighted water-filling capacity allocation at dual multiplier `lam`:
$e_k(\lambda) = \max\left\{\frac{\gamma q_k^\beta}{(\alpha + \lambda) c_k} - 1,\; 0\right\}$. -/
@[expose]
noncomputable def allocWaterfill (q c : Fin K → ℝ) (α γ β lam : ℝ) (k : Fin K) : ℝ :=
  max (γ * q k ^ β / ((α + lam) * c k) - 1) 0

@[grind =]
theorem allocWaterfill_def (q c : Fin K → ℝ) (α γ β lam : ℝ) (k : Fin K) :
    allocWaterfill q c α γ β lam k = max (γ * q k ^ β / ((α + lam) * c k) - 1) 0 :=
  rfl

/-- Lagrangian function for the logarithmic capacity allocation program:
$\mathcal{L}(e, \lambda) = \sum_{k=1}^K \bigl[\alpha c_k e_k - \gamma q_k^\beta \log(1 + e_k)\bigr]
+ \lambda \left(\sum_{k=1}^K c_k e_k - B\right)$. -/
@[expose]
noncomputable def allocLagrangian (q c : Fin K → ℝ) (α γ β B : ℝ) (e : Fin K → ℝ) (lam : ℝ) : ℝ :=
  logAllocObj q c α γ β e + lam * (∑ k, c k * e k - B)

@[grind =]
theorem allocLagrangian_def (q c : Fin K → ℝ) (α γ β B : ℝ) (e : Fin K → ℝ) (lam : ℝ) :
    allocLagrangian q c α γ β B e lam =
      logAllocObj q c α γ β e + lam * (∑ k, c k * e k - B) :=
  rfl

/-- Coordinatewise separable decomposition of the allocation Lagrangian `allocLagrangian`. -/
theorem allocLagrangian_eq_sum (q c : Fin K → ℝ) (α γ β B : ℝ) (e : Fin K → ℝ) (lam : ℝ) :
    allocLagrangian q c α γ β B e lam =
      ∑ k, ((α + lam) * c k * e k - γ * q k ^ β * Real.log (1 + e k)) - lam * B := by
  simp only [allocLagrangian_def, logAllocObj_def]
  have hsum : ∑ k, ((α + lam) * c k * e k - γ * q k ^ β * Real.log (1 + e k)) =
      ∑ k, (α * c k * e k - γ * q k ^ β * Real.log (1 + e k)) +
        lam * ∑ k, c k * e k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- The water-filling allocation is always nonnegative. -/
theorem allocWaterfill_nonneg (q c : Fin K → ℝ) (α γ β lam : ℝ) (k : Fin K) :
    0 ≤ allocWaterfill q c α γ β lam k :=
  le_max_right _ _

/-- Characterization of strictly positive (active) coordinates of `allocWaterfill`. -/
theorem allocWaterfill_pos_iff {q c : Fin K → ℝ} {α γ β lam : ℝ} {k : Fin K}
    (hden : 0 < (α + lam) * c k) :
    0 < allocWaterfill q c α γ β lam k ↔ (α + lam) * c k < γ * q k ^ β := by
  rw [allocWaterfill_def, lt_max_iff, lt_self_iff_false, or_false, sub_pos, one_lt_div hden]

/-- Characterization of zero (inactive) coordinates of `allocWaterfill`. -/
theorem allocWaterfill_eq_zero_iff {q c : Fin K → ℝ} {α γ β lam : ℝ} {k : Fin K}
    (hden : 0 < (α + lam) * c k) :
    allocWaterfill q c α γ β lam k = 0 ↔ γ * q k ^ β ≤ (α + lam) * c k := by
  rw [allocWaterfill_def, max_eq_right_iff, sub_nonpos, div_le_one hden]

/-- Marginal-benefit equals marginal-cost identity on every active layer (`0 < allocWaterfill`). -/
theorem allocWaterfill_marginal_eq_of_pos {q c : Fin K → ℝ} {α γ β lam : ℝ} {k : Fin K}
    (hden : 0 < (α + lam) * c k) (hpos : 0 < allocWaterfill q c α γ β lam k) :
    γ * q k ^ β / (1 + allocWaterfill q c α γ β lam k) = (α + lam) * c k := by
  have hgt : (α + lam) * c k < γ * q k ^ β := (allocWaterfill_pos_iff hden).mp hpos
  have hsub : 0 < γ * q k ^ β / ((α + lam) * c k) - 1 := by
    rw [sub_pos, one_lt_div hden]
    exact hgt
  rw [allocWaterfill_def, max_eq_left hsub.le]
  have h1 : 1 + (γ * q k ^ β / ((α + lam) * c k) - 1) = γ * q k ^ β / ((α + lam) * c k) := by
    ring
  rw [h1]
  have hnum : γ * q k ^ β ≠ 0 := (hden.trans hgt).ne'
  field_simp [hden.ne', hnum]
  rw [mul_assoc (γ * q k ^ β), mul_div_cancel_left₀ _ hnum]

/-- First-order marginal-utility identity in derivative form on every active layer:
$\gamma q_k^\beta \phi'(e_k^\star) = (\alpha + \lambda^\star) c_k$ for $\phi(x) = \log(1 + x)$. -/
theorem logAlloc_marginal_eq_of_pos {q c : Fin K → ℝ} {α γ β lam : ℝ} {k : Fin K}
    (hden : 0 < (α + lam) * c k) (hpos : 0 < allocWaterfill q c α γ β lam k) :
    γ * q k ^ β * deriv (fun x : ℝ ↦ Real.log (1 + x)) (allocWaterfill q c α γ β lam k) =
      (α + lam) * c k := by
  set x : ℝ := allocWaterfill q c α γ β lam k
  have h1x : 1 + x ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
    simpa only [one_div] using h1.log h1x
  rw [hlog.deriv, mul_one_div]
  exact allocWaterfill_marginal_eq_of_pos hden hpos

/-- Pointwise antitonicity of `allocWaterfill` in the dual multiplier `lam ≥ 0`. -/
theorem allocWaterfill_le_of_le {q c : Fin K → ℝ} {α γ β lam₁ lam₂ : ℝ} {k : Fin K}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hc : 0 < c k) (hq : 0 ≤ q k)
    (hlam₁ : 0 ≤ lam₁) (hlam : lam₁ ≤ lam₂) :
    allocWaterfill q c α γ β lam₂ k ≤ allocWaterfill q c α γ β lam₁ k := by
  refine max_le_max_right 0 (sub_le_sub_right ?_ 1)
  have hnum : 0 ≤ γ * q k ^ β := mul_nonneg hγ (Real.rpow_nonneg hq β)
  have hden₁ : 0 < (α + lam₁) * c k := mul_pos (by linarith) hc
  have hden_le : (α + lam₁) * c k ≤ (α + lam₂) * c k :=
    mul_le_mul_of_nonneg_right (by linarith) hc.le
  exact div_le_div_of_nonneg_left hnum hden₁ hden_le

/-- `allocWaterfill` is antitone in `lam` on `[0, \infty)`. -/
theorem allocWaterfill_antitone_lam {q c : Fin K → ℝ} {α γ β : ℝ} {k : Fin K}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hc : 0 < c k) (hq : 0 ≤ q k) :
    AntitoneOn (fun lam ↦ allocWaterfill q c α γ β lam k) (Set.Ici (0 : ℝ)) :=
  fun _ h1 _ _ h12 ↦ allocWaterfill_le_of_le hα hγ hc hq h1 h12

/-- Strict decrease in `lam` whenever `allocWaterfill q c α γ β lam₁ k > 0`. -/
theorem allocWaterfill_lt_of_lt_of_pos {q c : Fin K → ℝ} {α γ β lam₁ lam₂ : ℝ} {k : Fin K}
    (hα : 0 < α) (hc : 0 < c k) (hlam₁ : 0 ≤ lam₁) (hlam : lam₁ < lam₂)
    (hpos : 0 < allocWaterfill q c α γ β lam₁ k) :
    allocWaterfill q c α γ β lam₂ k < allocWaterfill q c α γ β lam₁ k := by
  have hden₁ : 0 < (α + lam₁) * c k := mul_pos (by linarith) hc
  have hgt : (α + lam₁) * c k < γ * q k ^ β := (allocWaterfill_pos_iff hden₁).mp hpos
  have hnum : 0 < γ * q k ^ β := hden₁.trans hgt
  have hden_lt : (α + lam₁) * c k < (α + lam₂) * c k :=
    mul_lt_mul_of_pos_right (by linarith) hc
  have hdiv_lt : γ * q k ^ β / ((α + lam₂) * c k) - 1 <
      γ * q k ^ β / ((α + lam₁) * c k) - 1 :=
    sub_lt_sub_right (div_lt_div_of_pos_left hnum hden₁ hden_lt) 1
  have hsub₁ : 0 < γ * q k ^ β / ((α + lam₁) * c k) - 1 := by
    rw [sub_pos, one_lt_div hden₁]
    exact hgt
  rw [allocWaterfill_def, allocWaterfill_def, max_eq_left hsub₁.le]
  exact max_lt hdiv_lt hsub₁

/-- Total resource usage `lam ↦ ∑ k, c k * allocWaterfill q c α γ β lam k` is antitone on
`[0, \infty)`. -/
theorem allocWaterfill_sum_antitoneOn {q c : Fin K → ℝ} {α γ β : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hc : ∀ k, 0 < c k) (hq : ∀ k, 0 ≤ q k) :
    AntitoneOn (fun lam ↦ ∑ k, c k * allocWaterfill q c α γ β lam k) (Set.Ici (0 : ℝ)) := by
  intro lam₁ h1 lam₂ _ h12
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (allocWaterfill_le_of_le hα hγ (hc k) (hq k) h1 h12) (hc k).le

/-- Continuity of `lam ↦ allocWaterfill q c α γ β lam k` on `[0, \infty)` when `0 < α` and
`0 < c k`. -/
theorem continuousOn_allocWaterfill {q c : Fin K → ℝ} {α γ β : ℝ} {k : Fin K}
    (hα : 0 < α) (hc : 0 < c k) :
    ContinuousOn (fun lam ↦ allocWaterfill q c α γ β lam k) (Set.Ici (0 : ℝ)) := by
  have hden : ContinuousOn (fun lam : ℝ ↦ (α + lam) * c k) (Set.Ici (0 : ℝ)) :=
    ((continuous_const.add continuous_id).mul continuous_const).continuousOn
  have hne : ∀ lam ∈ Set.Ici (0 : ℝ), (α + lam) * c k ≠ 0 := by
    intro lam hlam
    simp only [Set.mem_Ici] at hlam
    exact (mul_pos (by linarith) hc).ne'
  have hdiv : ContinuousOn (fun lam : ℝ ↦ γ * q k ^ β / ((α + lam) * c k) - 1) (Set.Ici (0 : ℝ)) :=
    (continuousOn_const.div hden hne).sub continuousOn_const
  exact hdiv.sup continuousOn_const

/-- Continuity of total resource usage `lam ↦ ∑ k, c k * allocWaterfill q c α γ β lam k` on
`[0, \infty)`. -/
theorem continuousOn_allocWaterfill_sum {q c : Fin K → ℝ} {α γ β : ℝ}
    (hα : 0 < α) (hc : ∀ k, 0 < c k) :
    ContinuousOn (fun lam ↦ ∑ k, c k * allocWaterfill q c α γ β lam k) (Set.Ici (0 : ℝ)) :=
  continuousOn_finset_sum' (fun k lam ↦ c k * allocWaterfill q c α γ β lam k) fun k ↦
    continuousOn_const.mul (continuousOn_allocWaterfill hα (hc k))

/-- Explicit dual upper bracket: at `lamMax = ∑ k, γ * q k ^ β / c k`, every coordinate of
`allocWaterfill` vanishes. -/
theorem allocWaterfill_eq_zero_of_sum_le {q c : Fin K → ℝ} {α γ β : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hc : ∀ k, 0 < c k) (hq : ∀ k, 0 ≤ q k) (k : Fin K) :
    allocWaterfill q c α γ β (∑ j, γ * q j ^ β / c j) k = 0 := by
  set lamMax : ℝ := ∑ j, γ * q j ^ β / c j
  have hterm_nonneg : ∀ j : Fin K, 0 ≤ γ * q j ^ β / c j :=
    fun j ↦ div_nonneg (mul_nonneg hγ (Real.rpow_nonneg (hq j) β)) (hc j).le
  have hlamMax_nonneg : 0 ≤ lamMax := Finset.sum_nonneg fun j _ ↦ hterm_nonneg j
  have hden : 0 < (α + lamMax) * c k := mul_pos (by linarith) (hc k)
  rw [allocWaterfill_eq_zero_iff hden]
  have hle : γ * q k ^ β / c k ≤ lamMax :=
    Finset.single_le_sum (fun j _ ↦ hterm_nonneg j) (Finset.mem_univ k)
  have hlt : γ * q k ^ β / c k ≤ α + lamMax := by linarith
  exact (div_le_iff₀ (hc k)).mp hlt

/-- Normalized-score dual upper bracket: when `∀ j, 0 ≤ q j ≤ 1`, `0 ≤ β`, and
`∀ j, cMin ≤ c j` with `0 < cMin`, any `lam ≥ 0` satisfying `γ / cMin ≤ α + lam` forces
`allocWaterfill` to vanish for every layer `k`. -/
theorem allocWaterfill_eq_zero_of_norm_le {q c : Fin K → ℝ} {α γ β cMin lam : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hcMin : 0 < cMin) (hc : ∀ j, cMin ≤ c j)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) (hlam0 : 0 ≤ lam)
    (hlam : γ / cMin ≤ α + lam) (k : Fin K) :
    allocWaterfill q c α γ β lam k = 0 := by
  have hck : 0 < c k := hcMin.trans_le (hc k)
  have hden : 0 < (α + lam) * c k := mul_pos (by linarith) hck
  rw [allocWaterfill_eq_zero_iff hden]
  have hqpow : q k ^ β ≤ 1 := Real.rpow_le_one (hq0 k) (hq1 k) hβ
  have h1 : γ * q k ^ β ≤ γ := mul_le_of_le_one_right hγ hqpow
  have h2 : γ ≤ (α + lam) * cMin := (div_le_iff₀ hcMin).mp hlam
  have h3 : (α + lam) * cMin ≤ (α + lam) * c k :=
    mul_le_mul_of_nonneg_left (hc k) (by linarith)
  exact h1.trans (h2.trans h3)

private lemma hasFDerivWithinAt_allocLagrangian_aux {q c : Fin K → ℝ} {α γ β : ℝ}
    (lam : ℝ) {x : Fin K → ℝ} (hx : ∀ k, 0 ≤ x k) :
    HasFDerivWithinAt
      (fun e : Fin K → ℝ ↦ ∑ k, ((α + lam) * c k * e k - γ * q k ^ β * Real.log (1 + e k)))
      (∑ k : Fin K, (((α + lam) * c k - γ * q k ^ β / (1 + x k)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k))
      {e : Fin K → ℝ | ∀ k, 0 ≤ e k} x := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasFDerivAt
        (fun e : Fin K → ℝ ↦ (α + lam) * c k * e k - γ * q k ^ β * Real.log (1 + e k))
        (((α + lam) * c k - γ * q k ^ β / (1 + x k)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) x := by
    intro k _
    let pk : (Fin K → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k
    have h1x : 1 + x k ≠ 0 := by linarith [hx k]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 (x k) := by
      simpa using (hasDerivAt_id (x k)).const_add 1
    have hlog1d : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x k)) (x k) := by
      simpa only [one_div] using h1.log h1x
    have hlog : HasFDerivAt (fun e : Fin K → ℝ ↦ Real.log (1 + e k))
        ((1 / (1 + x k)) • pk) x :=
      hlog1d.comp_hasFDerivAt (h₂ := fun t : ℝ ↦ Real.log (1 + t)) x pk.hasFDerivAt
    have hsub := (pk.hasFDerivAt.const_smul ((α + lam) * c k)).sub
      (hlog.const_smul (γ * q k ^ β))
    have hder : ((α + lam) * c k) • pk - (γ * q k ^ β) • ((1 / (1 + x k)) • pk) =
        ((α + lam) * c k - γ * q k ^ β / (1 + x k)) • pk := by
      ext v
      simp [pk, smul_eq_mul]
      ring
    rw [hder] at hsub
    exact hsub
  exact (HasFDerivAt.fun_sum hterm).hasFDerivWithinAt

private lemma strictConvex_isMin_of_deriv_nonneg {f : ℝ → ℝ} {f' x y : ℝ}
    (hf : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) f)
    (hx : x ∈ Set.Ici (0 : ℝ)) (hy : y ∈ Set.Ici (0 : ℝ))
    (hderiv : HasDerivAt f f' x) (hgrad : 0 ≤ f' * (y - x)) (hxy : x ≠ y) :
    f x < f y := by
  let m : ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hm : m ∈ Set.Ici (0 : ℝ) := hf.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have hstrong : StrongConvexOn (Set.Ici (0 : ℝ)) 0 f := strongConvexOn_zero.mpr hf.convexOn
  have htan := hstrong.add_add_le_of_hasFDerivWithinAt hx hm hderiv.hasFDerivAt.hasFDerivWithinAt
  have hm_sub : m - x = (1 / 2 : ℝ) * (y - x) := by
    simp only [m, smul_eq_mul]
    ring
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hm_sub,
    zero_div, zero_mul, add_zero] at htan
  have hfx_le_fm : f x ≤ f m := by linarith
  have hfm_lt : f m < (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • f y :=
    hf.2 hx hy hxy (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hfm_lt
  linarith

/-- Global optimality of `allocWaterfill q c α γ β lam` for the Lagrangian `allocLagrangian`
over the nonnegative orthant `{e : Fin K → ℝ | ∀ k, 0 ≤ e k}`, proved using `TauCeti`'s
first-order optimality condition `StrongConvexOn.add_add_le_of_hasFDerivWithinAt`. -/
theorem isMinOn_allocLagrangian_waterfill {q c : Fin K → ℝ} {α γ β B lam : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hc : ∀ k, 0 < c k) (hq : ∀ k, 0 ≤ q k) (hlam : 0 ≤ lam) :
    IsMinOn (fun e ↦ allocLagrangian q c α γ β B e lam)
      {e : Fin K → ℝ | ∀ k, 0 ≤ e k} (allocWaterfill q c α γ β lam) := by
  set S : Set (Fin K → ℝ) := {e : Fin K → ℝ | ∀ k, 0 ≤ e k}
  set L : (Fin K → ℝ) → ℝ :=
    fun e ↦ ∑ k, ((α + lam) * c k * e k - γ * q k ^ β * Real.log (1 + e k))
  set x : Fin K → ℝ := allocWaterfill q c α γ β lam
  have hS : Convex ℝ S := convex_nonnegOrthant K
  have hL_conv : ConvexOn ℝ S L := by
    refine convexOn_finset_sum hS
      (fun k (e : Fin K → ℝ) ↦ (α + lam) * c k * e k - γ * q k ^ β * Real.log (1 + e k))
      fun k ↦ ?_
    have hw₁ : 0 ≤ γ * q k ^ β := mul_nonneg hγ (Real.rpow_nonneg (hq k) β)
    have h1d := convexOn_nonnegOrthant_single (w₀ := (α + lam) * c k) concaveOn_log_one_add hw₁
    let pk : (Fin K → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj k
    exact (h1d.comp_linearMap pk).subset (fun _ he ↦ he k) hS
  have hL_strong : StrongConvexOn S 0 L := strongConvexOn_zero.mpr hL_conv
  have hx_mem : x ∈ S := fun k ↦ allocWaterfill_nonneg q c α γ β lam k
  have hderiv := hasFDerivWithinAt_allocLagrangian_aux (q := q) (c := c) (α := α) (γ := γ)
    (β := β) lam hx_mem
  intro e he_mem
  change allocLagrangian q c α γ β B x lam ≤ allocLagrangian q c α γ β B e lam
  rw [allocLagrangian_eq_sum, allocLagrangian_eq_sum]
  refine sub_le_sub_right ?_ (lam * B)
  have htan := hL_strong.add_add_le_of_hasFDerivWithinAt hx_mem he_mem hderiv
  have hgrad_nonneg : 0 ≤
      (∑ k : Fin K, ((α + lam) * c k - γ * q k ^ β / (1 + x k)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) (e - x) := by
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hden : 0 < (α + lam) * c k := mul_pos (by linarith) (hc k)
    rcases eq_or_lt_of_le (allocWaterfill_nonneg q c α γ β lam k) with hxk0 | hxk_pos
    · have hxk0' : x k = 0 := hxk0.symm
      have hle : γ * q k ^ β ≤ (α + lam) * c k := (allocWaterfill_eq_zero_iff hden).mp hxk0'
      rw [hxk0', add_zero, div_one, sub_zero]
      exact mul_nonneg (sub_nonneg.mpr hle) (he_mem k)
    · have hmarg : γ * q k ^ β / (1 + x k) = (α + lam) * c k :=
        allocWaterfill_marginal_eq_of_pos hden hxk_pos
      rw [hmarg, sub_self, zero_mul]
  simp only [zero_div, zero_mul, add_zero] at htan
  linarith

/-- At `lam = 0`, `allocWaterfill q c α γ β 0` is the unconstrained global minimizer of
`logAllocObj q c α γ β` over the nonnegative orthant `{e : Fin K → ℝ | ∀ k, 0 ≤ e k}`. -/
theorem isMinOn_allocWaterfill_zero {q c : Fin K → ℝ} {α γ β : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hc : ∀ k, 0 < c k) (hq : ∀ k, 0 ≤ q k) :
    IsMinOn (logAllocObj q c α γ β) {e : Fin K → ℝ | ∀ k, 0 ≤ e k}
      (allocWaterfill q c α γ β 0) := by
  have hmin := isMinOn_allocLagrangian_waterfill (q := q) (c := c) (α := α) (γ := γ)
    (β := β) (B := 0) (lam := 0) hα hγ hc hq le_rfl
  have hfun : (fun e ↦ allocLagrangian q c α γ β 0 e 0) = logAllocObj q c α γ β := by
    ext e
    simp [allocLagrangian_def]
  rw [← hfun]
  exact hmin

private lemma waterfill_coord_strict_lt {q c : Fin K → ℝ} {α γ β lam : ℝ} {k : Fin K}
    (hden : 0 < (α + lam) * c k) (hγ : 0 ≤ γ) (hqk : 0 ≤ q k) {y : ℝ} (hy : 0 ≤ y)
    (hne : allocWaterfill q c α γ β lam k ≠ y) :
    let x := allocWaterfill q c α γ β lam k
    (α + lam) * c k * x - γ * q k ^ β * Real.log (1 + x) <
      (α + lam) * c k * y - γ * q k ^ β * Real.log (1 + y) := by
  intro x
  rcases eq_or_lt_of_le (mul_nonneg hγ (Real.rpow_nonneg hqk β)) with hw0 | hw₁
  · have hx0 : x = 0 := by
      rw [show x = allocWaterfill q c α γ β lam k from rfl, allocWaterfill_eq_zero_iff hden,
        ← hw0]
      exact hden.le
    have hy_pos : 0 < y := lt_of_le_of_ne hy (fun h ↦ hne (hx0.trans h))
    simp only [← hw0, zero_mul, sub_zero, hx0, mul_zero]
    exact mul_pos hden hy_pos
  · have hsconv := strictConvexOn_nonnegOrthant_single (w₀ := (α + lam) * c k)
      strictConcaveOn_log_one_add hw₁
    have hx_nonneg : x ∈ Set.Ici (0 : ℝ) := allocWaterfill_nonneg q c α γ β lam k
    have h1x : 1 + x ≠ 0 := by linarith [Set.mem_Ici.mp hx_nonneg]
    have hderiv : HasDerivAt (fun t : ℝ ↦ (α + lam) * c k * t - γ * q k ^ β * Real.log (1 + t))
        ((α + lam) * c k - γ * q k ^ β / (1 + x)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
        simpa only [one_div] using h1.log h1x
      have hlin : HasDerivAt (fun t : ℝ ↦ (α + lam) * c k * t) ((α + lam) * c k) x := by
        simpa using (hasDerivAt_id x).const_mul ((α + lam) * c k)
      convert hlin.sub (hlog.const_mul (γ * q k ^ β)) using 1
      ring
    have hgrad : 0 ≤ ((α + lam) * c k - γ * q k ^ β / (1 + x)) * (y - x) := by
      rcases eq_or_lt_of_le (allocWaterfill_nonneg q c α γ β lam k) with hxk0 | hxk_pos
      · have hxk0' : x = 0 := hxk0.symm
        have hle : γ * q k ^ β ≤ (α + lam) * c k := (allocWaterfill_eq_zero_iff hden).mp hxk0'
        rw [hxk0', add_zero, div_one, sub_zero]
        exact mul_nonneg (sub_nonneg.mpr hle) hy
      · have hmarg : γ * q k ^ β / (1 + x) = (α + lam) * c k :=
          allocWaterfill_marginal_eq_of_pos hden hxk_pos
        rw [hmarg, sub_self, zero_mul]
    exact strictConvex_isMin_of_deriv_nonneg hsconv hx_nonneg hy hderiv hgrad hne

/-- KKT sufficiency for the logarithmic capacity allocation program: if `0 < α`, `0 < γ`,
`∀ k, 0 < c k`, `∀ k, 0 ≤ q k`, `0 ≤ lam`, primal feasibility
`∑ k, c k * allocWaterfill q c α γ β lam k ≤ B`, and complementary slackness
`lam * (∑ k, c k * allocWaterfill q c α γ β lam k - B) = 0`, then `allocWaterfill q c α γ β lam`
is the unique global minimizer of `logAllocObj q c α γ β` over `allocFeasibleSet c B` (even when
some coordinates `q k` vanish). -/
theorem alloc_kkt_sufficient {q c : Fin K → ℝ} {α γ β B lam : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hc : ∀ k, 0 < c k) (hq : ∀ k, 0 ≤ q k) (hlam : 0 ≤ lam)
    (hfeas : ∑ k, c k * allocWaterfill q c α γ β lam k ≤ B)
    (hslack : lam * (∑ k, c k * allocWaterfill q c α γ β lam k - B) = 0) :
    let eStar := allocWaterfill q c α γ β lam
    eStar ∈ allocFeasibleSet c B ∧
      IsMinOn (logAllocObj q c α γ β) (allocFeasibleSet c B) eStar ∧
      ∀ e ∈ allocFeasibleSet c B,
        IsMinOn (logAllocObj q c α γ β) (allocFeasibleSet c B) e → e = eStar := by
  intro eStar
  have heStar_mem : eStar ∈ allocFeasibleSet c B :=
    ⟨allocWaterfill_nonneg q c α γ β lam, hfeas⟩
  have hmin_lag := isMinOn_allocLagrangian_waterfill (q := q) (c := c) (α := α) (γ := γ)
    (β := β) (B := B) (lam := lam) hα hγ.le hc hq hlam
  have heStar_eq : allocLagrangian q c α γ β B eStar lam = logAllocObj q c α γ β eStar := by
    rw [allocLagrangian_def, hslack, add_zero]
  have heStar_min : IsMinOn (logAllocObj q c α γ β) (allocFeasibleSet c B) eStar := by
    intro e he_mem
    have h1 : allocLagrangian q c α γ β B eStar lam ≤ allocLagrangian q c α γ β B e lam :=
      hmin_lag he_mem.1
    have h2 : lam * (∑ k, c k * e k - B) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr he_mem.2)
    rw [heStar_eq, allocLagrangian_def] at h1
    exact h1.trans (add_le_of_nonpos_right h2)
  refine ⟨heStar_mem, heStar_min, fun e he_mem he_min ↦ ?_⟩
  by_contra hne
  have hk₀ : ∃ k₀ : Fin K, eStar k₀ ≠ e k₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext fun k ↦ (hall k).symm)
  obtain ⟨k₀, hk₀⟩ := hk₀
  have hterm_le : ∀ k ∈ Finset.univ,
      (α + lam) * c k * eStar k - γ * q k ^ β * Real.log (1 + eStar k) ≤
        (α + lam) * c k * e k - γ * q k ^ β * Real.log (1 + e k) := by
    intro k _
    rcases eq_or_ne (eStar k) (e k) with heq | hne_k
    · rw [heq]
    · have hden : 0 < (α + lam) * c k := mul_pos (by linarith) (hc k)
      exact (waterfill_coord_strict_lt hden hγ.le (hq k) (he_mem.1 k) hne_k).le
  have hden₀ : 0 < (α + lam) * c k₀ := mul_pos (by linarith) (hc k₀)
  have hterm_lt := waterfill_coord_strict_lt hden₀ hγ.le (hq k₀) (he_mem.1 k₀) hk₀
  have hsum_lt := Finset.sum_lt_sum hterm_le ⟨k₀, Finset.mem_univ k₀, hterm_lt⟩
  have hlag_lt : allocLagrangian q c α γ β B eStar lam < allocLagrangian q c α γ β B e lam := by
    rw [allocLagrangian_eq_sum, allocLagrangian_eq_sum]
    exact sub_lt_sub_right hsum_lt (lam * B)
  have h2 : lam * (∑ k, c k * e k - B) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr he_mem.2)
  rw [heStar_eq, allocLagrangian_def] at hlag_lt
  have hobj_lt : logAllocObj q c α γ β eStar < logAllocObj q c α γ β e :=
    hlag_lt.trans_le (add_le_of_nonpos_right h2)
  exact absurd (he_min heStar_mem) (not_le_of_gt hobj_lt)

/-- Lagrangian saddle-point property at a KKT multiplier `lamStar ≥ 0`: for every `e` in the
nonnegative orthant and every `lam ≥ 0`,
`allocLagrangian q c α γ β B eStar lam ≤ allocLagrangian q c α γ β B eStar lamStar ≤
allocLagrangian q c α γ β B e lamStar`. -/
theorem allocLagrangian_saddle {q c : Fin K → ℝ} {α γ β B lamStar : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hc : ∀ k, 0 < c k) (hq : ∀ k, 0 ≤ q k) (hlamStar : 0 ≤ lamStar)
    (hfeas : ∑ k, c k * allocWaterfill q c α γ β lamStar k ≤ B)
    (hslack : lamStar * (∑ k, c k * allocWaterfill q c α γ β lamStar k - B) = 0)
    {e : Fin K → ℝ} (he : ∀ k, 0 ≤ e k) {lam : ℝ} (hlam : 0 ≤ lam) :
    let eStar := allocWaterfill q c α γ β lamStar
    allocLagrangian q c α γ β B eStar lam ≤ allocLagrangian q c α γ β B eStar lamStar ∧
      allocLagrangian q c α γ β B eStar lamStar ≤ allocLagrangian q c α γ β B e lamStar := by
  intro eStar
  refine ⟨?_, isMinOn_allocLagrangian_waterfill hα hγ hc hq hlamStar he⟩
  rw [allocLagrangian_def, allocLagrangian_def, hslack, add_zero]
  have hle : lam * (∑ k, c k * eStar k - B) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hfeas)
  linarith

end WaterfillKKT

section ClosedFormTheorem

variable {K : ℕ}

private lemma sum_waterfill_strict_lt_of_lt {q c : Fin K → ℝ} {α γ β lam₁ lam₂ : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hc : ∀ k, 0 < c k) (hq : ∀ k, 0 ≤ q k)
    (hlam₁ : 0 ≤ lam₁) (hlam : lam₁ < lam₂)
    (hsum_pos : 0 < ∑ k, c k * allocWaterfill q c α γ β lam₁ k) :
    ∑ k, c k * allocWaterfill q c α γ β lam₂ k <
      ∑ k, c k * allocWaterfill q c α γ β lam₁ k := by
  have hk₀ : ∃ k₀ : Fin K, 0 < allocWaterfill q c α γ β lam₁ k₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∀ k, allocWaterfill q c α γ β lam₁ k = 0 :=
      fun k ↦ le_antisymm (hall k) (allocWaterfill_nonneg q c α γ β lam₁ k)
    simp [hzero] at hsum_pos
  obtain ⟨k₀, hk₀⟩ := hk₀
  refine Finset.sum_lt_sum
    (fun k _ ↦ mul_le_mul_of_nonneg_left
      (allocWaterfill_le_of_le hα hγ (hc k) (hq k) hlam₁ hlam.le) (hc k).le)
    ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left
      (allocWaterfill_lt_of_lt_of_pos hα (hc k₀) hlam₁ hlam hk₀) (hc k₀)⟩

/-- Existence and uniqueness of the dual KKT multiplier `lamStar ≥ 0` for the logarithmic capacity
allocation program when `0 < α`, `0 < γ`, `∀ k, 0 < c k`, `∀ k, 0 ≤ q k`, and `0 < B`. -/
theorem existsUnique_alloc_kkt_multiplier {q c : Fin K → ℝ} {α γ β B : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hc : ∀ k, 0 < c k) (hq : ∀ k, 0 ≤ q k) (hB : 0 < B) :
    ∃! lamStar : ℝ, 0 ≤ lamStar ∧
      ∑ k, c k * allocWaterfill q c α γ β lamStar k ≤ B ∧
      lamStar * (∑ k, c k * allocWaterfill q c α γ β lamStar k - B) = 0 := by
  set S : ℝ → ℝ := fun lam ↦ ∑ k, c k * allocWaterfill q c α γ β lam k
  rcases le_or_gt (S 0) B with hS0_le | hB_lt_S0
  · refine ⟨0, ⟨le_rfl, hS0_le, zero_mul _⟩, fun lam ⟨hlam_nonneg, _, hslack⟩ ↦ ?_⟩
    by_contra hne
    have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nonneg (Ne.symm hne)
    rcases eq_or_lt_of_le hS0_le with hS0_eq | hS0_lt
    · have hS0_pos : 0 < S 0 := hS0_eq ▸ hB
      have hS_lt : S lam < S 0 :=
        sum_waterfill_strict_lt_of_lt hα hγ.le hc hq le_rfl hlam_pos hS0_pos
      have hne0 : S lam - B ≠ 0 := by linarith
      exact (mul_ne_zero hlam_pos.ne' hne0) hslack
    · have hS_le : S lam ≤ S 0 :=
        allocWaterfill_sum_antitoneOn hα hγ.le hc hq le_rfl hlam_nonneg hlam_nonneg
      have hne0 : S lam - B ≠ 0 := by linarith
      exact (mul_ne_zero hlam_pos.ne' hne0) hslack
  · set lamMax : ℝ := ∑ j, γ * q j ^ β / c j
    have hlamMax_nonneg : 0 ≤ lamMax :=
      Finset.sum_nonneg fun j _ ↦
        div_nonneg (mul_nonneg hγ.le (Real.rpow_nonneg (hq j) β)) (hc j).le
    have hS_lamMax : S lamMax = 0 := by
      simp only [S, lamMax, allocWaterfill_eq_zero_of_sum_le hα hγ.le hc hq,
        mul_zero, Finset.sum_const_zero]
    have hcont : ContinuousOn S (Set.Icc 0 lamMax) :=
      (continuousOn_allocWaterfill_sum hα hc).mono Set.Icc_subset_Ici_self
    have hB_mem : B ∈ Set.Icc (S lamMax) (S 0) := by
      rw [hS_lamMax]
      exact ⟨hB.le, hB_lt_S0.le⟩
    obtain ⟨lamStar, hlamStar_mem, hS_lamStar⟩ :=
      intermediate_value_Icc' hlamMax_nonneg hcont hB_mem
    have hslackStar : lamStar * (∑ k, c k * allocWaterfill q c α γ β lamStar k - B) = 0 := by
      change lamStar * (S lamStar - B) = 0
      rw [hS_lamStar, sub_self, mul_zero]
    refine ⟨lamStar, ⟨hlamStar_mem.1, hS_lamStar.le, hslackStar⟩,
      fun lam ⟨hlam_nonneg, hfeas, hslack⟩ ↦ ?_⟩
    have hlam_pos : 0 < lam := by
      rcases eq_or_lt_of_le hlam_nonneg with h0 | hpos
      · exfalso
        have hS_le : S lam ≤ B := hfeas
        rw [← h0] at hS_le
        linarith
      · exact hpos
    have hS_lam : S lam = B := by
      have hsub0 : S lam - B = 0 := (mul_eq_zero.mp hslack).resolve_left hlam_pos.ne'
      linarith
    rcases lt_trichotomy lam lamStar with hlt | heq | hgt
    · have hS_lt := sum_waterfill_strict_lt_of_lt hα hγ.le hc hq hlam_nonneg hlt
        (hS_lam.symm ▸ hB)
      linarith
    · exact heq
    · have hS_lt := sum_waterfill_strict_lt_of_lt hα hγ.le hc hq hlamStar_mem.1 hgt
        (hS_lamStar.symm ▸ hB)
      linarith

/-- Closed-form solution theorem for the logarithmic capacity allocation program: for `0 < α`,
`0 < γ`, `∀ k, 0 < c k`, `∀ k, 0 ≤ q k`, and `0 < B`, there exists a unique dual multiplier
`lamStar ≥ 0` satisfying primal feasibility and complementary slackness; `eStar := allocWaterfill q
c α γ β lamStar` is the unique global minimizer of `logAllocObj q c α γ β` over
`allocFeasibleSet c B`; when `0 < lamStar` the budget constraint is active (`∑ k, c k * eStar k =
B`); and when `lamStar = 0` the unconstrained optimum over the nonnegative orthant is feasible
(`∑ k, c k * allocWaterfill q c α γ β 0 k ≤ B`). -/
theorem alloc_closed_form_theorem {q c : Fin K → ℝ} {α γ β B : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hc : ∀ k, 0 < c k) (hq : ∀ k, 0 ≤ q k) (hB : 0 < B) :
    ∃ lamStar : ℝ,
      0 ≤ lamStar ∧
      (∀ lam' : ℝ, 0 ≤ lam' →
        ∑ k, c k * allocWaterfill q c α γ β lam' k ≤ B →
        lam' * (∑ k, c k * allocWaterfill q c α γ β lam' k - B) = 0 →
        lam' = lamStar) ∧
      let eStar := allocWaterfill q c α γ β lamStar
      eStar ∈ allocFeasibleSet c B ∧
      IsMinOn (logAllocObj q c α γ β) (allocFeasibleSet c B) eStar ∧
      (∀ e ∈ allocFeasibleSet c B,
        IsMinOn (logAllocObj q c α γ β) (allocFeasibleSet c B) e → e = eStar) ∧
      (0 < lamStar → ∑ k, c k * eStar k = B) ∧
      (lamStar = 0 → ∑ k, c k * allocWaterfill q c α γ β 0 k ≤ B) := by
  obtain ⟨lamStar, ⟨hlam_nonneg, hfeas, hslack⟩, huniq⟩ :=
    existsUnique_alloc_kkt_multiplier hα hγ hc hq hB
  obtain ⟨heStar_mem, heStar_min, heStar_uniq⟩ :=
    alloc_kkt_sufficient hα hγ hc hq hlam_nonneg hfeas hslack
  refine ⟨lamStar, hlam_nonneg, fun lam' h1 h2 h3 ↦ huniq lam' ⟨h1, h2, h3⟩,
    heStar_mem, heStar_min, heStar_uniq, fun hpos ↦ ?_, fun h0 ↦ ?_⟩
  · have hsub : ∑ k, c k * allocWaterfill q c α γ β lamStar k - B = 0 :=
      (mul_eq_zero.mp hslack).resolve_left hpos.ne'
    linarith
  · simpa [h0] using hfeas

/-- Characterization of the unconstrained regime $\lambda^{\star} = 0$: under KKT feasibility and
complementary slackness, $\lambda^{\star} = 0$ holds if and only if the unconstrained water-filling
optimum at $\lambda = 0$ satisfies the budget constraint. -/
theorem alloc_unconstrained_feasible_iff {q c : Fin K → ℝ} {α γ β B lamStar : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hc : ∀ k, 0 < c k) (hq : ∀ k, 0 ≤ q k) (hB : 0 < B)
    (hlamStar : 0 ≤ lamStar)
    (hfeas : ∑ k, c k * allocWaterfill q c α γ β lamStar k ≤ B)
    (hslack : lamStar * (∑ k, c k * allocWaterfill q c α γ β lamStar k - B) = 0) :
    lamStar = 0 ↔ ∑ k, c k * allocWaterfill q c α γ β 0 k ≤ B := by
  refine ⟨fun h0 ↦ ?_, fun h0_le ↦ ?_⟩
  · simpa [h0] using hfeas
  · obtain ⟨lam₀, _, huniq⟩ := existsUnique_alloc_kkt_multiplier hα hγ hc hq hB
    have hlamStar_eq := huniq lamStar ⟨hlamStar, hfeas, hslack⟩
    have hzero_eq := huniq 0 ⟨le_rfl, h0_le, zero_mul _⟩
    exact hlamStar_eq.trans hzero_eq.symm

/-- Lagrangian strong duality for the logarithmic capacity allocation program: under `0 < α`,
`0 < γ`, `∀ k, 0 < c k`, `∀ k, 0 ≤ q k`, and `0 < B`, there exists `lamStar ≥ 0` such that
`eStar := allocWaterfill q c α γ β lamStar` achieves the constrained primal minimum over
`allocFeasibleSet c B` and equals the supremum (attained maximum) of the Lagrangian dual function
$g(\lambda) = \inf_{e \ge 0} \mathcal{L}(e, \lambda)$ over $\lambda \ge 0$. -/
theorem alloc_strong_duality {q c : Fin K → ℝ} {α γ β B : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hc : ∀ k, 0 < c k) (hq : ∀ k, 0 ≤ q k) (hB : 0 < B) :
    ∃ lamStar ≥ 0,
      let eStar := allocWaterfill q c α γ β lamStar
      eStar ∈ allocFeasibleSet c B ∧
      IsMinOn (logAllocObj q c α γ β) (allocFeasibleSet c B) eStar ∧
      IsGreatest
        {d : ℝ | ∃ lam : ℝ, 0 ≤ lam ∧
          ∀ e : Fin K → ℝ, (∀ k, 0 ≤ e k) → d ≤ allocLagrangian q c α γ β B e lam}
        (logAllocObj q c α γ β eStar) := by
  obtain ⟨lamStar, ⟨hlamStar, hfeas, hslack⟩, _⟩ :=
    existsUnique_alloc_kkt_multiplier hα hγ hc hq hB
  obtain ⟨heStar_mem, heStar_min, _⟩ :=
    alloc_kkt_sufficient hα hγ hc hq hlamStar hfeas hslack
  refine ⟨lamStar, hlamStar, heStar_mem, heStar_min, ⟨lamStar, hlamStar, fun e he ↦ ?_⟩, ?_⟩
  · have hsad := allocLagrangian_saddle hα hγ.le hc hq hlamStar hfeas hslack he hlamStar
    have heStar_eq : allocLagrangian q c α γ β B (allocWaterfill q c α γ β lamStar) lamStar =
        logAllocObj q c α γ β (allocWaterfill q c α γ β lamStar) := by
      rw [allocLagrangian_def, hslack, add_zero]
    exact heStar_eq ▸ hsad.2
  · rintro d ⟨lam, hlam, hd⟩
    have hweak := hd (allocWaterfill q c α γ β lamStar) (allocWaterfill_nonneg q c α γ β lamStar)
    have hsad := allocLagrangian_saddle hα hγ.le hc hq hlamStar hfeas hslack
      (allocWaterfill_nonneg q c α γ β lamStar) hlam
    have heStar_eq : allocLagrangian q c α γ β B (allocWaterfill q c α γ β lamStar) lamStar =
        logAllocObj q c α γ β (allocWaterfill q c α γ β lamStar) := by
      rw [allocLagrangian_def, hslack, add_zero]
    exact hweak.trans (heStar_eq ▸ hsad.1)

/-- On the active set where the water-filling allocation is strictly positive, for fixed positive
cost `c₀` and exponent `β > 0`, the water-filling value is strictly increasing in the layer
quality score `qVal ≥ 0`. -/
theorem allocWaterfill_strictMonoOn_active {α γ β c₀ lam : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hc₀ : 0 < c₀) (hden : 0 < α + lam) :
    StrictMonoOn (fun qVal : ℝ ↦ max (γ * qVal ^ β / ((α + lam) * c₀) - 1) 0)
      {qVal : ℝ | 0 ≤ qVal ∧ 0 < max (γ * qVal ^ β / ((α + lam) * c₀) - 1) 0} := by
  intro q₁ hq₁ q₂ hq₂ hq12
  have hprod : 0 < (α + lam) * c₀ := mul_pos hden hc₀
  have hq₁_pos : 0 < q₁ := by
    by_contra hle
    push Not at hle
    have hq₁0 : q₁ = 0 := le_antisymm hle hq₁.1
    have hpow0 : (0 : ℝ) ^ β = 0 := Real.zero_rpow hβ.ne'
    have hsub_neg : γ * q₁ ^ β / ((α + lam) * c₀) - 1 ≤ 0 := by
      rw [hq₁0, hpow0, mul_zero, zero_div, zero_sub]
      linarith
    have hmax0 : max (γ * q₁ ^ β / ((α + lam) * c₀) - 1) 0 = 0 := max_eq_right hsub_neg
    linarith [hq₁.2]
  have hpow_lt : q₁ ^ β < q₂ ^ β := Real.rpow_lt_rpow hq₁_pos.le hq12 hβ
  have hdiv_lt : γ * q₁ ^ β / ((α + lam) * c₀) - 1 <
      γ * q₂ ^ β / ((α + lam) * c₀) - 1 :=
    sub_lt_sub_right (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hpow_lt hγ) hprod) 1
  have hsub₁_pos : 0 < γ * q₁ ^ β / ((α + lam) * c₀) - 1 := by
    by_contra hle
    push Not at hle
    have hmax0 : max (γ * q₁ ^ β / ((α + lam) * c₀) - 1) 0 = 0 := max_eq_right hle
    linarith [hq₁.2]
  dsimp only
  rw [max_eq_left hsub₁_pos.le]
  exact lt_max_of_lt_left hdiv_lt

/-- Generalize monotonicity to non-decreasing costs: for two layers `j` and `k` with
`0 < c k ≤ c j`, if `β > 0`, `α + lam > 0`, `0 ≤ q j < q k`, and layer `k` is active
(`0 < allocWaterfill q c α γ β lam k`), then layer `k` receives strictly more capacity than
layer `j`. -/
theorem allocWaterfill_lt_of_le_cost {q c : Fin K → ℝ} {α γ β lam : ℝ} {j k : Fin K}
    (hγ : 0 < γ) (hβ : 0 < β) (hck : 0 < c k) (hcost : c k ≤ c j) (hden : 0 < α + lam)
    (hqj : 0 ≤ q j) (hqjk : q j < q k) (hk_act : 0 < allocWaterfill q c α γ β lam k) :
    allocWaterfill q c α γ β lam j < allocWaterfill q c α γ β lam k := by
  have hprod_k : 0 < (α + lam) * c k := mul_pos hden hck
  have hk_gt : (α + lam) * c k < γ * q k ^ β := (allocWaterfill_pos_iff hprod_k).mp hk_act
  have hk_sub : 0 < γ * q k ^ β / ((α + lam) * c k) - 1 := by
    rw [sub_pos, one_lt_div hprod_k]
    exact hk_gt
  rw [allocWaterfill_def, allocWaterfill_def, max_eq_left hk_sub.le]
  refine max_lt (sub_lt_sub_right ?_ 1) hk_sub
  have hj_lt_k : q j ^ β < q k ^ β := by
    rcases eq_or_lt_of_le hqj with h0 | hpos
    · rw [← h0, Real.zero_rpow hβ.ne']
      exact Real.rpow_pos_of_pos (hqj.trans_lt hqjk) β
    · exact Real.rpow_lt_rpow hpos.le hqjk hβ
  have hnum_nonneg : 0 ≤ γ * q j ^ β := mul_nonneg hγ.le (Real.rpow_nonneg hqj β)
  have hprod_le : (α + lam) * c k ≤ (α + lam) * c j :=
    mul_le_mul_of_nonneg_left hcost hden.le
  have h1 : γ * q j ^ β / ((α + lam) * c j) ≤ γ * q j ^ β / ((α + lam) * c k) :=
    div_le_div_of_nonneg_left hnum_nonneg hprod_k hprod_le
  have h2 : γ * q j ^ β / ((α + lam) * c k) < γ * q k ^ β / ((α + lam) * c k) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hj_lt_k hγ) hprod_k
  exact h1.trans_lt h2

/-- For two layers `j` and `k` with equal positive costs `c j = c k`, if `β > 0`, `α + lam > 0`,
`0 ≤ q j < q k`, and layer `k` is active (`0 < allocWaterfill q c α γ β lam k`), then layer `k`
receives strictly more capacity than layer `j`. In particular, this holds whenever both `j` and
`k` belong to the active set `{i | 0 < allocWaterfill q c α γ β lam i}`. -/
theorem allocWaterfill_lt_of_lt_of_eq_cost {q c : Fin K → ℝ} {α γ β lam : ℝ} {j k : Fin K}
    (hγ : 0 < γ) (hβ : 0 < β) (hcj : 0 < c j) (hcost : c j = c k) (hden : 0 < α + lam)
    (hqj : 0 ≤ q j) (hqjk : q j < q k) (hk_act : 0 < allocWaterfill q c α γ β lam k) :
    allocWaterfill q c α γ β lam j < allocWaterfill q c α γ β lam k :=
  allocWaterfill_lt_of_le_cost hγ hβ (hcost ▸ hcj) hcost.symm.le hden hqj hqjk hk_act

/-- Active-set monotonicity on `{i : Fin K | 0 < allocWaterfill q c α γ β lam i}`: for any two
active layers `j, k` with equal positive costs `c j = c k`, if `β > 0`, `α + lam > 0`, and
`0 ≤ q j < q k`, then `allocWaterfill q c α γ β lam j < allocWaterfill q c α γ β lam k`. -/
theorem allocWaterfill_lt_of_mem_active {q c : Fin K → ℝ} {α γ β lam : ℝ} {j k : Fin K}
    (hγ : 0 < γ) (hβ : 0 < β) (hcj : 0 < c j) (hcost : c j = c k) (hden : 0 < α + lam)
    (hqj : 0 ≤ q j)
    (_hj : j ∈ {i : Fin K | 0 < allocWaterfill q c α γ β lam i})
    (hk : k ∈ {i : Fin K | 0 < allocWaterfill q c α γ β lam i})
    (hqjk : q j < q k) :
    allocWaterfill q c α γ β lam j < allocWaterfill q c α γ β lam k :=
  allocWaterfill_lt_of_lt_of_eq_cost hγ hβ hcj hcost hden hqj hqjk hk

end ClosedFormTheorem

end Papers.arxiv_2603_00910
