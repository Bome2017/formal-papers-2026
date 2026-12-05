module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Rinne, Yury Nikulin, Marko M. Mäkelä,
   "KKT conditions for optimization with generalized invex fuzzy functions", arXiv:2603.00125v1,
   https://arxiv.org/abs/2603.00125v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00125.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Vector Minimization, Proper Efficiency, and `V`-Invexity (`arXiv:2603.00125v1`, §§4.1–4.3)

Formalization of Subsections 4.1, 4.2, and 4.3 of `arXiv:2603.00125v1` (*KKT conditions for
optimization with generalized invex fuzzy functions*, Ville Rinne, Yury Nikulin, Marko M. Mäkelä):
1. **§4.1**: Pareto and weak Pareto characterizations on `EuclideanSpace ℝ (Fin n)`, strict
   separation on `ℝ²`, Benson's convex weighted-sum characterization (minimizer and difference-sum
   forms), positive-weight sufficiency, closedness of `ineqFeasibleSet g`, and compact existence.
2. **§4.2**: `j ≠ i` trade-off ratio characterization of Geoffrion proper efficiency and explicit
   positive scalarization bound `geoffrionScalarBound lam = (p - 1) * max_{i, j} (lam j / lam i)`.
3. **§4.3**: common-kernel invex embedding into `IsVInvexOn`, componentwise invexity under
   `β_i • η`, Clarke–Fritz John necessity without invexity, and nonsmooth Jeyakumar–Mond theorem.

## Main declarations

- **§4.1**: `isEfficient_vmp_iff`, `isWeaklyEfficient_vmp_iff`,
  `isEfficient_implies_isWeaklyEfficient`, `exists_isWeaklyEfficient_not_isEfficient_euclidean`,
  `isMinOn_weightedObj_iff_sum_sub_nonneg`,
  `isWeaklyEfficient_iff_exists_nonneg_ne_zero_isMinOn_weightedObj`,
  `isWeaklyEfficient_iff_exists_nonneg_ne_zero_sum_sub_nonneg`,
  `isEfficient_of_pos_weights_isMinOn`, `exists_closed_ineqFeasibleSet_no_isEfficient`,
  `isClosed_ineqFeasibleSet_of_lowerSemicontinuous`, `isClosed_ineqFeasibleSet_of_isLLCOn_univ`,
  `continuousOn_weightedObj_of_isVectorLLCOn`,
  `exists_isMinOn_weightedObj_and_isEfficient_of_isCompact`, `exists_isEfficient_of_isCompact`.
- **§4.2**: `isGeoffrionProperlyEfficient_vmp_iff`, `geoffrionScalarBound`,
  `geoffrionScalarBound_def`, `geoffrionScalarBound_nonneg`, `geoffrionScalarBound_pos`,
  `isGeoffrionProperlyEfficient_of_pos_weights_isMinOn`, `exists_tradeoff_le_geoffrionScalarBound`,
  `isGeoffrionProperlyEfficient_with_geoffrionScalarBound`.
- **§4.3**: `isInvexOn_component_of_isVInvexOn`, `isVInvexAtWRT_of_forall_isInvexAtWRT`,
  `isVInvexOn_of_forall_isInvexAtWRT`,
  `exists_clarkeGradSubdiff_combo_eq_zero_of_isWeaklyEfficient`,
  `isWeaklyEfficient_of_clarkeGradSubdiff_combo_eq_zero_at`,
  `isWeaklyEfficient_of_clarkeGradSubdiff_combo_eq_zero`,
  `isWeaklyEfficient_iff_exists_clarkeGradSubdiff_combo_eq_zero`,
  `exists_nonsmooth_isVInvexOn_isWeaklyEfficient`.

## Source correspondence

Anchored to `paper1__1___1_.tex` (`arXiv:2603.00125v1`, L349–583):
- `\label{secPar}`, `\label{wPar}` (L351–371): `isEfficient_vmp_iff`,
  `isWeaklyEfficient_vmp_iff`, `isEfficient_implies_isWeaklyEfficient`,
  `exists_isWeaklyEfficient_not_isEfficient_euclidean`.
- `\label{sufnecpar_convex}` (L384–439): `isMinOn_weightedObj_iff_sum_sub_nonneg`,
  `isWeaklyEfficient_iff_exists_nonneg_ne_zero_isMinOn_weightedObj`,
  `isWeaklyEfficient_iff_exists_nonneg_ne_zero_sum_sub_nonneg`.
- Scalarization, feasible closedness, and compact existence (L441–451):
  `isEfficient_of_pos_weights_isMinOn`, `exists_closed_ineqFeasibleSet_no_isEfficient`,
  `isClosed_ineqFeasibleSet_of_lowerSemicontinuous`, `isClosed_ineqFeasibleSet_of_isLLCOn_univ`,
  `continuousOn_weightedObj_of_isVectorLLCOn`,
  `exists_isMinOn_weightedObj_and_isEfficient_of_isCompact`, `exists_isEfficient_of_isCompact`.
- `\label{sec:geoffrion}`, `\label{eq:bounded-tradeoff}` (L454–466):
  `isGeoffrionProperlyEfficient_vmp_iff`.
- `\label{thm:geo}` (L470–492): `geoffrionScalarBound`, `geoffrionScalarBound_def`,
  `geoffrionScalarBound_nonneg`, `geoffrionScalarBound_pos`,
  `isGeoffrionProperlyEfficient_of_pos_weights_isMinOn`, `exists_tradeoff_le_geoffrionScalarBound`,
  `isGeoffrionProperlyEfficient_with_geoffrionScalarBound`.
- `\label{vinvex}` & invex-to-`V`-invex remarks (L495–505): `isInvexOn_component_of_isVInvexOn`,
  `isVInvexAtWRT_of_forall_isInvexAtWRT`, `isVInvexOn_of_forall_isInvexAtWRT`.
- `\label{WP}` (L509–581): `exists_clarkeGradSubdiff_combo_eq_zero_of_isWeaklyEfficient`,
  `isWeaklyEfficient_of_clarkeGradSubdiff_combo_eq_zero_at`,
  `isWeaklyEfficient_of_clarkeGradSubdiff_combo_eq_zero`,
  `isWeaklyEfficient_iff_exists_clarkeGradSubdiff_combo_eq_zero`,
  `exists_nonsmooth_isVInvexOn_isWeaklyEfficient`.

## Formalization Notes

- `\label{sufnecpar_convex}` (L384–403): the statement writes `λ ∈ ℝ^p_{≥ 0}` without excluding
  `λ = 0` or `p = 0`, whereas proof lines L421 & L431 require `λ ∈ ℝ^p_{≥ 0} \ {0}` (`p ≥ 1`).
- `\label{thm:geo}` (L478): `M = (p - 1) max_{i, j} (λ_j / λ_i)` equals `0` for `p = 1` (where any
  `M > 0` works vacuously) and is strictly positive for `2 ≤ p` (`geoffrionScalarBound_pos`), while
  `(F u i - F x i) / (F x j - F u j) ≤ geoffrionScalarBound lam` holds for all `[NeZero p]`.
- `\label{WP}` proof `(⇐)` (L572–579): multiplying `f_i(x*) - f_i(u) ≥ β_i(x*; u) ξ_i^T η(x*; u)`
  by `τ_i` yields `∑ τ_i β_i(x*; u) ξ_i` rather than `∑ τ_i ξ_i = 0`; dividing first by
  `β_i(x*; u) > 0` gives `0 = (∑ τ_i ξ_i)^T η(x*; u) ≤ ∑ (τ_i / β_i(x*; u)) (f_i(x*) - f_i(u)) < 0`.
-/

public section

namespace Papers.arxiv_2603_00125

open Filter Set VariationalAnalysis Multiobjective
open scoped Topology Pointwise InnerProductSpace BigOperators

/-! ### 4.1 Vector Minimization, Pareto Optimality, Scalarization, and Existence -/

section ParetoAndScalarization

variable {n m p : ℕ}

/-- Componentwise VMP characterization of Pareto optimality (`IsEfficient X F xStar`). -/
theorem isEfficient_vmp_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    IsEfficient X F xStar ↔ xStar ∈ X ∧
      ¬ ∃ x ∈ X, (∀ i : Fin p, F x i ≤ F xStar i) ∧ ∃ i : Fin p, F x i < F xStar i := by
  simp only [isEfficient_iff, Pi.lt_def, Pi.le_def, not_exists, not_and]

/-- Componentwise VMP characterization of weak Pareto optimality (`IsWeaklyEfficient X F xStar`). -/
theorem isWeaklyEfficient_vmp_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    IsWeaklyEfficient X F xStar ↔ xStar ∈ X ∧ ¬ ∃ x ∈ X, ∀ i : Fin p, F x i < F xStar i := by
  simp only [isWeaklyEfficient_iff, stronglyDominates_iff, not_exists, not_and]

/-- For `[NeZero p]`, every Pareto optimal solution of a VMP is also weakly Pareto optimal. -/
theorem isEfficient_implies_isWeaklyEfficient [NeZero p] {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : IsEfficient X F xStar) : IsWeaklyEfficient X F xStar := h.isWeaklyEfficient

/-- Strict non-converse witness on `EuclideanSpace ℝ (Fin 2)`: a weakly Pareto optimal solution
need not be Pareto optimal. -/
theorem exists_isWeaklyEfficient_not_isEfficient_euclidean :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2))) (F : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (xStar : EuclideanSpace ℝ (Fin 2)),
      IsWeaklyEfficient X F xStar ∧ ¬ IsEfficient X F xStar := by
  let e := WithLp.equiv 2 (Fin 2 → ℝ)
  let S : Set (Fin 2 → ℝ) := {v | 1 ≤ v 0 ∧ 1 ≤ v 1}
  have hrange : S ⊆ Set.range e := fun v _ ↦ ⟨e.symm v, e.apply_symm_apply v⟩
  refine ⟨e ⁻¹' S, id ∘ e, e.symm ![1, 2], ?_, ?_⟩
  · rw [isWeaklyEfficient_preimage_iff hrange, e.apply_symm_apply]
    exact isWeaklyEfficient_boxGeOne_witness
  · rw [isEfficient_preimage_iff hrange, e.apply_symm_apply]
    exact not_isEfficient_boxGeOne_witness

/-- Equivalence between `IsMinOn (weightedObj lam F) X u` and nonnegative weighted difference sums.
-/
theorem isMinOn_weightedObj_iff_sum_sub_nonneg {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} {lam : Fin p → ℝ} {u : EuclideanSpace ℝ (Fin n)} :
    IsMinOn (weightedObj lam F) X u ↔ ∀ x ∈ X, 0 ≤ ∑ i : Fin p, lam i * (F x i - F u i) := by
  simp only [isMinOn_iff, weightedObj_apply]
  refine forall₂_congr fun x _ ↦ ?_
  rw [show ∑ i : Fin p, lam i * (F x i - F u i) =
    ∑ i : Fin p, lam i * F x i - ∑ i : Fin p, lam i * F u i by
      simp only [mul_sub, Finset.sum_sub_distrib], sub_nonneg]

/-- Convex weighted-sum characterization of weak Pareto optimality: when `X` is convex, each
`F · i` is convex on `X`, and `u ∈ X` (`[NeZero p]`), `u` is weakly Pareto optimal iff `u` minimizes
`weightedObj lam F` on `X` for some nonnegative nonzero `lam : Fin p → ℝ`. -/
theorem isWeaklyEfficient_iff_exists_nonneg_ne_zero_isMinOn_weightedObj [NeZero p]
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hX : Convex ℝ X)
    (hF : ∀ i : Fin p, ConvexOn ℝ X (fun x ↦ F x i)) (hu : u ∈ X) :
    IsWeaklyEfficient X F u ↔
      ∃ lam : Fin p → ℝ, (∀ i, 0 ≤ lam i) ∧ lam ≠ 0 ∧ IsMinOn (weightedObj lam F) X u := by
  refine ⟨fun hW ↦ ?_, fun ⟨lam, hlam_nn, hlam_ne, hmin⟩ ↦ ?_⟩
  · obtain ⟨_, lam, hlam_nn, hlam_sum, hmin⟩ :=
      (isWeaklyEfficient_iff_exists_nonneg_sum_one_isMinOn hX hF).mp hW
    exact ⟨lam, hlam_nn, fun h0 ↦ by simp [h0] at hlam_sum, hmin⟩
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hlam_ne
    exact isWeaklyEfficient_of_isMinOn_weightedObj hu hlam_nn
      ⟨i₀, lt_of_le_of_ne (hlam_nn i₀) (Ne.symm hi₀)⟩ hmin

/-- Difference-sum form of the convex weighted-sum characterization of weak Pareto optimality. -/
theorem isWeaklyEfficient_iff_exists_nonneg_ne_zero_sum_sub_nonneg [NeZero p]
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hX : Convex ℝ X)
    (hF : ∀ i : Fin p, ConvexOn ℝ X (fun x ↦ F x i)) (hu : u ∈ X) :
    IsWeaklyEfficient X F u ↔ ∃ lam : Fin p → ℝ, (∀ i, 0 ≤ lam i) ∧ lam ≠ 0 ∧
      ∀ x ∈ X, 0 ≤ ∑ i : Fin p, lam i * (F x i - F u i) := by
  rw [isWeaklyEfficient_iff_exists_nonneg_ne_zero_isMinOn_weightedObj hX hF hu]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    isMinOn_weightedObj_iff_sum_sub_nonneg

/-- Minimizing `weightedObj lam F` on `X` at `u ∈ X` with strictly positive weights `∀ i, 0 < lam i`
guarantees Pareto optimality without convexity assumptions. -/
theorem isEfficient_of_pos_weights_isMinOn {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} {lam : Fin p → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ X) (hlam : ∀ i : Fin p, 0 < lam i) (hmin : IsMinOn (weightedObj lam F) X u) :
    IsEfficient X F u := isEfficient_of_isMinOn_weightedObj hu hlam hmin

/-- An inequality-constrained feasible set `ineqFeasibleSet g` (even with LLC constraints) need not
admit a Pareto optimal solution when compactness fails. -/
theorem exists_closed_ineqFeasibleSet_no_isEfficient :
    ∃ (g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (F : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ),
      (∀ j, IsLLCOn Set.univ (g j)) ∧ (ineqFeasibleSet g).Nonempty ∧
        ¬ ∃ u ∈ ineqFeasibleSet g, IsEfficient (ineqFeasibleSet g) F u := by
  let g₀ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  refine ⟨g₀, fun x _ ↦ x 0,
    fun _ ↦ isLLCOn_iff.mpr fun _ _ ↦ ⟨0, le_rfl, Set.univ, Filter.univ_mem, by simp [g₀]⟩,
    ⟨0, mem_ineqFeasibleSet_iff.mpr fun _ ↦ le_rfl⟩, fun ⟨u, _, hEff⟩ ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ u 0 - 1
  have hy_lt : (fun _ : Fin 1 ↦ y 0) < (fun _ : Fin 1 ↦ u 0) := by
    refine Pi.lt_def.mpr ⟨fun _ ↦ ?_, 0, ?_⟩ <;> simp [y]
  exact hEff.not_lt (mem_ineqFeasibleSet_iff.mpr fun _ ↦ le_rfl) hy_lt

/-- If every constraint `g j` is lower semicontinuous, then `ineqFeasibleSet g` is closed. -/
theorem isClosed_ineqFeasibleSet_of_lowerSemicontinuous {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ j : Fin m, LowerSemicontinuous (g j)) : IsClosed (ineqFeasibleSet g) := by
  have heq : ineqFeasibleSet g = ⋂ j : Fin m, g j ⁻¹' Set.Iic 0 := by
    ext x; simp [mem_ineqFeasibleSet_iff]
  rw [heq]; exact isClosed_iInter fun j ↦ (hg j).isClosed_preimage 0

/-- If every constraint `g j` is locally Lipschitz on `Set.univ`, then `ineqFeasibleSet g` is
closed. -/
theorem isClosed_ineqFeasibleSet_of_isLLCOn_univ {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ j : Fin m, IsLLCOn Set.univ (g j)) : IsClosed (ineqFeasibleSet g) := by
  refine isClosed_ineqFeasibleSet_of_lowerSemicontinuous fun j ↦ ?_
  have hcont : Continuous (g j) := continuous_iff_continuousAt.mpr fun x ↦
    ((isLLCOn_iff.mp (hg j)) x (Set.mem_univ x)).continuousAt
  exact hcont.lowerSemicontinuous

/-- If `F` is componentwise locally Lipschitz on `X₀ ⊇ X`, then `weightedObj lam F` is continuous
on `X`. -/
theorem continuousOn_weightedObj_of_isVectorLLCOn {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} (hsub : X ⊆ X₀) (hLLC : IsVectorLLCOn X₀ F)
    (lam : Fin p → ℝ) : ContinuousOn (weightedObj lam F) X := by
  intro x hx
  have hsum : ∀ s : Finset (Fin p), ContinuousAt (fun y ↦ ∑ i ∈ s, lam i * F y i) x := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | @insert i s hi ih =>
      have hi_cont : ContinuousAt (fun y ↦ lam i * F y i) x := continuousAt_const.mul
        (((isLLCOn_iff.mp ((isVectorLLCOn_iff.mp hLLC) i)) x (hsub hx)).continuousAt)
      rw [show (fun y ↦ ∑ k ∈ insert i s, lam k * F y k) =
        (fun y ↦ lam i * F y i) + (fun y ↦ ∑ k ∈ s, lam k * F y k) by
          ext y; simp [Finset.sum_insert hi]]
      exact hi_cont.add ih
  exact (hsum Finset.univ).continuousWithinAt

/-- On a nonempty compact `X ⊆ X₀` with `IsVectorLLCOn X₀ F`, any strictly positive weight vector
`lam` yields a minimizer of `weightedObj lam F` on `X` that is Pareto optimal. -/
theorem exists_isMinOn_weightedObj_and_isEfficient_of_isCompact
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    {lam : Fin p → ℝ} (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hsub : X ⊆ X₀)
    (hLLC : IsVectorLLCOn X₀ F) (hlam : ∀ i : Fin p, 0 < lam i) :
    ∃ u ∈ X, IsMinOn (weightedObj lam F) X u ∧ IsEfficient X F u := by
  obtain ⟨u, hu, hmin⟩ :=
    hX_comp.exists_isMinOn hX_ne (continuousOn_weightedObj_of_isVectorLLCOn hsub hLLC lam)
  exact ⟨u, hu, hmin, isEfficient_of_pos_weights_isMinOn hu hlam hmin⟩

/-- Existence of Pareto optimal solutions on a nonempty compact feasible set `X ⊆ X₀` under
componentwise local Lipschitz continuity `IsVectorLLCOn X₀ F`. -/
theorem exists_isEfficient_of_isCompact {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hsub : X ⊆ X₀) (hLLC : IsVectorLLCOn X₀ F) : ∃ u ∈ X, IsEfficient X F u := by
  obtain ⟨u, hu, -, hEff⟩ := exists_isMinOn_weightedObj_and_isEfficient_of_isCompact
    (lam := fun _ ↦ (1 : ℝ)) hX_ne hX_comp hsub hLLC (fun _ ↦ zero_lt_one)
  exact ⟨u, hu, hEff⟩

end ParetoAndScalarization

/-! ### 4.2 Geoffrion Proper Efficiency and Explicit Scalarization Bound -/

section GeoffrionProperEfficiency

variable {n p : ℕ}

/-- Equivalence between `IsGeoffrionProperlyEfficient X F u` and the `j ≠ i` trade-off ratio bound.
-/
theorem isGeoffrionProperlyEfficient_vmp_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} {u : EuclideanSpace ℝ (Fin n)} :
    IsGeoffrionProperlyEfficient X F u ↔ IsEfficient X F u ∧
      ∃ M : ℝ, 0 < M ∧ ∀ i : Fin p, ∀ x ∈ X, F x i < F u i →
        ∃ j : Fin p, j ≠ i ∧ F u j < F x j ∧ (F u i - F x i) / (F x j - F u j) ≤ M := by
  rw [isGeoffrionProperlyEfficient_iff_div]
  refine and_congr_right fun _ ↦ exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h i x hx hi ↦ ?_, fun h x hx i hi ↦ ?_⟩
  · obtain ⟨j, hj_gt, hratio⟩ := h x hx i hi
    exact ⟨j, fun hji ↦ lt_asymm hi (hji ▸ hj_gt), hj_gt, hratio⟩
  · obtain ⟨j, -, hj_gt, hratio⟩ := h i x hx hi
    exact ⟨j, hj_gt, hratio⟩

/-- Explicit Geoffrion trade-off constant `(p - 1) * max_{i, j} (lam j / lam i)` for positive
weights `lam : Fin p → ℝ`. -/
noncomputable def geoffrionScalarBound [NeZero p] (lam : Fin p → ℝ) : ℝ :=
  ((p : ℝ) - 1) * (Finset.univ ×ˢ Finset.univ).sup'
    (Finset.univ_nonempty.product Finset.univ_nonempty)
    (fun ij : Fin p × Fin p ↦ lam ij.2 / lam ij.1)

/-- Definitional unfolding of `geoffrionScalarBound`. -/
theorem geoffrionScalarBound_def [NeZero p] (lam : Fin p → ℝ) :
    geoffrionScalarBound lam = ((p : ℝ) - 1) * (Finset.univ ×ˢ Finset.univ).sup'
      (Finset.univ_nonempty.product Finset.univ_nonempty)
      (fun ij : Fin p × Fin p ↦ lam ij.2 / lam ij.1) := by rfl

private lemma one_le_sup_weight_ratio [NeZero p] {lam : Fin p → ℝ} (hlam : ∀ i : Fin p, 0 < lam i) :
    1 ≤ (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
      (fun ij : Fin p × Fin p ↦ lam ij.2 / lam ij.1) := by
  have hmem : ((0 : Fin p), (0 : Fin p)) ∈ (Finset.univ ×ˢ Finset.univ : Finset _) := by simp
  calc (1 : ℝ) = lam 0 / lam 0 := (div_self (hlam 0).ne').symm
    _ ≤ _ := Finset.le_sup' (fun ij : Fin p × Fin p ↦ lam ij.2 / lam ij.1) hmem

/-- For `[NeZero p]` and strictly positive weights `lam`, `0 ≤ geoffrionScalarBound lam`. -/
theorem geoffrionScalarBound_nonneg [NeZero p] {lam : Fin p → ℝ} (hlam : ∀ i : Fin p, 0 < lam i) :
    0 ≤ geoffrionScalarBound lam := by
  rw [geoffrionScalarBound_def]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  exact mul_nonneg (sub_nonneg.mpr hp1) (zero_le_one.trans (one_le_sup_weight_ratio hlam))

/-- For `2 ≤ p` and strictly positive weights `lam`, `0 < geoffrionScalarBound lam`. -/
theorem geoffrionScalarBound_pos [NeZero p] (hp : 2 ≤ p) {lam : Fin p → ℝ}
    (hlam : ∀ i : Fin p, 0 < lam i) : 0 < geoffrionScalarBound lam := by
  rw [geoffrionScalarBound_def]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  exact mul_pos (by linarith) (zero_lt_one.trans_le (one_le_sup_weight_ratio hlam))

/-- Any feasible minimizer `u ∈ X` of `weightedObj lam F` with strictly positive weights is
Geoffrion properly efficient. -/
theorem isGeoffrionProperlyEfficient_of_pos_weights_isMinOn {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} {lam : Fin p → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ X) (hlam : ∀ i : Fin p, 0 < lam i) (hmin : IsMinOn (weightedObj lam F) X u) :
    IsGeoffrionProperlyEfficient X F u :=
  isGeoffrionProperlyEfficient_of_isMinOn_weightedObj hu hlam hmin

/-- Explicit Geoffrion trade-off bound `(F u i - F x i) / (F x j - F u j) ≤ geoffrionScalarBound`
for positive weighted-sum minimizers (`[NeZero p]`). -/
theorem exists_tradeoff_le_geoffrionScalarBound [NeZero p] {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} {lam : Fin p → ℝ} {u x : EuclideanSpace ℝ (Fin n)}
    {i : Fin p} (hlam : ∀ i : Fin p, 0 < lam i) (hmin : IsMinOn (weightedObj lam F) X u)
    (hx : x ∈ X) (hi : F x i < F u i) :
    ∃ j : Fin p, j ≠ i ∧ F u j < F x j ∧
      (F u i - F x i) / (F x j - F u j) ≤ geoffrionScalarBound lam := by
  let S_pos : Finset (Fin p) := Finset.univ.filter fun j ↦ F u j < F x j
  have hi_not : i ∉ S_pos := by simp [S_pos, hi.le]
  have hS_sub : S_pos ⊆ Finset.univ.erase i := fun r hr ↦
    Finset.mem_erase.mpr ⟨fun hri ↦ hi_not (hri ▸ hr), Finset.mem_univ r⟩
  have hcard_nat : S_pos.card ≤ p - 1 := (Finset.card_le_card hS_sub).trans_eq
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin])
  have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hcard_real : (S_pos.card : ℝ) ≤ (p : ℝ) - 1 := by
    have hcast : (S_pos.card : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    rwa [Nat.cast_sub hp1, Nat.cast_one] at hcast
  have hsum_nonneg : 0 ≤ ∑ r : Fin p, lam r * (F x r - F u r) :=
    isMinOn_weightedObj_iff_sum_sub_nonneg.mp hmin x hx
  have hsplit : ∑ r ∈ S_pos, lam r * (F x r - F u r) + ∑ r ∈ S_posᶜ, lam r * (F x r - F u r) =
      ∑ r : Fin p, lam r * (F x r - F u r) := Finset.sum_add_sum_compl S_pos _
  have hcompl_le : ∑ r ∈ S_posᶜ, lam r * (F x r - F u r) ≤ lam i * (F x i - F u i) := by
    have hneg : -(lam i * (F x i - F u i)) ≤ ∑ r ∈ S_posᶜ, -(lam r * (F x r - F u r)) := by
      refine Finset.single_le_sum (f := fun r ↦ -(lam r * (F x r - F u r))) (fun r hr ↦ ?_)
        (Finset.mem_compl.mpr hi_not)
      have hr_le : F x r ≤ F u r := not_lt.mp (by simpa [S_pos] using Finset.mem_compl.mp hr)
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hlam r).le (sub_nonpos.mpr hr_le))
    rw [Finset.sum_neg_distrib] at hneg; linarith
  have hS_ge : lam i * (F u i - F x i) ≤ ∑ r ∈ S_pos, lam r * (F x r - F u r) := by linarith
  have hS_pos : 0 < ∑ r ∈ S_pos, lam r * (F x r - F u r) :=
    (mul_pos (hlam i) (sub_pos.mpr hi)).trans_le hS_ge
  have hS_ne : S_pos.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne] at hS_pos
  obtain ⟨j, hjS, hjmax⟩ := Finset.exists_max_image S_pos (fun r ↦ F x r - F u r) hS_ne
  have hj_gt : F u j < F x j := (Finset.mem_filter.mp hjS).2
  refine ⟨j, fun hji ↦ hi_not (hji ▸ hjS), hj_gt, ?_⟩
  set R : ℝ := (Finset.univ ×ˢ Finset.univ).sup'
    (Finset.univ_nonempty.product Finset.univ_nonempty)
    (fun kl : Fin p × Fin p ↦ lam kl.2 / lam kl.1)
  have hR_pos : 0 < R := zero_lt_one.trans_le (one_le_sup_weight_ratio hlam)
  have hlam_bound : ∀ r : Fin p, lam r ≤ R * lam i := fun r ↦ (div_le_iff₀ (hlam i)).mp
    (Finset.le_sup' (fun kl : Fin p × Fin p ↦ lam kl.2 / lam kl.1) (by simp : (i, r) ∈ _))
  have hdiff_pos : 0 < F x j - F u j := sub_pos.mpr hj_gt
  have hsum_le : ∑ r ∈ S_pos, lam r * (F x r - F u r) ≤
      lam i * (geoffrionScalarBound lam * (F x j - F u j)) := by
    calc ∑ r ∈ S_pos, lam r * (F x r - F u r)
        ≤ ∑ _r ∈ S_pos, (R * lam i) * (F x j - F u j) := Finset.sum_le_sum fun r hr ↦
          mul_le_mul (hlam_bound r) (hjmax r hr) (sub_pos.mpr (Finset.mem_filter.mp hr).2).le
            (mul_pos hR_pos (hlam i)).le
      _ = (S_pos.card : ℝ) * ((R * lam i) * (F x j - F u j)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((p : ℝ) - 1) * ((R * lam i) * (F x j - F u j)) := mul_le_mul_of_nonneg_right hcard_real
          (mul_nonneg (mul_nonneg hR_pos.le (hlam i).le) hdiff_pos.le)
      _ = lam i * (geoffrionScalarBound lam * (F x j - F u j)) := by
          rw [geoffrionScalarBound_def]; ring
  exact (div_le_iff₀ hdiff_pos).mpr (le_of_mul_le_mul_left (hS_ge.trans hsum_le) (hlam i))

/-- Combined multi-objective (`2 ≤ p`) Geoffrion scalarization theorem with the explicit positive
constant `M = geoffrionScalarBound lam > 0`. -/
theorem isGeoffrionProperlyEfficient_with_geoffrionScalarBound [NeZero p] (hp : 2 ≤ p)
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    {lam : Fin p → ℝ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ X) (hlam : ∀ i : Fin p, 0 < lam i)
    (hmin : IsMinOn (weightedObj lam F) X u) :
    IsEfficient X F u ∧ 0 < geoffrionScalarBound lam ∧ ∀ i : Fin p, ∀ x ∈ X, F x i < F u i →
      ∃ j : Fin p, j ≠ i ∧ F u j < F x j ∧
        (F u i - F x i) / (F x j - F u j) ≤ geoffrionScalarBound lam :=
  ⟨isEfficient_of_pos_weights_isMinOn hu hlam hmin, geoffrionScalarBound_pos hp hlam,
    fun _ _ hx hi ↦ exists_tradeoff_le_geoffrionScalarBound hlam hmin hx hi⟩

end GeoffrionProperEfficiency

/-! ### 4.3 `V`-Invexity and Nonsmooth Jeyakumar–Mond Characterization -/

section VInvexOptimality

variable {n p : ℕ}

/-- Every component `F · i` of a `V`-invex vector function `F` on `X₀` is scalar invex on `X₀`
with respect to the component-rescaled kernel `η_i x u := β x u i • η x u`. -/
theorem isInvexOn_component_of_isVInvexOn {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} (hV : IsVInvexOn X₀ F) (i : Fin p) :
    IsInvexOn X₀ (fun y ↦ F y i) := by
  obtain ⟨hLLC, η, β, -, hineq⟩ := isVInvexOn_iff.mp hV
  have hLLCi := (isVectorLLCOn_iff.mp hLLC) i
  refine isInvexOn_iff.mpr ⟨hLLCi, fun x u ↦ β x u i • η x u, fun u hu ↦
    isInvexAtWRT_iff.mpr ⟨(isLLCOn_iff.mp hLLCi) u hu, fun x hx ξ hξ ↦ ?_⟩⟩
  rw [inner_smul_right]; exact hineq x hx u hu i ξ hξ

/-- Pointwise componentwise invexity at `u` on `X` w.r.t. a common `η` implies `IsVInvexAtWRT`. -/
theorem isVInvexAtWRT_of_forall_isInvexAtWRT {ι : Type*} {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ι → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hInvex : ∀ i : ι, IsInvexAtWRT X (fun y ↦ F y i) u η) : IsVInvexAtWRT X F u η :=
  isVInvexAtWRT_iff.mpr ⟨fun i ↦ (isInvexAtWRT_iff.mp (hInvex i)).1, fun _ _ _ ↦ 1,
    fun _ _ _ ↦ zero_lt_one, fun x hx i ξ hξ ↦ by
      rw [one_mul]; exact (isInvexAtWRT_iff.mp (hInvex i)).2 x hx ξ hξ⟩

/-- Componentwise invexity on `X₀` w.r.t. a common kernel `η` implies `IsVInvexOn X₀ F` (`β = 1`).
-/
theorem isVInvexOn_of_forall_isInvexAtWRT {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hInvex : ∀ u ∈ X₀, ∀ i : Fin p, IsInvexAtWRT X₀ (fun y ↦ F y i) u η) : IsVInvexOn X₀ F :=
  isVInvexOn_iff.mpr ⟨isVectorLLCOn_iff.mpr fun i ↦
    isLLCOn_iff.mpr fun u hu ↦ (isInvexAtWRT_iff.mp (hInvex u hu i)).1,
    η, fun _ _ _ ↦ 1, fun _ _ _ _ _ ↦ zero_lt_one, fun x hx u hu i ξ hξ ↦ by
      rw [one_mul]; exact (isInvexAtWRT_iff.mp (hInvex u hu i)).2 x hx ξ hξ⟩

/-- Clarke–Fritz John necessary condition for weak Pareto optimality on an open set (without
invexity): if `X₀` is open, `IsVectorLLCOn X₀ F`, and `IsWeaklyEfficient X₀ F u`, then `0` lies in
the nonnegative nonzero combination of the Clarke generalized gradients at `u`. -/
theorem exists_clarkeGradSubdiff_combo_eq_zero_of_isWeaklyEfficient
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hOpen : IsOpen X₀) (hLLC : IsVectorLLCOn X₀ F)
    (hWP : IsWeaklyEfficient X₀ F u) :
    ∃ (τ : Fin p → ℝ) (ξ : Fin p → EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 ≤ τ i) ∧ τ ≠ 0 ∧
        (∀ i, ξ i ∈ clarkeGradSubdiff (fun y ↦ F y i) u) ∧ ∑ i, τ i • ξ i = 0 := by
  classical
  have hu : u ∈ X₀ := hWP.mem
  have hLLCu : ∀ i : Fin p, IsLocallyLipschitzAt (fun y ↦ F y i) u :=
    fun i ↦ (isLLCOn_iff.mp ((isVectorLLCOn_iff.mp hLLC) i)) u hu
  choose K hLip using fun i : Fin p ↦ isLocallyLipschitzAt_iff.mp (hLLCu i)
  let S : Fin p → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ clarkeGradSubdiff (fun y ↦ F y i) u
  choose ξ₀ hξ₀ using fun i : Fin p ↦ (hLip i).nonempty_clarkeGradSubdiff
  let Δ : Set (Fin p → ℝ) := {w : Fin p → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hΔ_closed : IsClosed Δ := by
    rw [show Δ = (⋂ i : Fin p, {w : Fin p → ℝ | 0 ≤ w i}) ∩ {w : Fin p → ℝ | ∑ i, w i = 1} by
      ext w; simp [Δ]]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hΔ_sub : Δ ⊆ Metric.closedBall (0 : Fin p → ℝ) 1 := fun w ⟨hw_nn, hw_sum⟩ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn i), ← hw_sum]
    exact Finset.single_le_sum (fun j _ ↦ hw_nn j) (Finset.mem_univ i)
  have hΔ_comp : IsCompact Δ :=
    (isCompact_closedBall (0 : Fin p → ℝ) 1).of_isClosed_subset hΔ_closed hΔ_sub
  let P : Set (Fin p → EuclideanSpace ℝ (Fin n)) := Set.pi Set.univ S
  have hP_comp : IsCompact P := isCompact_univ_pi fun i ↦ (hLip i).isCompact_clarkeGradSubdiff
  let Φ : (Fin p → ℝ) × (Fin p → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ ∑ i : Fin p, q.1 i • q.2 i
  have hΦ_cont : Continuous Φ := by fun_prop
  let C_hull : Set (EuclideanSpace ℝ (Fin n)) := Φ '' (Δ ×ˢ P)
  have hC_closed : IsClosed C_hull := ((hΔ_comp.prod hP_comp).image hΦ_cont).isClosed
  have hC_conv : Convex ℝ C_hull := by
    rintro _ ⟨⟨w₁, ξ₁⟩, ⟨⟨hw₁_nn, hw₁_sum⟩, hξ₁⟩, rfl⟩
      _ ⟨⟨w₂, ξ₂⟩, ⟨⟨hw₂_nn, hw₂_sum⟩, hξ₂⟩, rfl⟩ a b ha hb hab
    let w : Fin p → ℝ := fun i ↦ a * w₁ i + b * w₂ i
    have hw_nn : ∀ i, 0 ≤ w i := fun i ↦
      add_nonneg (mul_nonneg ha (hw₁_nn i)) (mul_nonneg hb (hw₂_nn i))
    have hw_sum : ∑ i, w i = 1 := by
      simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hw₁_sum, hw₂_sum]; linarith
    let ξ : Fin p → EuclideanSpace ℝ (Fin n) := fun i ↦
      if w i = 0 then ξ₁ i else (a * w₁ i / w i) • ξ₁ i + (b * w₂ i / w i) • ξ₂ i
    have hξ_mem : ξ ∈ P := fun i _ ↦ by
      dsimp only [ξ]; split_ifs with hw0
      · exact hξ₁ i trivial
      · have hw_pos : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hw0)
        exact convex_clarkeGradSubdiff (fun y ↦ F y i) u (hξ₁ i trivial) (hξ₂ i trivial)
          (div_nonneg (mul_nonneg ha (hw₁_nn i)) hw_pos.le)
          (div_nonneg (mul_nonneg hb (hw₂_nn i)) hw_pos.le) (by rw [← add_div, div_self hw0])
    refine ⟨(w, ξ), ⟨⟨hw_nn, hw_sum⟩, hξ_mem⟩, ?_⟩
    simp only [Φ, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [ξ]; split_ifs with hw0
    · have haw : a * w₁ i = 0 :=
        le_antisymm (by linarith [mul_nonneg hb (hw₂_nn i), hw0]) (mul_nonneg ha (hw₁_nn i))
      have hbw : b * w₂ i = 0 :=
        le_antisymm (by linarith [mul_nonneg ha (hw₁_nn i), hw0]) (mul_nonneg hb (hw₂_nn i))
      rw [hw0, zero_smul, smul_smul, smul_smul, haw, hbw, zero_smul, zero_smul, add_zero]
    · rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        mul_div_cancel₀ _ hw0, mul_div_cancel₀ _ hw0]
  by_cases h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ C_hull
  · obtain ⟨⟨τ, ξ⟩, ⟨⟨hτ_nn, hτ_sum⟩, hξ_mem⟩, hsum0⟩ := h0_mem
    exact ⟨τ, ξ, hτ_nn, fun h0 ↦ by simp [h0] at hτ_sum, fun i ↦ hξ_mem i trivial, hsum0⟩
  · obtain ⟨L, r, hL_lt, hr_lt⟩ := geometric_hahn_banach_closed_point hC_conv hC_closed h0_mem
    have hr_neg : r < 0 := by simpa using hr_lt
    let d : EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L
    have hL_inner : ∀ y : EuclideanSpace ℝ (Fin n), L y = ⟪y, d⟫_ℝ := fun y ↦ by
      rw [real_inner_comm]
      change L y = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) d y
      rw [LinearIsometryEquiv.apply_symm_apply]
    have hinner_neg : ∀ i : Fin p, ∀ g ∈ S i, ⟪g, d⟫_ℝ < 0 := fun i g hg ↦ by
      let w : Fin p → ℝ := Pi.single i 1
      let ξ : Fin p → EuclideanSpace ℝ (Fin n) := Function.update ξ₀ i g
      have hw_mem : w ∈ Δ := ⟨fun j ↦ by by_cases hji : j = i <;> simp [w, hji], by simp [w]⟩
      have hξ_mem : ξ ∈ P := fun j _ ↦ by
        dsimp only [ξ]
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]; exact hg
        · rw [Function.update_of_ne hji]; exact hξ₀ j
      have hg_mem : g ∈ C_hull := ⟨(w, ξ), ⟨hw_mem, hξ_mem⟩, by simp [Φ, w, ξ]⟩
      rw [← hL_inner]; exact (hL_lt g hg_mem).trans hr_neg
    have hev_i : ∀ i : Fin p, ∀ᶠ t : ℝ in 𝓝[>] 0, F (u + t • d) i < F u i := fun i ↦ by
      obtain ⟨g, hg, hg_eq⟩ := (hLip i).exists_mem_clarkeGradSubdiff_inner_eq d
      have hdir_neg : clarkeDirDeriv (fun y ↦ F y i) u d < (0 : EReal) := by
        rw [← hg_eq]; exact EReal.coe_lt_coe_iff.mpr (hinner_neg i g hg)
      have hev_prod := Filter.eventually_lt_of_limsup_lt (by simpa [clarkeDirDeriv_def] using
        hdir_neg)
      have hev_slice : ∀ᶠ t : ℝ in 𝓝[>] 0,
          (((F (u + t • d) i - F u i) / t : ℝ) : EReal) < ((0 : ℝ) : EReal) :=
        (tendsto_const_nhds.prodMk tendsto_id).eventually hev_prod
      filter_upwards [hev_slice, self_mem_nhdsWithin] with t ht_lt ht_pos
      have := (div_lt_iff₀ ht_pos).mp (EReal.coe_lt_coe_iff.mp ht_lt); linarith
    have hev_all : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i : Fin p, F (u + t • d) i < F u i :=
      Filter.eventually_all.mpr hev_i
    have hline_cont : Continuous (fun t : ℝ ↦ u + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hline_lim : Tendsto (fun t : ℝ ↦ u + t • d) (𝓝[>] (0 : ℝ)) (𝓝 u) :=
      (by simpa using hline_cont.tendsto (0 : ℝ) :
        Tendsto (fun t : ℝ ↦ u + t • d) (𝓝 0) (𝓝 u)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht_mem, ht_lt⟩ := ((hline_lim.eventually (hOpen.mem_nhds hu)).and hev_all).exists
    exact False.elim (hWP.not_stronglyDominates ht_mem ht_lt)

/-- Pointwise sufficiency of Clarke stationarity under `IsVInvexAtWRT X F u η`. -/
theorem isWeaklyEfficient_of_clarkeGradSubdiff_combo_eq_zero_at
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ X) (hV : IsVInvexAtWRT X F u η)
    {τ : Fin p → ℝ} {ξ : Fin p → EuclideanSpace ℝ (Fin n)}
    (hτ_nn : ∀ i, 0 ≤ τ i) (hτ_ne : τ ≠ 0)
    (hξ : ∀ i, ξ i ∈ clarkeGradSubdiff (fun y ↦ F y i) u)
    (hsum : ∑ i, τ i • ξ i = 0) : IsWeaklyEfficient X F u := by
  obtain ⟨-, β, hβ_pos, hineq⟩ := isVInvexAtWRT_iff.mp hV
  refine ⟨hu, fun x hx hdom ↦ ?_⟩
  -- Divide each V-invex inequality by `β x u i > 0` before multiplying by `τ i ≥ 0` so that the
  -- subgradient combination sums directly to `∑ i, τ i • ξ i = 0`.
  have hterm_le : ∀ i : Fin p, τ i * ⟪ξ i, η x u⟫_ℝ ≤ τ i * ((F x i - F u i) / β x u i) :=
    fun i ↦ mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (hβ_pos x hx i)).mpr (by linarith [hineq x hx i (ξ i) (hξ i)])) (hτ_nn i)
  have hlhs_zero : ∑ i : Fin p, τ i * ⟪ξ i, η x u⟫_ℝ = 0 := by
    have heq : ∑ i : Fin p, τ i * ⟪ξ i, η x u⟫_ℝ = ⟪∑ i : Fin p, τ i • ξ i, η x u⟫_ℝ := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left (ξ i) (η x u) (τ i)).symm
    rw [heq, hsum, inner_zero_left]
  obtain ⟨i₀, hi₀_ne⟩ := Function.ne_iff.mp hτ_ne
  have hi₀_pos : 0 < τ i₀ := lt_of_le_of_ne (hτ_nn i₀) (Ne.symm hi₀_ne)
  have hrhs_neg : ∑ i : Fin p, τ i * ((F x i - F u i) / β x u i) < 0 := by
    have hlt_zero : ∑ i : Fin p, τ i * ((F x i - F u i) / β x u i) < ∑ _i : Fin p, (0 : ℝ) := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · exact mul_nonpos_of_nonneg_of_nonpos (hτ_nn i)
          (div_nonpos_of_nonpos_of_nonneg (sub_neg.mpr (hdom i)).le (hβ_pos x hx i).le)
      · exact mul_neg_of_pos_of_neg hi₀_pos
          (div_neg_of_neg_of_pos (sub_neg.mpr (hdom i₀)) (hβ_pos x hx i₀))
    simpa using hlt_zero
  have hsum_le : ∑ i : Fin p, τ i * ⟪ξ i, η x u⟫_ℝ ≤
      ∑ i : Fin p, τ i * ((F x i - F u i) / β x u i) := Finset.sum_le_sum fun i _ ↦ hterm_le i
  linarith

/-- Sufficiency of Clarke stationarity for weak Pareto optimality on `X₀` under `IsVInvexOn`. -/
theorem isWeaklyEfficient_of_clarkeGradSubdiff_combo_eq_zero {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hV : IsVInvexOn X₀ F) (hu : u ∈ X₀) {τ : Fin p → ℝ}
    {ξ : Fin p → EuclideanSpace ℝ (Fin n)} (hτ_nn : ∀ i, 0 ≤ τ i) (hτ_ne : τ ≠ 0)
    (hξ : ∀ i, ξ i ∈ clarkeGradSubdiff (fun y ↦ F y i) u) (hsum : ∑ i, τ i • ξ i = 0) :
    IsWeaklyEfficient X₀ F u := by
  obtain ⟨hLLC, η, β, hβ_pos, hineq⟩ := isVInvexOn_iff.mp hV
  exact isWeaklyEfficient_of_clarkeGradSubdiff_combo_eq_zero_at hu (isVInvexAtWRT_iff.mpr
    ⟨fun i ↦ (isLLCOn_iff.mp ((isVectorLLCOn_iff.mp hLLC) i)) u hu, β,
      fun x hx i ↦ hβ_pos x hx u hu i, fun x hx i g hg ↦ hineq x hx u hu i g hg⟩) hτ_nn hτ_ne hξ
    hsum

/-- Nonsmooth Jeyakumar–Mond theorem: on an open `X₀ ⊆ EuclideanSpace ℝ (Fin n)` under
`IsVInvexOn X₀ F`, `u ∈ X₀` is weakly Pareto optimal iff `∑ i, τ i • ξ i = 0` for some nonnegative
nonzero `τ` and `ξ i ∈ clarkeGradSubdiff (F · i) u`. -/
theorem isWeaklyEfficient_iff_exists_clarkeGradSubdiff_combo_eq_zero
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hOpen : IsOpen X₀) (hV : IsVInvexOn X₀ F) (hu : u ∈ X₀) :
    IsWeaklyEfficient X₀ F u ↔ ∃ (τ : Fin p → ℝ) (ξ : Fin p → EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 ≤ τ i) ∧ τ ≠ 0 ∧
        (∀ i, ξ i ∈ clarkeGradSubdiff (fun y ↦ F y i) u) ∧ ∑ i, τ i • ξ i = 0 :=
  ⟨exists_clarkeGradSubdiff_combo_eq_zero_of_isWeaklyEfficient hOpen (isVInvexOn_iff.mp hV).1,
    fun ⟨_, _, hτ_nn, hτ_ne, hξ, hsum⟩ ↦
      isWeaklyEfficient_of_clarkeGradSubdiff_combo_eq_zero hV hu hτ_nn hτ_ne hξ hsum⟩

/-- Nonsmooth non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: `x ↦ (|x 0|, |x 1|)` on `Set.univ`
is `V`-invex, non-differentiable at `0`, and weakly Pareto optimal at `0`. -/
theorem exists_nonsmooth_isVInvexOn_isWeaklyEfficient :
    ∃ (X₀ : Set (EuclideanSpace ℝ (Fin 2))) (F : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (u : EuclideanSpace ℝ (Fin 2)), IsOpen X₀ ∧ u ∈ X₀ ∧
        ¬ DifferentiableAt ℝ (fun y ↦ F y 0) u ∧ IsVInvexOn X₀ F ∧ IsWeaklyEfficient X₀ F u := by
  let F : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun x i ↦ |x i|
  have hlip : ∀ (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)),
      IsLocallyLipschitzAt (fun y ↦ F y i) u := fun i _ ↦
    ⟨1, zero_le_one, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by
      simpa using (abs_abs_sub_abs_le_abs_sub (y i) (z i)).trans (PiLp.norm_apply_le (y - z) i)⟩
  have hconv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin 2) ↦ F y i) :=
    fun i ↦ ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simpa [F, smul_eq_mul, abs_of_nonneg ha, abs_of_nonneg hb, abs_mul] using
        abs_add_le (a * x i) (b * y i)⟩
  have hV : IsVInvexOn Set.univ F :=
    isVInvexOn_of_forall_isInvexAtWRT (η := fun x u ↦ x - u) fun u _ i ↦
      isInvexAtWRT_iff.mpr ⟨hlip i u, fun x _ ξ hξ ↦ by
        have hsub := VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
          (hconv i) (hlip i u).continuousAt
        have hmem : ξ ∈ {g | ∀ y : EuclideanSpace ℝ (Fin 2), F u i + ⟪g, y - u⟫_ℝ ≤ F y i} := by
          rwa [← hsub]
        linarith [hmem x]⟩
  refine ⟨Set.univ, F, 0, isOpen_univ, trivial, fun hdiff ↦ ?_, hV,
    isWeaklyEfficient_of_isMinOn_coord 0 trivial fun x _ ↦ by simp [F]⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
  have hcomp : DifferentiableAt ℝ ((fun y ↦ F y 0) ∘ L) 0 :=
    ((map_zero L).symm ▸ hdiff).comp (0 : ℝ) L.differentiableAt
  rw [show (fun y ↦ F y 0) ∘ L = fun t : ℝ ↦ |t| by ext t; simp [F, L, e₀]] at hcomp
  have hmin_abs : IsLocalMin (fun t : ℝ ↦ |t|) 0 := Filter.Eventually.of_forall fun t ↦ by simp
  have hf0 : HasFDerivAt (fun t : ℝ ↦ |t|) 0 0 := hmin_abs.fderiv_eq_zero ▸ hcomp.hasFDerivAt
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.mp (hf0.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2))
  have hbd := hball (show r / 2 ∈ Metric.ball (0 : ℝ) r by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)
  simp only [Set.mem_ofPred_eq, abs_zero, sub_zero, zero_apply, Real.norm_eq_abs, abs_abs,
    abs_of_pos (half_pos hr)] at hbd
  linarith

end VInvexOptimality

end Papers.arxiv_2603_00125
