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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Convex.Strong

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Curvature-Weighted Layer Pruning Program

Formalization in Lean with standard axioms of the curvature-protected layer-wise pruning
optimization program from Amaefuna, Vaidya, Chhabra, and Mali (`arXiv:2603.00910v3`,
`camera_ready.tex`, Section 3.1, Section 3.2, and Appendix `\label{proof:prune}`).

Given per-layer parameter counts `n : Fin K → ℝ`, normalized curvature quality scores
`q : Fin K → ℝ`, bit cost `b > 0`, degradation scale `η > 0`, curvature emphasis `κ : ℝ`,
upper pruning cap `ρ_max : ℝ`, and global sparsity target `S : ℝ`, the pruning program minimizes
the separable objective `∑ k, (b * n k * (1 - ρ k) + η * q k ^ κ * ψ (ρ k))` over
box-constrained pruning ratios `ρ k ∈ [0, ρ_max]` subject to `S ≤ ∑ k, n k * ρ k`.

## Main declarations

- `pruneBox`, `pruneFeasibleSet`, `pruneEuclideanFeasibleSet`, `convex_pruneBox`,
  `convex_pruneFeasibleSet`, `isCompact_pruneFeasibleSet`, `nonempty_pruneFeasibleSet_iff`,
  `exists_strictlyFeasible_prune`: `[0, ρ_max]^K` hypercube, feasible pruning polytope in
  `Fin K → ℝ` and its Euclidean lift, convexity, compactness, nonemptiness criterion, and Slater
  strictly feasible witness.
- `mdlPruneObj`, `pruneObj`, `quadPruneObj`, `pruneLagrangian`: general MDL pruning template,
  curvature-weighted pruning objective, quadratic specialization `ψ(x) = x ^ 2`, and Lagrangian
  for the lower-bound sparsity constraint.
- `convexOn_pruneObj`, `convexOn_pruneObj_feasible`, `convexOn_pruneLagrangian`,
  `strongConvexOn_pruneObj_euclidean`, `strongConvexOn_pruneObj_feasible_euclidean`,
  `existsUnique_isMinOn_pruneObj`, `not_strongConvexOn_quadPruneObj_euclidean_of_coord_zero`:
  convexity, Euclidean strong convexity with modulus `μ * η * min_k (q k ^ κ)` whenever
  `∀ k, 0 < q k ^ κ`, unique global minimizer existence, and Euclidean sharpness when `q k₀ = 0`
  and `κ > 0`.
- `pruneClosedForm`, `pruneClosedForm_le_rhoMax`, `prune_kkt_sufficient`,
  `existsUnique_prune_kkt_multiplier`, `prune_closed_form_theorem`, `pruneLagrangian_saddle`,
  `prune_strong_duality`, `prune_unconstrained_feasible_iff`, `prune_closed_form_full_sparsity`,
  `prune_kkt_sufficient_with_zero_scores`, `pruneClosedForm_strictAntiOn_interior`: clipped
  closed-form pruning policy on `[0, ρ_max]`, KKT optimality, existence and uniqueness of the dual
  multiplier `lamStar ≥ 0` via the Intermediate Value Theorem, Lagrangian saddle-point and strong
  duality characterization, active and unconstrained regimes, full-sparsity boundary uniqueness,
  KKT optimality with zero quality scores, strict coordinatewise decrease in `q k` on interior
  coordinates `(0, ρ_max)` (`pruneClosedForm_strictAntiOn_interior`), `min`/`max` clipping
  symmetry (`pruneClosedForm_eq_min_max`), and 2-layer witness (`fin2_pruning_witness`).

## Source correspondence

Anchored to `camera_ready.tex` (`arXiv:2603.00910v3`):

- `\label{eq:mdl_prune}`: `mdlPruneObj`, `pruneObj_eq_mdlPruneObj`,
  `pruneObj_eq_add_neg_mdlPruneObj`.
- `\label{eq:prune_program}`: `pruneBox`, `pruneFeasibleSet`, `pruneEuclideanFeasibleSet`,
  `pruneObj`, `quadPruneObj`.
- `\label{eq:prune_dual}`: `pruneLagrangian`, `pruneLagrangian_saddle`.
- `\label{thm:prune}`: `convexOn_pruneObj`, `strongConvexOn_pruneObj_euclidean`,
  `strongConvexOn_pruneObj_feasible_euclidean`, `existsUnique_isMinOn_pruneObj`,
  `not_strongConvexOn_quadPruneObj_euclidean_of_coord_zero` (illustrating the explicit remark in
  Theorem 3 that `q_k^κ` vanishes at `q_k = 0` when `κ > 0`), `prune_closed_form_theorem`,
  `prune_unconstrained_feasible_iff`, `prune_closed_form_full_sparsity`,
  `prune_kkt_sufficient_with_zero_scores`, `pruneClosedForm_strictAntiOn_interior`.
- `\label{eq:prune_closed}`: `pruneClosedForm`, `pruneClosedForm_eq_min_max`.
- `\label{proof:prune}`: `prune_kkt_sufficient`, `existsUnique_prune_kkt_multiplier`,
  `pruneLagrangian_saddle`, `prune_strong_duality`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_00910

section FeasibleSet

/-- Box `{ρ : Fin K → ℝ | ∀ k, ρ k ∈ Set.Icc 0 ρ_max}` of valid layer pruning ratios. -/
@[expose]
def pruneBox (K : ℕ) (ρ_max : ℝ) : Set (Fin K → ℝ) :=
  {ρ | ∀ k, ρ k ∈ Set.Icc 0 ρ_max}

/-- Definitional unfolding of `pruneBox`. -/
theorem pruneBox_def (K : ℕ) (ρ_max : ℝ) :
    pruneBox K ρ_max = {ρ : Fin K → ℝ | ∀ k, ρ k ∈ Set.Icc 0 ρ_max} := rfl

/-- Membership characterization for `pruneBox`. -/
@[grind =]
theorem mem_pruneBox_iff {K : ℕ} {ρ_max : ℝ} {ρ : Fin K → ℝ} :
    ρ ∈ pruneBox K ρ_max ↔ ∀ k, ρ k ∈ Set.Icc 0 ρ_max := Iff.rfl

/-- Convexity of the box `pruneBox K ρ_max`. -/
theorem convex_pruneBox (K : ℕ) (ρ_max : ℝ) : Convex ℝ (pruneBox K ρ_max) := by
  intro x hx y hy a b ha hb hab k
  exact convex_Icc (0 : ℝ) ρ_max (hx k) (hy k) ha hb hab

/-- Feasible set for the layer-wise pruning program: pruning ratio vectors `ρ : Fin K → ℝ`
with coordinates in `[0, ρ_max]` satisfying the global sparsity constraint `S ≤ ∑ k, n k * ρ k`. -/
@[expose]
def pruneFeasibleSet {K : ℕ} (n : Fin K → ℝ) (S ρ_max : ℝ) : Set (Fin K → ℝ) :=
  {ρ | (∀ k, ρ k ∈ Set.Icc 0 ρ_max) ∧ S ≤ ∑ k, n k * ρ k}

/-- Definitional unfolding of `pruneFeasibleSet`. -/
theorem pruneFeasibleSet_def {K : ℕ} (n : Fin K → ℝ) (S ρ_max : ℝ) :
    pruneFeasibleSet n S ρ_max = {ρ | (∀ k, ρ k ∈ Set.Icc 0 ρ_max) ∧ S ≤ ∑ k, n k * ρ k} :=
  rfl

/-- Membership characterization for `pruneFeasibleSet`. -/
@[grind =]
theorem mem_pruneFeasibleSet_iff {K : ℕ} {n : Fin K → ℝ} {S ρ_max : ℝ} {ρ : Fin K → ℝ} :
    ρ ∈ pruneFeasibleSet n S ρ_max ↔ (∀ k, ρ k ∈ Set.Icc 0 ρ_max) ∧ S ≤ ∑ k, n k * ρ k :=
  Iff.rfl

/-- Inclusion of `pruneFeasibleSet n S ρ_max` in `pruneBox K ρ_max`. -/
theorem pruneFeasibleSet_subset_pruneBox {K : ℕ} (n : Fin K → ℝ) (S ρ_max : ℝ) :
    pruneFeasibleSet n S ρ_max ⊆ pruneBox K ρ_max :=
  fun _ hρ ↦ hρ.1

/-- Convexity of the pruning feasible set `pruneFeasibleSet n S ρ_max`. -/
theorem convex_pruneFeasibleSet {K : ℕ} (n : Fin K → ℝ) (S ρ_max : ℝ) :
    Convex ℝ (pruneFeasibleSet n S ρ_max) := by
  intro x hx y hy a b ha hb hab
  rw [mem_pruneFeasibleSet_iff] at hx hy ⊢
  refine ⟨convex_pruneBox K ρ_max hx.1 hy.1 ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm (n _),
    Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    S = a * S + b * S := by rw [← add_mul, hab, one_mul]
    _ ≤ a * ∑ k, n k * x k + b * ∑ k, n k * y k := by
      gcongr
      · exact hx.2
      · exact hy.2

/-- Compactness of the pruning feasible set `pruneFeasibleSet n S ρ_max` in `Fin K → ℝ`. -/
theorem isCompact_pruneFeasibleSet {K : ℕ} (n : Fin K → ℝ) (S ρ_max : ℝ) :
    IsCompact (pruneFeasibleSet n S ρ_max) := by
  have heq : pruneFeasibleSet n S ρ_max =
      Set.pi Set.univ (fun _ : Fin K ↦ Set.Icc (0 : ℝ) ρ_max) ∩
        {ρ : Fin K → ℝ | S ≤ ∑ k, n k * ρ k} := by
    ext ρ
    simp only [pruneFeasibleSet, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_ofPred_eq]
  rw [heq]
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right ?_
  exact isClosed_le continuous_const
    (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_apply k))

/-- Nonemptiness characterization for `pruneFeasibleSet n S ρ_max` when `0 ≤ ρ_max` and
`∀ k, 0 ≤ n k`: the feasible set is nonempty if and only if `S ≤ ρ_max * ∑ k, n k`. -/
theorem nonempty_pruneFeasibleSet_iff {K : ℕ} {n : Fin K → ℝ} {S ρ_max : ℝ}
    (hρ : 0 ≤ ρ_max) (hn : ∀ k, 0 ≤ n k) :
    (pruneFeasibleSet n S ρ_max).Nonempty ↔ S ≤ ρ_max * ∑ k, n k := by
  constructor
  · rintro ⟨ρ, hρ_box, hρ_sum⟩
    calc
      S ≤ ∑ k, n k * ρ k := hρ_sum
      _ ≤ ∑ k, n k * ρ_max := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hρ_box k).2 (hn k)
      _ = ρ_max * ∑ k, n k := by rw [← Finset.sum_mul, mul_comm]
  · intro hS
    refine ⟨fun _ ↦ ρ_max, fun _ ↦ ⟨hρ, le_rfl⟩, ?_⟩
    rw [← Finset.sum_mul, mul_comm]
    exact hS

/-- Slater strictly feasible witness for the pruning program: when `0 < ρ_max`, `∀ k, 0 < n k`,
and `S < ρ_max * ∑ k, n k`, there exists `ρ : Fin K → ℝ` with `∀ k, ρ k ∈ Set.Ioo 0 ρ_max` and
`S < ∑ k, n k * ρ k`. -/
theorem exists_strictlyFeasible_prune {K : ℕ} {n : Fin K → ℝ} {S ρ_max : ℝ}
    (hρ : 0 < ρ_max) (hn : ∀ k, 0 < n k) (hS : S < ρ_max * ∑ k, n k) :
    ∃ ρ : Fin K → ℝ, (∀ k, ρ k ∈ Set.Ioo 0 ρ_max) ∧ S < ∑ k, n k * ρ k := by
  set N : ℝ := ∑ k, n k
  have hN_nonneg : 0 ≤ N := Finset.sum_nonneg fun k _ ↦ (hn k).le
  set t : ℝ := max (ρ_max / 2) ((ρ_max + S / N) / 2)
  have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hρ) (le_max_left _ _)
  have ht_lt_rho : t < ρ_max := by
    refine max_lt (by linarith) ?_
    rcases eq_or_lt_of_le hN_nonneg with hN0 | hN_pos
    · rw [← hN0, div_zero]
      linarith
    · have hdiv : S / N < ρ_max := (div_lt_iff₀ hN_pos).mpr hS
      linarith
  refine ⟨fun _ ↦ t, fun _ ↦ ⟨ht_pos, ht_lt_rho⟩, ?_⟩
  rw [← Finset.sum_mul]
  change S < N * t
  rcases eq_or_lt_of_le hN_nonneg with hN0 | hN_pos
  · rw [← hN0, zero_mul]
    rw [← hN0, mul_zero] at hS
    exact hS
  · calc
      S < (ρ_max * N + S) / 2 := by linarith
      _ = N * ((ρ_max + S / N) / 2) := by
        field_simp [hN_pos.ne']
      _ ≤ N * t := mul_le_mul_of_nonneg_left (le_max_right _ _) hN_pos.le

/-- Euclidean space lift `WithLp.ofLp ⁻¹' pruneFeasibleSet n S ρ_max` (equivalently
`WithLp.toLp 2 '' pruneFeasibleSet n S ρ_max`) of the pruning feasible set. -/
@[expose]
def pruneEuclideanFeasibleSet {K : ℕ} (n : Fin K → ℝ) (S ρ_max : ℝ) :
    Set (EuclideanSpace ℝ (Fin K)) :=
  WithLp.ofLp ⁻¹' pruneFeasibleSet n S ρ_max

/-- Definitional unfolding of `pruneEuclideanFeasibleSet`. -/
theorem pruneEuclideanFeasibleSet_def {K : ℕ} (n : Fin K → ℝ) (S ρ_max : ℝ) :
    pruneEuclideanFeasibleSet n S ρ_max = WithLp.ofLp ⁻¹' pruneFeasibleSet n S ρ_max := rfl

/-- Image characterization of `pruneEuclideanFeasibleSet` under `WithLp.toLp 2`. -/
theorem pruneEuclideanFeasibleSet_eq_image_toLp {K : ℕ} (n : Fin K → ℝ) (S ρ_max : ℝ) :
    pruneEuclideanFeasibleSet n S ρ_max = WithLp.toLp 2 '' pruneFeasibleSet n S ρ_max := by
  ext ρ
  exact ⟨fun hρ ↦ ⟨ρ.ofLp, hρ, rfl⟩, fun ⟨x, hx, hEq⟩ ↦ hEq ▸ hx⟩

/-- Membership characterization for `pruneEuclideanFeasibleSet`. -/
@[grind =]
theorem mem_pruneEuclideanFeasibleSet_iff {K : ℕ} {n : Fin K → ℝ} {S ρ_max : ℝ}
    {ρ : EuclideanSpace ℝ (Fin K)} :
    ρ ∈ pruneEuclideanFeasibleSet n S ρ_max ↔
      (∀ k, ρ k ∈ Set.Icc 0 ρ_max) ∧ S ≤ ∑ k, n k * ρ k := Iff.rfl

/-- Convexity of the Euclidean hypercube
`{ρ : EuclideanSpace ℝ (Fin K) | ∀ k, ρ k ∈ Set.Icc 0 ρ_max}`. -/
theorem convex_pruneEuclideanBox (K : ℕ) (ρ_max : ℝ) :
    Convex ℝ {ρ : EuclideanSpace ℝ (Fin K) | ∀ k, ρ k ∈ Set.Icc 0 ρ_max} := by
  intro x hx y hy a b ha hb hab k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact convex_Icc (0 : ℝ) ρ_max (hx k) (hy k) ha hb hab

/-- Convexity of `pruneEuclideanFeasibleSet n S ρ_max` in `EuclideanSpace ℝ (Fin K)`. -/
theorem convex_pruneEuclideanFeasibleSet {K : ℕ} (n : Fin K → ℝ) (S ρ_max : ℝ) :
    Convex ℝ (pruneEuclideanFeasibleSet n S ρ_max) := by
  intro x hx y hy a b ha hb hab
  exact convex_pruneFeasibleSet n S ρ_max hx hy ha hb hab

/-- Compactness of `pruneEuclideanFeasibleSet n S ρ_max` in `EuclideanSpace ℝ (Fin K)`. -/
theorem isCompact_pruneEuclideanFeasibleSet {K : ℕ} (n : Fin K → ℝ) (S ρ_max : ℝ) :
    IsCompact (pruneEuclideanFeasibleSet n S ρ_max) := by
  rw [pruneEuclideanFeasibleSet_eq_image_toLp]
  exact (isCompact_pruneFeasibleSet n S ρ_max).image
    (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ))

end FeasibleSet

section ObjectiveAndLagrangian

/-- General Minimum Description Length (MDL) pruning objective template
`∑ k, (deltaModel k (ρ k) + deltaFit k (ρ k))`, decomposing total codelength change across
layers into model-complexity change `deltaModel` and data-fit change `deltaFit`. -/
@[expose]
def mdlPruneObj {K : ℕ} (deltaModel deltaFit : Fin K → ℝ → ℝ) (ρ : Fin K → ℝ) : ℝ :=
  ∑ k, (deltaModel k (ρ k) + deltaFit k (ρ k))

/-- Definitional unfolding of `mdlPruneObj`. -/
theorem mdlPruneObj_def {K : ℕ} (deltaModel deltaFit : Fin K → ℝ → ℝ) (ρ : Fin K → ℝ) :
    mdlPruneObj deltaModel deltaFit ρ = ∑ k, (deltaModel k (ρ k) + deltaFit k (ρ k)) := rfl

/-- Coordinate sum expansion of `mdlPruneObj`. -/
@[grind =]
theorem mdlPruneObj_apply {K : ℕ} (deltaModel deltaFit : Fin K → ℝ → ℝ) (ρ : Fin K → ℝ) :
    mdlPruneObj deltaModel deltaFit ρ = ∑ k, (deltaModel k (ρ k) + deltaFit k (ρ k)) := rfl

/-- Curvature-weighted layer pruning objective
`∑ k, (b * n k * (1 - ρ k) + η * q k ^ κ * ψ (ρ k))`. -/
@[expose]
noncomputable def pruneObj {K : ℕ} (q n : Fin K → ℝ) (b η κ : ℝ) (ψ : ℝ → ℝ)
    (ρ : Fin K → ℝ) : ℝ :=
  ∑ k, (b * n k * (1 - ρ k) + η * q k ^ κ * ψ (ρ k))

/-- Definitional unfolding of `pruneObj`. -/
theorem pruneObj_def {K : ℕ} (q n : Fin K → ℝ) (b η κ : ℝ) (ψ : ℝ → ℝ) (ρ : Fin K → ℝ) :
    pruneObj q n b η κ ψ ρ = ∑ k, (b * n k * (1 - ρ k) + η * q k ^ κ * ψ (ρ k)) := rfl

/-- Direct representation of `pruneObj` as an instance of `mdlPruneObj` with model-complexity
term `k, x ↦ b * n k * (1 - x)` and data-fit term `k, x ↦ η * q k ^ κ * ψ x`. -/
theorem pruneObj_eq_mdlPruneObj {K : ℕ} (q n : Fin K → ℝ) (b η κ : ℝ) (ψ : ℝ → ℝ)
    (ρ : Fin K → ℝ) :
    pruneObj q n b η κ ψ ρ =
      mdlPruneObj (fun k x ↦ b * n k * (1 - x)) (fun k x ↦ η * q k ^ κ * ψ x) ρ := rfl

/-- Additive shift identity connecting the codelength-change MDL pruning template
`mdlPruneObj (fun k x ↦ -b * n k * x) (fun k x ↦ η * q k ^ κ * ψ x)` to the retained-parameter
pruning objective `pruneObj`. -/
theorem pruneObj_eq_add_neg_mdlPruneObj {K : ℕ} (q n : Fin K → ℝ) (b η κ : ℝ) (ψ : ℝ → ℝ)
    (ρ : Fin K → ℝ) :
    pruneObj q n b η κ ψ ρ =
      ∑ k, b * n k +
        mdlPruneObj (fun k x ↦ -b * n k * x) (fun k x ↦ η * q k ^ κ * ψ x) ρ := by
  simp only [pruneObj_def, mdlPruneObj_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Quadratic specialization `ψ(x) = x ^ 2` of the layer pruning objective. -/
@[expose]
noncomputable def quadPruneObj {K : ℕ} (q n : Fin K → ℝ) (b η κ : ℝ) (ρ : Fin K → ℝ) : ℝ :=
  pruneObj q n b η κ (fun x ↦ x ^ 2) ρ

/-- Definitional unfolding of `quadPruneObj` in terms of `pruneObj`. -/
theorem quadPruneObj_def {K : ℕ} (q n : Fin K → ℝ) (b η κ : ℝ) (ρ : Fin K → ℝ) :
    quadPruneObj q n b η κ ρ = pruneObj q n b η κ (fun x ↦ x ^ 2) ρ := rfl

/-- Coordinate sum expansion of `quadPruneObj`. -/
@[grind =]
theorem quadPruneObj_apply {K : ℕ} (q n : Fin K → ℝ) (b η κ : ℝ) (ρ : Fin K → ℝ) :
    quadPruneObj q n b η κ ρ = ∑ k, (b * n k * (1 - ρ k) + η * q k ^ κ * ρ k ^ 2) := rfl

/-- Lagrangian `pruneObj q n b η κ ψ ρ - lam * (∑ k, n k * ρ k - S)` for the pruning
program with dual multiplier `lam` attached to the lower-bound sparsity constraint. -/
@[expose]
noncomputable def pruneLagrangian {K : ℕ} (q n : Fin K → ℝ) (b η κ S : ℝ) (ψ : ℝ → ℝ)
    (ρ : Fin K → ℝ) (lam : ℝ) : ℝ :=
  pruneObj q n b η κ ψ ρ - lam * (∑ k, n k * ρ k - S)

/-- Definitional unfolding of `pruneLagrangian`. -/
theorem pruneLagrangian_def {K : ℕ} (q n : Fin K → ℝ) (b η κ S : ℝ) (ψ : ℝ → ℝ)
    (ρ : Fin K → ℝ) (lam : ℝ) :
    pruneLagrangian q n b η κ S ψ ρ lam =
      pruneObj q n b η κ ψ ρ - lam * (∑ k, n k * ρ k - S) := rfl

/-- Coordinate sum expansion of `pruneLagrangian`. -/
@[grind =]
theorem pruneLagrangian_apply {K : ℕ} (q n : Fin K → ℝ) (b η κ S : ℝ) (ψ : ℝ → ℝ)
    (ρ : Fin K → ℝ) (lam : ℝ) :
    pruneLagrangian q n b η κ S ψ ρ lam =
      (∑ k, (b * n k * (1 - ρ k) + η * q k ^ κ * ψ (ρ k))) -
        lam * (∑ k, n k * ρ k - S) := rfl

/-- Weak duality lower bound: for `0 ≤ lam` and feasible `ρ`, the Lagrangian is at most the
primal pruning objective. -/
theorem pruneLagrangian_le_pruneObj {K : ℕ} (q n : Fin K → ℝ) (b η κ S : ℝ) (ψ : ℝ → ℝ)
    {ρ_max : ℝ} {ρ : Fin K → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hρ : ρ ∈ pruneFeasibleSet n S ρ_max) :
    pruneLagrangian q n b η κ S ψ ρ lam ≤ pruneObj q n b η κ ψ ρ := by
  rw [pruneLagrangian_def]
  have hnonneg : 0 ≤ lam * (∑ k, n k * ρ k - S) :=
    mul_nonneg hlam (sub_nonneg.mpr hρ.2)
  linarith

/-- Zero duality gap under complementary slackness `lam * (∑ k, n k * ρ k - S) = 0`. -/
theorem pruneLagrangian_eq_pruneObj {K : ℕ} (q n : Fin K → ℝ) (b η κ S : ℝ) (ψ : ℝ → ℝ)
    {ρ : Fin K → ℝ} {lam : ℝ} (hcomp : lam * (∑ k, n k * ρ k - S) = 0) :
    pruneLagrangian q n b η κ S ψ ρ lam = pruneObj q n b η κ ψ ρ := by
  rw [pruneLagrangian_def, hcomp, sub_zero]

end ObjectiveAndLagrangian

section ConvexityAndStrongConvexity

/-- Convexity of `pruneObj q n b η κ ψ` on `pruneBox K ρ_max`
whenever `ψ` is convex on `[0, ρ_max]`, `0 ≤ η`, and `∀ k, 0 ≤ q k`. -/
theorem convexOn_pruneObj {K : ℕ} {q n : Fin K → ℝ} {b η κ ρ_max : ℝ} {ψ : ℝ → ℝ}
    (hψ : ConvexOn ℝ (Set.Icc 0 ρ_max) ψ) (hη : 0 ≤ η) (hq : ∀ k, 0 ≤ q k) :
    ConvexOn ℝ (pruneBox K ρ_max) (pruneObj q n b η κ ψ) := by
  refine ⟨convex_pruneBox K ρ_max, fun x hx y hy a b' ha hb hab ↦ ?_⟩
  simp only [pruneObj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hlin : b * n k * (1 - (a * x k + b' * y k)) =
      a * (b * n k * (1 - x k)) + b' * (b * n k * (1 - y k)) := by
    calc
      b * n k * (1 - (a * x k + b' * y k))
          = b * n k * ((a + b') - (a * x k + b' * y k)) := by rw [hab]
      _ = a * (b * n k * (1 - x k)) + b' * (b * n k * (1 - y k)) := by ring
  have hqpow : 0 ≤ η * q k ^ κ := mul_nonneg hη (Real.rpow_nonneg (hq k) κ)
  have hconv := hψ.2 (hx k) (hy k) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hdeg : η * q k ^ κ * ψ (a * x k + b' * y k) ≤
      a * (η * q k ^ κ * ψ (x k)) + b' * (η * q k ^ κ * ψ (y k)) := by
    calc
      η * q k ^ κ * ψ (a * x k + b' * y k)
          ≤ η * q k ^ κ * (a * ψ (x k) + b' * ψ (y k)) :=
            mul_le_mul_of_nonneg_left hconv hqpow
      _ = a * (η * q k ^ κ * ψ (x k)) + b' * (η * q k ^ κ * ψ (y k)) := by ring
  linarith

/-- Convexity of `pruneObj q n b η κ ψ` on `pruneFeasibleSet n S ρ_max`. -/
theorem convexOn_pruneObj_feasible {K : ℕ} {q n : Fin K → ℝ} {b η κ S ρ_max : ℝ} {ψ : ℝ → ℝ}
    (hψ : ConvexOn ℝ (Set.Icc 0 ρ_max) ψ) (hη : 0 ≤ η) (hq : ∀ k, 0 ≤ q k) :
    ConvexOn ℝ (pruneFeasibleSet n S ρ_max) (pruneObj q n b η κ ψ) :=
  (convexOn_pruneObj hψ hη hq).subset (pruneFeasibleSet_subset_pruneBox n S ρ_max)
    (convex_pruneFeasibleSet n S ρ_max)

/-- Convexity of `ρ ↦ pruneLagrangian q n b η κ S ψ ρ lam` on `pruneBox K ρ_max`. -/
theorem convexOn_pruneLagrangian {K : ℕ} {q n : Fin K → ℝ} {b η κ S ρ_max lam : ℝ}
    {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ (Set.Icc 0 ρ_max) ψ) (hη : 0 ≤ η) (hq : ∀ k, 0 ≤ q k) :
    ConvexOn ℝ (pruneBox K ρ_max) (fun ρ ↦ pruneLagrangian q n b η κ S ψ ρ lam) := by
  refine ⟨convex_pruneBox K ρ_max, fun x hx y hy a b' ha hb hab ↦ ?_⟩
  have hobj := (convexOn_pruneObj (n := n) (b := b) (κ := κ) hψ hη hq).2 hx hy ha hb hab
  simp only [pruneLagrangian_def, smul_eq_mul] at hobj ⊢
  have hlin : lam * (∑ k, n k * (a • x + b' • y) k - S) =
      a * (lam * (∑ k, n k * x k - S)) + b' * (lam * (∑ k, n k * y k - S)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm (n _),
      Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      lam * (a * ∑ k, n k * x k + b' * ∑ k, n k * y k - S)
          = lam * (a * ∑ k, n k * x k + b' * ∑ k, n k * y k - (a + b') * S) := by
            rw [hab, one_mul]
      _ = a * (lam * (∑ k, n k * x k - S)) + b' * (lam * (∑ k, n k * y k - S)) := by ring
  linarith

/-- Positivity of the strong convexity modulus
`μ * η * Finset.univ.inf' _ (fun k ↦ q k ^ κ)` when `0 < μ`, `0 < η`, `0 < K`, and
`∀ k, 0 < q k ^ κ`. -/
theorem pruneObj_strongConvexModulus_pos {K : ℕ} {q : Fin K → ℝ} {μ η κ : ℝ}
    (hμ : 0 < μ) (hη : 0 < η) (hK : 0 < K) (hq : ∀ k, 0 < q k ^ κ) :
    0 < μ * η * Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK))
      (fun k ↦ q k ^ κ) := by
  have hinf : 0 < Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)) (fun k ↦ q k ^ κ) := by
    rw [Finset.lt_inf'_iff]
    intro k _
    exact hq k
  positivity

/-- Strong convexity of `fun ρ : EuclideanSpace ℝ (Fin K) ↦ pruneObj q n b η κ ψ ρ` on the
Euclidean box `{ρ : EuclideanSpace ℝ (Fin K) | ∀ k, ρ k ∈ Set.Icc 0 ρ_max}` with modulus
`μ * η * Finset.univ.inf' _ (fun k ↦ q k ^ κ)`. -/
theorem strongConvexOn_pruneObj_euclidean {K : ℕ} {q n : Fin K → ℝ} {b η κ ρ_max μ : ℝ}
    {ψ : ℝ → ℝ} (hψ : StrongConvexOn (Set.Icc 0 ρ_max) μ ψ) (hμ : 0 < μ)
    (hη : 0 < η) (hK : 0 < K) (hq : ∀ k, 0 < q k ^ κ) :
    StrongConvexOn {ρ : EuclideanSpace ℝ (Fin K) | ∀ k, ρ k ∈ Set.Icc 0 ρ_max}
      (μ * η * Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK))
        (fun k ↦ q k ^ κ))
      (fun ρ ↦ pruneObj q n b η κ ψ ρ) := by
  set hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)
  set m : ℝ := μ * η * Finset.univ.inf' hne (fun k ↦ q k ^ κ)
  refine ⟨convex_pruneEuclideanBox K ρ_max, fun x hx y hy a b' ha hb hab ↦ ?_⟩
  simp only [pruneObj, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hnorm : ‖x - y‖ ^ 2 = ∑ k : Fin K, (x k - y k) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [PiLp.sub_apply]
  rw [hnorm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hlin : b * n k * (1 - (a * x k + b' * y k)) =
      a * (b * n k * (1 - x k)) + b' * (b * n k * (1 - y k)) := by
    calc
      b * n k * (1 - (a * x k + b' * y k))
          = b * n k * ((a + b') - (a * x k + b' * y k)) := by rw [hab]
      _ = a * (b * n k * (1 - x k)) + b' * (b * n k * (1 - y k)) := by ring
  have hconv := hψ.2 (hx k) (hy k) ha hb hab
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (mul_pos hη (hq k)).le
  have hinf_le : Finset.univ.inf' hne (fun j ↦ q j ^ κ) ≤ q k ^ κ :=
    Finset.inf'_le (fun j ↦ q j ^ κ) (Finset.mem_univ k)
  have hmod_le : a * b' * (m / 2 * (x k - y k) ^ 2) ≤
      η * q k ^ κ * (a * b' * (μ / 2 * (x k - y k) ^ 2)) := by
    have hcoeff : m ≤ η * q k ^ κ * μ := by
      dsimp only [m]
      calc
        μ * η * Finset.univ.inf' hne (fun j ↦ q j ^ κ)
            ≤ μ * η * q k ^ κ :=
              mul_le_mul_of_nonneg_left hinf_le (mul_pos hμ hη).le
        _ = η * q k ^ κ * μ := by ring
    have hnonneg : 0 ≤ a * b' * (1 / 2 : ℝ) * (x k - y k) ^ 2 := by positivity
    calc
      a * b' * (m / 2 * (x k - y k) ^ 2)
          = m * (a * b' * (1 / 2 : ℝ) * (x k - y k) ^ 2) := by ring
      _ ≤ (η * q k ^ κ * μ) * (a * b' * (1 / 2 : ℝ) * (x k - y k) ^ 2) :=
            mul_le_mul_of_nonneg_right hcoeff hnonneg
      _ = η * q k ^ κ * (a * b' * (μ / 2 * (x k - y k) ^ 2)) := by ring
  linarith

/-- Strong convexity of `fun ρ : EuclideanSpace ℝ (Fin K) ↦ pruneObj q n b η κ ψ ρ` on the
Euclidean feasible set `pruneEuclideanFeasibleSet n S ρ_max` with modulus
`μ * η * Finset.univ.inf' _ (fun k ↦ q k ^ κ)`. -/
theorem strongConvexOn_pruneObj_feasible_euclidean {K : ℕ} {q n : Fin K → ℝ}
    {b η κ S ρ_max μ : ℝ} {ψ : ℝ → ℝ}
    (hψ : StrongConvexOn (Set.Icc 0 ρ_max) μ ψ) (hμ : 0 < μ)
    (hη : 0 < η) (hK : 0 < K) (hq : ∀ k, 0 < q k ^ κ) :
    StrongConvexOn (pruneEuclideanFeasibleSet n S ρ_max)
      (μ * η * Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK))
        (fun k ↦ q k ^ κ))
      (fun ρ ↦ pruneObj q n b η κ ψ ρ) :=
  ⟨convex_pruneEuclideanFeasibleSet n S ρ_max, fun _ hx _ hy _ _ ha hb hab ↦
    (strongConvexOn_pruneObj_euclidean hψ hμ hη hK hq).2 hx.1 hy.1 ha hb hab⟩

private lemma continuousOn_pruneObj_feasible {K : ℕ} (q n : Fin K → ℝ) (b η κ S ρ_max : ℝ)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Icc 0 ρ_max)) :
    ContinuousOn (pruneObj q n b η κ ψ) (pruneFeasibleSet n S ρ_max) := by
  refine continuousOn_finsetSum _ fun k _ ↦ ?_
  have hlin : ContinuousOn (fun ρ : Fin K → ℝ ↦ b * n k * (1 - ρ k))
      (pruneFeasibleSet n S ρ_max) :=
    (continuous_const.mul (continuous_const.sub (continuous_apply k))).continuousOn
  have hnonlin : ContinuousOn (fun ρ : Fin K → ℝ ↦ η * q k ^ κ * ψ (ρ k))
      (pruneFeasibleSet n S ρ_max) :=
    continuousOn_const.mul (hψ.comp (continuous_apply k).continuousOn fun _ hρ ↦ hρ.1 k)
  exact hlin.add hnonlin

/-- Existence and uniqueness of a global minimizer of `pruneObj q n b η κ ψ` over a nonempty
feasible set `pruneFeasibleSet n S ρ_max` when `ψ` is strongly convex and continuous on
`[0, ρ_max]`, `0 < η`, and `∀ k, 0 < q k ^ κ`. -/
theorem existsUnique_isMinOn_pruneObj {K : ℕ} {q n : Fin K → ℝ} {b η κ S ρ_max μ : ℝ}
    {ψ : ℝ → ℝ} (hψ : StrongConvexOn (Set.Icc 0 ρ_max) μ ψ) (hμ : 0 < μ)
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 ρ_max)) (hη : 0 < η)
    (hq : ∀ k, 0 < q k ^ κ) (hne : (pruneFeasibleSet n S ρ_max).Nonempty) :
    ∃! ρ : Fin K → ℝ,
      ρ ∈ pruneFeasibleSet n S ρ_max ∧
        IsMinOn (pruneObj q n b η κ ψ) (pruneFeasibleSet n S ρ_max) ρ := by
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_min⟩ := (isCompact_pruneFeasibleSet n S ρ_max).exists_isMinOn hne
    (continuousOn_pruneObj_feasible q n b η κ S ρ_max hψ_cont)
  refine ⟨ρ₀, ⟨hρ₀_mem, hρ₀_min⟩, fun ρ₁ ⟨hρ₁_mem, hρ₁_min⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact Subsingleton.elim _ _
  · have hsc := strongConvexOn_pruneObj_euclidean (n := n) (b := b) hψ hμ hη hK hq
    have hm_pos := pruneObj_strongConvexModulus_pos hμ hη hK hq
    set m : ℝ := μ * η * Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)) (fun k ↦ q k ^ κ)
    have hmid_mem : (1 / 2 : ℝ) • ρ₁ + (1 / 2 : ℝ) • ρ₀ ∈ pruneFeasibleSet n S ρ_max :=
      convex_pruneFeasibleSet n S ρ_max hρ₁_mem hρ₀_mem (by norm_num) (by norm_num) (by norm_num)
    have hmid_ge : pruneObj q n b η κ ψ ρ₀ ≤
        pruneObj q n b η κ ψ ((1 / 2 : ℝ) • ρ₁ + (1 / 2 : ℝ) • ρ₀) :=
      hρ₀_min hmid_mem
    have hsc_mid := hsc.2 (x := WithLp.toLp 2 ρ₁) hρ₁_mem.1 (y := WithLp.toLp 2 ρ₀) hρ₀_mem.1
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have heq_val : pruneObj q n b η κ ψ ρ₁ = pruneObj q n b η κ ψ ρ₀ :=
      le_antisymm (hρ₁_min hρ₀_mem) (hρ₀_min hρ₁_mem)
    simp only [smul_eq_mul] at hsc_mid
    have hnorm_sq_nonpos :
        (1 / 2 : ℝ) * (1 / 2) * (m / 2 * ‖WithLp.toLp 2 ρ₁ - WithLp.toLp 2 ρ₀‖ ^ 2) ≤ 0 := by
      change pruneObj q n b η κ ψ ((1 / 2 : ℝ) • ρ₁ + (1 / 2 : ℝ) • ρ₀) ≤
          (1 / 2 : ℝ) * pruneObj q n b η κ ψ ρ₁ + (1 / 2 : ℝ) * pruneObj q n b η κ ψ ρ₀ -
            (1 / 2 : ℝ) * (1 / 2) * (m / 2 * ‖WithLp.toLp 2 ρ₁ - WithLp.toLp 2 ρ₀‖ ^ 2)
        at hsc_mid
      linarith
    have hnorm_zero : ‖WithLp.toLp 2 ρ₁ - WithLp.toLp 2 ρ₀‖ = 0 := by
      by_contra hne_norm
      have hpos_norm : 0 < ‖WithLp.toLp 2 ρ₁ - WithLp.toLp 2 ρ₀‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne_norm)
      have hpos_term :
          0 < (1 / 2 : ℝ) * (1 / 2) * (m / 2 * ‖WithLp.toLp 2 ρ₁ - WithLp.toLp 2 ρ₀‖ ^ 2) := by
        positivity
      linarith
    have heq_lp : WithLp.toLp 2 ρ₁ = WithLp.toLp 2 ρ₀ :=
      sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
    ext k
    exact congrArg (fun v : EuclideanSpace ℝ (Fin K) ↦ v k) heq_lp

/-- Strong convexity of `x ↦ x ^ 2` with modulus `2` on `[0, ρ_max]`. -/
theorem strongConvexOn_sq_Icc (ρ_max : ℝ) :
    StrongConvexOn (Set.Icc (0 : ℝ) ρ_max) 2 (fun x ↦ x ^ 2) := by
  refine ⟨convex_Icc 0 ρ_max, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  linarith [sq_nonneg (a * (x - y)), show a * x ^ 2 + (1 - a) * y ^ 2 -
    a * (1 - a) * (2 / 2 * (x - y) ^ 2) - (a * x + (1 - a) * y) ^ 2 = 0 by ring]

/-- Euclidean space sharpness theorem illustrating Theorem 3's remark (`camera_ready.tex:800-802`)
that `q_k^κ` vanishes at `q_k = 0` when `κ > 0`: if any coordinate `k₀` has zero quality score
`q k₀ = 0` and `0 < κ`, then `fun ρ : EuclideanSpace ℝ (Fin K) ↦ quadPruneObj q n b η κ ρ` fails
to be `μ`-strongly convex on `{ρ : EuclideanSpace ℝ (Fin K) | ∀ k, ρ k ∈ Set.Icc 0 ρ_max}` for
any `μ > 0`. -/
theorem not_strongConvexOn_quadPruneObj_euclidean_of_coord_zero {K : ℕ} {q n : Fin K → ℝ}
    {b η κ ρ_max : ℝ} (hρ : 0 < ρ_max) (k₀ : Fin K) (hq0 : q k₀ = 0) (hκ : 0 < κ) :
    ∀ μ : ℝ, 0 < μ →
      ¬ StrongConvexOn {ρ : EuclideanSpace ℝ (Fin K) | ∀ k, ρ k ∈ Set.Icc 0 ρ_max} μ
        (fun ρ ↦ quadPruneObj q n b η κ ρ) := by
  intro μ hμ hsc
  let x : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 fun _ ↦ 0
  let y : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 fun k ↦ if k = k₀ then ρ_max else 0
  have hx : ∀ k, x k ∈ Set.Icc 0 ρ_max := fun _ ↦ ⟨le_rfl, hρ.le⟩
  have hy : ∀ k, y k ∈ Set.Icc 0 ρ_max := fun k ↦ by
    dsimp only [y]
    split_ifs
    · exact ⟨hρ.le, le_rfl⟩
    · exact ⟨le_rfl, hρ.le⟩
  have hmid := hsc.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hobj_mid : quadPruneObj q n b η κ (((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y).ofLp) =
      (1 / 2 : ℝ) * quadPruneObj q n b η κ x + (1 / 2 : ℝ) * quadPruneObj q n b η κ y := by
    simp only [quadPruneObj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k = k₀
    · subst hk
      have hrpow : q k ^ κ = 0 := by rw [hq0, Real.zero_rpow hκ.ne']
      simp [x, y, hrpow]
      ring
    · simp [x, y, hk]
      ring
  have hne_xy : x - y ≠ 0 := by
    intro h0
    have h0k := congrArg (fun v : EuclideanSpace ℝ (Fin K) ↦ v k₀) h0
    simp [x, y] at h0k
    linarith
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hne_xy
  simp only [smul_eq_mul] at hmid
  have hpos : 0 < (1 / 2 : ℝ) * (1 / 2) * (μ / 2 * ‖x - y‖ ^ 2) := by positivity
  linarith

end ConvexityAndStrongConvexity

section ClosedFormAndKKT

/-- Clipped closed-form pruning ratio
`max 0 (min ρ_max ((b + lam) * n k / (2 * η * q k ^ κ)))` for layer `k` at multiplier `lam`. -/
@[expose]
noncomputable def pruneClosedForm {K : ℕ} (q n : Fin K → ℝ) (b η κ ρ_max lam : ℝ)
    (k : Fin K) : ℝ :=
  max 0 (min ρ_max ((b + lam) * n k / (2 * η * q k ^ κ)))

/-- Definitional unfolding of `pruneClosedForm`. -/
theorem pruneClosedForm_def {K : ℕ} (q n : Fin K → ℝ) (b η κ ρ_max lam : ℝ) (k : Fin K) :
    pruneClosedForm q n b η κ ρ_max lam k =
      max 0 (min ρ_max ((b + lam) * n k / (2 * η * q k ^ κ))) := rfl

/-- Symmetry of `[0, ρ_max]` clipping when `0 ≤ ρ_max`:
`max 0 (min ρ_max ·) = min ρ_max (max 0 ·)`. -/
theorem pruneClosedForm_eq_min_max {K : ℕ} (q n : Fin K → ℝ) (b η κ ρ_max lam : ℝ)
    (k : Fin K) (hρ : 0 ≤ ρ_max) :
    pruneClosedForm q n b η κ ρ_max lam k =
      min ρ_max (max 0 ((b + lam) * n k / (2 * η * q k ^ κ))) := by
  rw [pruneClosedForm_def, max_min_distrib_left, max_eq_right hρ]

/-- Nonnegativity of `pruneClosedForm`. -/
@[simp]
theorem pruneClosedForm_nonneg {K : ℕ} (q n : Fin K → ℝ) (b η κ ρ_max lam : ℝ) (k : Fin K) :
    0 ≤ pruneClosedForm q n b η κ ρ_max lam k :=
  le_max_left _ _

/-- Upper cap bound for `pruneClosedForm` when `0 ≤ ρ_max`. -/
@[simp]
theorem pruneClosedForm_le_rhoMax {K : ℕ} (q n : Fin K → ℝ) (b η κ ρ_max lam : ℝ)
    (k : Fin K) (hρ : 0 ≤ ρ_max) :
    pruneClosedForm q n b η κ ρ_max lam k ≤ ρ_max :=
  max_le hρ (min_le_left _ _)

/-- Membership of `pruneClosedForm` in `[0, ρ_max]` when `0 ≤ ρ_max`. -/
theorem pruneClosedForm_mem_Icc {K : ℕ} (q n : Fin K → ℝ) (b η κ ρ_max lam : ℝ)
    (k : Fin K) (hρ : 0 ≤ ρ_max) :
    pruneClosedForm q n b η κ ρ_max lam k ∈ Set.Icc 0 ρ_max :=
  ⟨pruneClosedForm_nonneg q n b η κ ρ_max lam k,
    pruneClosedForm_le_rhoMax q n b η κ ρ_max lam k hρ⟩

/-- Strict positivity of `pruneClosedForm` when `0 < ρ_max`, `0 < b + lam`, `0 < η`, `0 < n k`,
and `0 < q k ^ κ`. -/
theorem pruneClosedForm_pos_of_add_pos {K : ℕ} {q n : Fin K → ℝ} {b η κ ρ_max lam : ℝ}
    {k : Fin K} (hρ : 0 < ρ_max) (hbl : 0 < b + lam) (hη : 0 < η) (hn : 0 < n k)
    (hq : 0 < q k ^ κ) :
    0 < pruneClosedForm q n b η κ ρ_max lam k := by
  rw [pruneClosedForm_def]
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  exact lt_min hρ (by positivity)

/-- Strict positivity of `pruneClosedForm` when `0 < ρ_max`, `0 < b`, `0 ≤ lam`, `0 < η`,
`0 < n k`, and `0 < q k ^ κ`. -/
theorem pruneClosedForm_pos_of_pos {K : ℕ} {q n : Fin K → ℝ} {b η κ ρ_max lam : ℝ}
    {k : Fin K} (hρ : 0 < ρ_max) (hb : 0 < b) (hη : 0 < η) (hn : 0 < n k)
    (hq : 0 < q k ^ κ) (hlam : 0 ≤ lam) :
    0 < pruneClosedForm q n b η κ ρ_max lam k :=
  pruneClosedForm_pos_of_add_pos hρ (add_pos_of_pos_of_nonneg hb hlam) hη hn hq

/-- Monotonicity of `lam ↦ pruneClosedForm q n b η κ ρ_max lam k` when `0 ≤ η`, `∀ k, 0 ≤ n k`,
and `∀ k, 0 ≤ q k ^ κ`. -/
theorem pruneClosedForm_monotone_lam {K : ℕ} {q n : Fin K → ℝ} {b η κ ρ_max : ℝ}
    (hη : 0 ≤ η) (hn : ∀ k, 0 ≤ n k) (hq : ∀ k, 0 ≤ q k ^ κ) (k : Fin K) :
    Monotone (fun lam ↦ pruneClosedForm q n b η κ ρ_max lam k) := by
  intro lam₁ lam₂ hlam
  dsimp only
  rw [pruneClosedForm_def, pruneClosedForm_def]
  refine max_le_max_left 0 (min_le_min_left ρ_max ?_)
  have hden : 0 ≤ 2 * η * q k ^ κ := mul_nonneg (mul_nonneg zero_le_two hη) (hq k)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_right hlam b) (hn k))
    hden

/-- Global continuity of `lam ↦ pruneClosedForm q n b η κ ρ_max lam k`. -/
theorem continuous_pruneClosedForm_lam {K : ℕ} (q n : Fin K → ℝ) (b η κ ρ_max : ℝ)
    (k : Fin K) :
    Continuous (fun lam ↦ pruneClosedForm q n b η κ ρ_max lam k) := by
  unfold pruneClosedForm
  fun_prop

/-- Continuity on any set `s : Set ℝ` of `lam ↦ pruneClosedForm q n b η κ ρ_max lam k`. -/
theorem continuousOn_pruneClosedForm {K : ℕ} (q n : Fin K → ℝ) (b η κ ρ_max : ℝ)
    (k : Fin K) (s : Set ℝ) :
    ContinuousOn (fun lam ↦ pruneClosedForm q n b η κ ρ_max lam k) s :=
  (continuous_pruneClosedForm_lam q n b η κ ρ_max k).continuousOn

private lemma pruneClosedForm_of_rhoMax_le {K : ℕ} {q n : Fin K → ℝ} {b η κ ρ_max lam : ℝ}
    {k : Fin K} (hρ : 0 ≤ ρ_max) (hle : ρ_max ≤ (b + lam) * n k / (2 * η * q k ^ κ)) :
    pruneClosedForm q n b η κ ρ_max lam k = ρ_max := by
  rw [pruneClosedForm_def, min_eq_left hle, max_eq_right hρ]

private lemma eq_div_of_pruneClosedForm_mem_Ioo {K : ℕ} {q n : Fin K → ℝ} {b η κ ρ_max lam : ℝ}
    {k : Fin K} (hmem : pruneClosedForm q n b η κ ρ_max lam k ∈ Set.Ioo 0 ρ_max) :
    (b + lam) * n k / (2 * η * q k ^ κ) = pruneClosedForm q n b η κ ρ_max lam k := by
  have hρ_pos : 0 < ρ_max := hmem.1.trans hmem.2
  rw [pruneClosedForm_def] at hmem ⊢
  set r : ℝ := (b + lam) * n k / (2 * η * q k ^ κ)
  have hr0 : 0 ≤ r := by
    by_contra hlt
    push Not at hlt
    rw [max_eq_left ((min_le_right ρ_max r).trans hlt.le)] at hmem
    exact lt_irrefl 0 hmem.1
  have hr_le : r ≤ ρ_max := by
    by_contra hgt
    push Not at hgt
    rw [min_eq_left hgt.le, max_eq_right hρ_pos.le] at hmem
    exact lt_irrefl ρ_max hmem.2
  rw [min_eq_right hr_le, max_eq_right hr0]

private lemma coord_kkt_prod_nonneg_of_nonneg {ρ_max r x : ℝ} (hx : x ≤ ρ_max) :
    0 ≤ (min ρ_max r - r) * (x - min ρ_max r) := by
  rcases le_total r ρ_max with hr | hr
  · rw [min_eq_right hr, sub_self, zero_mul]
  · rw [min_eq_left hr]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hr) (sub_nonpos.mpr hx)

private def coordCLM (K : ℕ) (k : Fin K) : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ where
  toFun := fun ρ ↦ ρ k
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  cont := PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) k

private lemma coordCLM_apply (K : ℕ) (k : Fin K) (ρ : EuclideanSpace ℝ (Fin K)) :
    coordCLM K k ρ = ρ k := rfl

private lemma hasFDerivAt_quadPruneObj_euclidean {K : ℕ} (q n : Fin K → ℝ) (b η κ : ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin K)) :
    HasFDerivAt (fun ρ : EuclideanSpace ℝ (Fin K) ↦ quadPruneObj q n b η κ ρ)
      (∑ k : Fin K, (-b * n k + 2 * η * q k ^ κ * ρ₀ k) • coordCLM K k) ρ₀ := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasFDerivAt (fun ρ : EuclideanSpace ℝ (Fin K) ↦
        b * n k * (1 - ρ k) + η * q k ^ κ * ρ k ^ 2)
        ((-b * n k + 2 * η * q k ^ κ * ρ₀ k) • coordCLM K k) ρ₀ := by
    intro k _
    have hproj : HasFDerivAt (fun ρ : EuclideanSpace ℝ (Fin K) ↦ ρ k) (coordCLM K k) ρ₀ :=
      (coordCLM K k).hasFDerivAt
    have h1 : HasFDerivAt (fun ρ : EuclideanSpace ℝ (Fin K) ↦ b * n k * (1 - ρ k))
        ((b * n k) • ((0 : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ) - coordCLM K k)) ρ₀ :=
      ((hasFDerivAt_const (1 : ℝ) ρ₀).sub hproj).const_mul (b * n k)
    have h2 : HasFDerivAt (fun ρ : EuclideanSpace ℝ (Fin K) ↦ η * q k ^ κ * ρ k ^ 2)
        ((η * q k ^ κ) • (((2 : ℕ) • (ρ₀ k) ^ (2 - 1)) • coordCLM K k)) ρ₀ :=
      ((hasFDerivAt_pow (x := ρ₀ k) 2).comp ρ₀ hproj).const_mul (η * q k ^ κ)
    convert h1.add h2 using 1
    ext v
    simp only [add_apply, smul_apply, sub_apply, zero_apply, coordCLM_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  simpa only [quadPruneObj_apply] using HasFDerivAt.fun_sum hterm

/-- Sufficiency of the KKT conditions for the quadratic pruning program: if `lam ≥ 0`
satisfies primal feasibility and complementary slackness for `pruneClosedForm q n b η κ ρ_max lam`,
then `pruneClosedForm q n b η κ ρ_max lam` is the unique global minimizer of
`quadPruneObj q n b η κ` over `pruneFeasibleSet n S ρ_max`. -/
theorem prune_kkt_sufficient {K : ℕ} {q n : Fin K → ℝ} {b η κ ρ_max S lam : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hρ : 0 ≤ ρ_max) (hn : ∀ k, 0 < n k)
    (hq : ∀ k, 0 < q k ^ κ) (hlam : 0 ≤ lam)
    (hS : S ≤ ∑ k, n k * pruneClosedForm q n b η κ ρ_max lam k)
    (hcomp : lam * (∑ k, n k * pruneClosedForm q n b η κ ρ_max lam k - S) = 0) :
    pruneClosedForm q n b η κ ρ_max lam ∈ pruneFeasibleSet n S ρ_max ∧
      IsMinOn (quadPruneObj q n b η κ) (pruneFeasibleSet n S ρ_max)
        (pruneClosedForm q n b η κ ρ_max lam) ∧
      ∀ ρ ∈ pruneFeasibleSet n S ρ_max,
        IsMinOn (quadPruneObj q n b η κ) (pruneFeasibleSet n S ρ_max) ρ →
        ρ = pruneClosedForm q n b η κ ρ_max lam := by
  set ρStar := pruneClosedForm q n b η κ ρ_max lam
  have hfeas : ρStar ∈ pruneFeasibleSet n S ρ_max :=
    ⟨fun k ↦ pruneClosedForm_mem_Icc q n b η κ ρ_max lam k hρ, hS⟩
  refine ⟨hfeas, ?_⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine ⟨fun ρ _ ↦ le_of_eq (congrArg _ (Subsingleton.elim ρStar ρ)),
      fun ρ _ _ ↦ Subsingleton.elim ρ ρStar⟩
  · have hsc := strongConvexOn_pruneObj_euclidean (n := n) (b := b) (κ := κ)
      (strongConvexOn_sq_Icc ρ_max) (by norm_num : (0 : ℝ) < 2) hη hK hq
    set m : ℝ := 2 * η * Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)) (fun k ↦ q k ^ κ)
    have hm_pos : 0 < m :=
      pruneObj_strongConvexModulus_pos (by norm_num : (0 : ℝ) < 2) hη hK hq
    have hquad_gap : ∀ ρ ∈ pruneFeasibleSet n S ρ_max,
        quadPruneObj q n b η κ ρStar +
          m / 2 * ‖WithLp.toLp 2 ρ - WithLp.toLp 2 ρStar‖ ^ 2 ≤
        quadPruneObj q n b η κ ρ := by
      intro ρ hρ_mem
      set xStar : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 ρStar
      set y : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 ρ
      have hxStar_box : xStar ∈ {v : EuclideanSpace ℝ (Fin K) | ∀ k, v k ∈ Set.Icc 0 ρ_max} :=
        fun k ↦ hfeas.1 k
      have hy_box : y ∈ {v : EuclideanSpace ℝ (Fin K) | ∀ k, v k ∈ Set.Icc 0 ρ_max} :=
        fun k ↦ hρ_mem.1 k
      have hfderiv := (hasFDerivAt_quadPruneObj_euclidean q n b η κ xStar).hasFDerivWithinAt
        (s := {v : EuclideanSpace ℝ (Fin K) | ∀ k, v k ∈ Set.Icc 0 ρ_max})
      have hfirst := hsc.add_add_le_of_hasFDerivWithinAt hxStar_box hy_box hfderiv
      have hvi : 0 ≤ (∑ k : Fin K, (-b * n k + 2 * η * q k ^ κ * xStar k) • coordCLM K k)
          (y - xStar) := by
        simp only [sum_apply, smul_apply, coordCLM_apply, smul_eq_mul]
        have hxStar_eq : ∀ k : Fin K, xStar k = ρStar k := fun _ ↦ rfl
        have hy_eq : ∀ k : Fin K, (y - xStar) k = ρ k - ρStar k := fun _ ↦ rfl
        simp_rw [hxStar_eq, hy_eq]
        have hdecomp : ∑ k : Fin K, (-b * n k + 2 * η * q k ^ κ * ρStar k) * (ρ k - ρStar k) =
            ∑ k : Fin K, (2 * η * q k ^ κ * ρStar k - (b + lam) * n k) * (ρ k - ρStar k) +
              lam * (∑ k : Fin K, n k * ρ k - S) -
              lam * (∑ k : Fin K, n k * ρStar k - S) := by
          have hS_eq : lam * (∑ k : Fin K, n k * ρ k - S) -
              lam * (∑ k : Fin K, n k * ρStar k - S) =
              ∑ k : Fin K, lam * n k * (ρ k - ρStar k) := by
            rw [← mul_sub, show (∑ k, n k * ρ k - S) - (∑ k, n k * ρStar k - S) =
                ∑ k, n k * (ρ k - ρStar k) by
              rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ by ring]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [add_sub_assoc, hS_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hdecomp, hcomp, sub_zero]
        refine add_nonneg (Finset.sum_nonneg fun k _ ↦ ?_)
          (mul_nonneg hlam (sub_nonneg.mpr hρ_mem.2))
        have hden : 0 < 2 * η * q k ^ κ := mul_pos (mul_pos zero_lt_two hη) (hq k)
        set r : ℝ := (b + lam) * n k / (2 * η * q k ^ κ)
        have hr_nonneg : 0 ≤ r := by
          have hnk : 0 < n k := hn k
          have hbl : 0 < b + lam := add_pos_of_pos_of_nonneg hb hlam
          positivity
        have hmax_eq : max 0 (min ρ_max r) = min ρ_max r :=
          max_eq_right (le_min hρ hr_nonneg)
        have hid : (2 * η * q k ^ κ * ρStar k - (b + lam) * n k) * (ρ k - ρStar k) =
            (2 * η * q k ^ κ) * ((min ρ_max r - r) * (ρ k - min ρ_max r)) := by
          have hr : (b + lam) * n k = (2 * η * q k ^ κ) * r :=
            (mul_div_cancel₀ _ hden.ne').symm
          have hρStar_k : ρStar k = min ρ_max r := by
            rw [← hmax_eq]
            rfl
          rw [hr, hρStar_k]
          ring
        rw [hid]
        exact mul_nonneg hden.le (coord_kkt_prod_nonneg_of_nonneg (hρ_mem.1 k).2)
      change quadPruneObj q n b η κ ρStar +
          (∑ k : Fin K, (-b * n k + 2 * η * q k ^ κ * xStar k) • coordCLM K k) (y - xStar) +
          m / 2 * ‖y - xStar‖ ^ 2 ≤
        quadPruneObj q n b η κ ρ at hfirst
      linarith
    refine ⟨isMinOn_iff.mpr fun ρ hρ_mem ↦ ?_, fun ρ hρ_mem hmin_ρ ↦ ?_⟩
    · have hgap := hquad_gap ρ hρ_mem
      have hnonneg : 0 ≤ m / 2 * ‖WithLp.toLp 2 ρ - WithLp.toLp 2 ρStar‖ ^ 2 := by positivity
      linarith
    · have hgap := hquad_gap ρ hρ_mem
      have hle : quadPruneObj q n b η κ ρ ≤ quadPruneObj q n b η κ ρStar := hmin_ρ hfeas
      have hnorm_zero : ‖WithLp.toLp 2 ρ - WithLp.toLp 2 ρStar‖ = 0 := by
        by_contra hne_norm
        have hpos_norm : 0 < ‖WithLp.toLp 2 ρ - WithLp.toLp 2 ρStar‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne_norm)
        have hpos_term : 0 < m / 2 * ‖WithLp.toLp 2 ρ - WithLp.toLp 2 ρStar‖ ^ 2 := by positivity
        linarith
      have heq_lp : WithLp.toLp 2 ρ = WithLp.toLp 2 ρStar :=
        sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
      ext k
      exact congrArg (fun v : EuclideanSpace ℝ (Fin K) ↦ v k) heq_lp

private lemma pruneWeightedSum_strictMonoOn {K : ℕ} {q n : Fin K → ℝ} {b η κ ρ_max : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hρ : 0 < ρ_max) (hn : ∀ k, 0 < n k) (hq : ∀ k, 0 < q k ^ κ)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlt : lam₁ < lam₂)
    (hlt_sum : ∑ k, n k * pruneClosedForm q n b η κ ρ_max lam₁ k < ρ_max * ∑ k, n k) :
    ∑ k, n k * pruneClosedForm q n b η κ ρ_max lam₁ k <
      ∑ k, n k * pruneClosedForm q n b η κ ρ_max lam₂ k := by
  have hex : ∃ k₀ : Fin K, pruneClosedForm q n b η κ ρ_max lam₁ k₀ < ρ_max := by
    by_contra hAll
    push Not at hAll
    have hge : ρ_max * ∑ k, n k ≤ ∑ k, n k * pruneClosedForm q n b η κ ρ_max lam₁ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hAll k) (hn k).le
    linarith
  obtain ⟨k₀, hk₀_lt⟩ := hex
  have hk₀_pos : 0 < pruneClosedForm q n b η κ ρ_max lam₁ k₀ :=
    pruneClosedForm_pos_of_pos hρ hb hη (hn k₀) (hq k₀) hlam₁
  have hr₁_eq : (b + lam₁) * n k₀ / (2 * η * q k₀ ^ κ) =
      pruneClosedForm q n b η κ ρ_max lam₁ k₀ :=
    eq_div_of_pruneClosedForm_mem_Ioo ⟨hk₀_pos, hk₀_lt⟩
  have hden : 0 < 2 * η * q k₀ ^ κ := mul_pos (mul_pos zero_lt_two hη) (hq k₀)
  have hr_lt : (b + lam₁) * n k₀ / (2 * η * q k₀ ^ κ) <
      (b + lam₂) * n k₀ / (2 * η * q k₀ ^ κ) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (add_lt_add_right hlt b) (hn k₀)) hden
  have hk₀_strict : pruneClosedForm q n b η κ ρ_max lam₁ k₀ <
      pruneClosedForm q n b η κ ρ_max lam₂ k₀ := by
    rw [← hr₁_eq, pruneClosedForm_def]
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    exact lt_min (hr₁_eq ▸ hk₀_lt) hr_lt
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (pruneClosedForm_monotone_lam hη.le (fun j ↦ (hn j).le) (fun j ↦ (hq j).le) k hlt.le)
      (hn k).le
  · exact mul_lt_mul_of_pos_left hk₀_strict (hn k₀)

/-- Existence and uniqueness of the KKT dual multiplier `lamStar ≥ 0` for the quadratic
pruning program whenever `0 < ρ_max` and `S < ρ_max * ∑ k, n k`. -/
theorem existsUnique_prune_kkt_multiplier {K : ℕ} {q n : Fin K → ℝ} {b η κ ρ_max S : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hρ : 0 < ρ_max) (hn : ∀ k, 0 < n k)
    (hq : ∀ k, 0 < q k ^ κ) (hS : S < ρ_max * ∑ k, n k) :
    ∃! lamStar : ℝ,
      0 ≤ lamStar ∧
      S ≤ ∑ k, n k * pruneClosedForm q n b η κ ρ_max lamStar k ∧
      lamStar * (∑ k, n k * pruneClosedForm q n b η κ ρ_max lamStar k - S) = 0 := by
  let Φ : ℝ → ℝ := fun lam ↦ ∑ k, n k * pruneClosedForm q n b η κ ρ_max lam k
  have huniq : ∀ lam₁ lam₂ : ℝ,
      0 ≤ lam₁ → S ≤ Φ lam₁ → lam₁ * (Φ lam₁ - S) = 0 →
      0 ≤ lam₂ → S ≤ Φ lam₂ → lam₂ * (Φ lam₂ - S) = 0 →
      lam₁ = lam₂ := by
    intro lam₁ lam₂ h1 hS1 hc1 h2 hS2 hc2
    rcases lt_trichotomy lam₁ lam₂ with hlt | rfl | hgt
    · have h2_pos : 0 < lam₂ := lt_of_le_of_lt h1 hlt
      have hΦ2 : Φ lam₂ = S := sub_eq_zero.mp ((mul_eq_zero.mp hc2).resolve_left h2_pos.ne')
      have hmono : Φ lam₁ ≤ Φ lam₂ := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left
          (pruneClosedForm_monotone_lam hη.le (fun j ↦ (hn j).le) (fun j ↦ (hq j).le) k hlt.le)
          (hn k).le
      have hlt_sum : Φ lam₁ < ρ_max * ∑ k, n k := lt_of_le_of_lt (hmono.trans_eq hΦ2) hS
      have hstrict := pruneWeightedSum_strictMonoOn hb hη hρ hn hq h1 hlt hlt_sum
      linarith
    · rfl
    · have h1_pos : 0 < lam₁ := lt_of_le_of_lt h2 hgt
      have hΦ1 : Φ lam₁ = S := sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_left h1_pos.ne')
      have hmono : Φ lam₂ ≤ Φ lam₁ := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left
          (pruneClosedForm_monotone_lam hη.le (fun j ↦ (hn j).le) (fun j ↦ (hq j).le) k hgt.le)
          (hn k).le
      have hlt_sum : Φ lam₂ < ρ_max * ∑ k, n k := lt_of_le_of_lt (hmono.trans_eq hΦ1) hS
      have hstrict := pruneWeightedSum_strictMonoOn hb hη hρ hn hq h2 hgt hlt_sum
      linarith
  by_cases h0 : S ≤ Φ 0
  · exact ⟨0, ⟨le_rfl, h0, zero_mul _⟩,
      fun lam ⟨hl, hSl, hcl⟩ ↦ huniq lam 0 hl hSl hcl le_rfl h0 (zero_mul _)⟩
  · push Not at h0
    have hne : (Finset.univ : Finset (Fin K)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp only [Φ, hempty, Finset.sum_empty, mul_zero] at h0 hS
      linarith
    let lamMax : ℝ :=
      max (2 * η * ρ_max * Finset.univ.sup' hne (fun k ↦ q k ^ κ / n k) - b) 0
    have hlamMax_nonneg : 0 ≤ lamMax := le_max_right _ _
    have hΦ_max : Φ lamMax = ρ_max * ∑ k, n k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_sup : q k ^ κ / n k ≤ Finset.univ.sup' hne (fun j ↦ q j ^ κ / n j) :=
        Finset.le_sup' (fun j ↦ q j ^ κ / n j) (Finset.mem_univ k)
      have hbl : 2 * η * ρ_max * (q k ^ κ / n k) ≤ b + lamMax := by
        have h1 : 2 * η * ρ_max * (q k ^ κ / n k) ≤
            2 * η * ρ_max * Finset.univ.sup' hne (fun j ↦ q j ^ κ / n j) :=
          mul_le_mul_of_nonneg_left hk_sup (by positivity)
        have h2 : 2 * η * ρ_max * Finset.univ.sup' hne (fun j ↦ q j ^ κ / n j) - b ≤ lamMax :=
          le_max_left _ _
        linarith
      have hden : 0 < 2 * η * q k ^ κ := mul_pos (mul_pos zero_lt_two hη) (hq k)
      have hge_rho : ρ_max ≤ (b + lamMax) * n k / (2 * η * q k ^ κ) := by
        rw [le_div_iff₀ hden]
        calc
          ρ_max * (2 * η * q k ^ κ) = (2 * η * ρ_max * (q k ^ κ / n k)) * n k := by
            field_simp [(hn k).ne']
          _ ≤ (b + lamMax) * n k := mul_le_mul_of_nonneg_right hbl (hn k).le
      rw [pruneClosedForm_of_rhoMax_le hρ.le hge_rho, mul_comm]
    have hcont : ContinuousOn Φ (Set.Icc 0 lamMax) :=
      continuousOn_finsetSum _ fun k _ ↦
        continuousOn_const.mul (continuousOn_pruneClosedForm q n b η κ ρ_max k _)
    obtain ⟨lamStar, hmem, hEq⟩ :=
      intermediate_value_Icc hlamMax_nonneg hcont ⟨h0.le, hΦ_max ▸ hS.le⟩
    have hcomp : lamStar * (Φ lamStar - S) = 0 := by rw [hEq, sub_self, mul_zero]
    exact ⟨lamStar, ⟨hmem.1, hEq.symm.le, hcomp⟩,
      fun lam ⟨hl, hSl, hcl⟩ ↦ huniq lam lamStar hl hSl hcl hmem.1 hEq.symm.le hcomp⟩

private lemma isMinOn_box_pruneClosedForm_zero {K : ℕ} {q n : Fin K → ℝ} {b η κ ρ_max : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hρ : 0 ≤ ρ_max) (hn : ∀ k, 0 < n k) (hq : ∀ k, 0 < q k ^ κ) :
    IsMinOn (quadPruneObj q n b η κ) {ρ : Fin K → ℝ | ∀ k, ρ k ∈ Set.Icc 0 ρ_max}
      (pruneClosedForm q n b η κ ρ_max 0) := by
  have hS0 : (0 : ℝ) ≤ ∑ k, n k * pruneClosedForm q n b η κ ρ_max 0 k :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hn k).le (pruneClosedForm_nonneg q n b η κ ρ_max 0 k)
  have hkkt := prune_kkt_sufficient (S := 0) hb hη hρ hn hq le_rfl hS0 (zero_mul _)
  intro ρ hρ_mem
  have hfeas : ρ ∈ pruneFeasibleSet n 0 ρ_max :=
    ⟨hρ_mem, Finset.sum_nonneg fun k _ ↦ mul_nonneg (hn k).le (hρ_mem k).1⟩
  exact hkkt.2.1 hfeas

/-- Closed-form solution theorem for the quadratic pruning program: under `0 < b`, `0 < η`,
`0 < ρ_max`, `∀ k, 0 < n k`, `∀ k, 0 < q k ^ κ`, and `S < ρ_max * ∑ k, n k`, there exists a
unique `lamStar ≥ 0` satisfying the KKT conditions;
`ρStar := pruneClosedForm q n b η κ ρ_max lamStar` is the unique global minimizer of
`quadPruneObj q n b η κ` on `pruneFeasibleSet n S ρ_max`; if `0 < lamStar` then
`∑ k, n k * ρStar k = S`; and if `lamStar = 0` then
`S ≤ ∑ k, n k * pruneClosedForm q n b η κ ρ_max 0 k` and `pruneClosedForm q n b η κ ρ_max 0`
minimizes `quadPruneObj q n b η κ` over `[0, ρ_max]^K`. -/
theorem prune_closed_form_theorem {K : ℕ} {q n : Fin K → ℝ} {b η κ ρ_max S : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hρ : 0 < ρ_max) (hn : ∀ k, 0 < n k)
    (hq : ∀ k, 0 < q k ^ κ) (hS : S < ρ_max * ∑ k, n k) :
    ∃! lamStar : ℝ,
      let ρStar := pruneClosedForm q n b η κ ρ_max lamStar
      0 ≤ lamStar ∧
      S ≤ ∑ k, n k * ρStar k ∧
      lamStar * (∑ k, n k * ρStar k - S) = 0 ∧
      ρStar ∈ pruneFeasibleSet n S ρ_max ∧
      IsMinOn (quadPruneObj q n b η κ) (pruneFeasibleSet n S ρ_max) ρStar ∧
      (∀ ρ ∈ pruneFeasibleSet n S ρ_max,
        IsMinOn (quadPruneObj q n b η κ) (pruneFeasibleSet n S ρ_max) ρ → ρ = ρStar) ∧
      (0 < lamStar → ∑ k, n k * ρStar k = S) ∧
      (lamStar = 0 →
        S ≤ ∑ k, n k * pruneClosedForm q n b η κ ρ_max 0 k ∧
        IsMinOn (quadPruneObj q n b η κ) {ρ : Fin K → ℝ | ∀ k, ρ k ∈ Set.Icc 0 ρ_max}
          (pruneClosedForm q n b η κ ρ_max 0)) := by
  obtain ⟨lamStar, ⟨hlam, hfeas_sum, hcomp⟩, huniq⟩ :=
    existsUnique_prune_kkt_multiplier hb hη hρ hn hq hS
  have hkkt := prune_kkt_sufficient hb hη hρ.le hn hq hlam hfeas_sum hcomp
  refine ⟨lamStar, ?_, fun lam ⟨hl, hSl, hcl, _⟩ ↦ huniq lam ⟨hl, hSl, hcl⟩⟩
  refine ⟨hlam, hfeas_sum, hcomp, hkkt.1, hkkt.2.1, hkkt.2.2, ?_, ?_⟩
  · intro hpos
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomp).resolve_left hpos.ne')
  · rintro rfl
    exact ⟨hfeas_sum, isMinOn_box_pruneClosedForm_zero hb hη hρ.le hn hq⟩

private lemma pruneLagrangian_sq_eq_add_quadPruneObj {K : ℕ} (q n : Fin K → ℝ)
    (b η κ S lam : ℝ) (ρ : Fin K → ℝ) :
    pruneLagrangian q n b η κ S (fun x ↦ x ^ 2) ρ lam =
      lam * (S - ∑ k, n k) + quadPruneObj q n (b + lam) η κ ρ := by
  simp only [pruneLagrangian_apply, quadPruneObj_apply]
  have hsum : ∑ k, (b * n k * (1 - ρ k) + η * q k ^ κ * ρ k ^ 2) - ∑ k, lam * (n k * ρ k) =
      ∑ k, ((b + lam) * n k * (1 - ρ k) + η * q k ^ κ * ρ k ^ 2) - ∑ k, lam * n k := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith

/-- Saddle-point property for the quadratic pruning Lagrangian `pruneLagrangian`: for any
`lamStar ≥ 0` satisfying primal feasibility and complementary slackness for
`ρStar := pruneClosedForm q n b η κ ρ_max lamStar`, `(ρStar, lamStar)` is a global saddle point
over `ρ ∈ [0, ρ_max]^K` and `lam ≥ 0`. -/
theorem pruneLagrangian_saddle {K : ℕ} {q n : Fin K → ℝ} {b η κ ρ_max S lamStar : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hρ : 0 ≤ ρ_max) (hn : ∀ k, 0 < n k)
    (hq : ∀ k, 0 < q k ^ κ) (hlamStar : 0 ≤ lamStar)
    (hS : S ≤ ∑ k, n k * pruneClosedForm q n b η κ ρ_max lamStar k)
    (hcomp : lamStar * (∑ k, n k * pruneClosedForm q n b η κ ρ_max lamStar k - S) = 0) :
    let ρStar := pruneClosedForm q n b η κ ρ_max lamStar
    ∀ (ρ : Fin K → ℝ), (∀ k, ρ k ∈ Set.Icc 0 ρ_max) →
      ∀ (lam : ℝ), 0 ≤ lam →
        pruneLagrangian q n b η κ S (fun x ↦ x ^ 2) ρStar lam ≤
          pruneLagrangian q n b η κ S (fun x ↦ x ^ 2) ρStar lamStar ∧
        pruneLagrangian q n b η κ S (fun x ↦ x ^ 2) ρStar lamStar ≤
          pruneLagrangian q n b η κ S (fun x ↦ x ^ 2) ρ lamStar := by
  intro ρStar ρ hρ_mem lam hlam
  have hfeas : ρStar ∈ pruneFeasibleSet n S ρ_max :=
    ⟨fun k ↦ pruneClosedForm_mem_Icc q n b η κ ρ_max lamStar k hρ, hS⟩
  refine ⟨?_, ?_⟩
  · exact (pruneLagrangian_le_pruneObj q n b η κ S (fun x ↦ x ^ 2) hlam hfeas).trans_eq
      (pruneLagrangian_eq_pruneObj q n b η κ S (fun x ↦ x ^ 2) hcomp).symm
  · have hmin_box := isMinOn_box_pruneClosedForm_zero (q := q) (n := n) (κ := κ)
      (add_pos_of_pos_of_nonneg hb hlamStar) hη hρ hn hq hρ_mem
    have hcf : pruneClosedForm q n (b + lamStar) η κ ρ_max 0 = ρStar := by
      ext k; simp [ρStar, pruneClosedForm_def]
    rw [hcf] at hmin_box
    rw [pruneLagrangian_sq_eq_add_quadPruneObj, pruneLagrangian_sq_eq_add_quadPruneObj]
    exact add_le_add_right hmin_box _

/-- Strong duality for the quadratic pruning program under strict Slater feasibility
`S < ρ_max * ∑ k, n k`: the optimal primal objective `quadPruneObj q n b η κ ρStar` equals the
greatest Lagrangian dual lower bound over `lam ≥ 0`. -/
theorem prune_strong_duality {K : ℕ} {q n : Fin K → ℝ} {b η κ ρ_max S : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hρ : 0 < ρ_max) (hn : ∀ k, 0 < n k)
    (hq : ∀ k, 0 < q k ^ κ) (hS : S < ρ_max * ∑ k, n k) :
    ∃ lamStar ≥ 0,
      let ρStar := pruneClosedForm q n b η κ ρ_max lamStar
      ρStar ∈ pruneFeasibleSet n S ρ_max ∧
      IsMinOn (quadPruneObj q n b η κ) (pruneFeasibleSet n S ρ_max) ρStar ∧
      IsGreatest
        {d : ℝ | ∃ lam : ℝ, 0 ≤ lam ∧
          ∀ ρ : Fin K → ℝ, (∀ k, ρ k ∈ Set.Icc 0 ρ_max) →
            d ≤ pruneLagrangian q n b η κ S (fun x ↦ x ^ 2) ρ lam}
        (quadPruneObj q n b η κ ρStar) := by
  obtain ⟨lamStar, ⟨hlamStar, hS_feas, hcomp, hfeas, hmin, _⟩, _⟩ :=
    prune_closed_form_theorem hb hη hρ hn hq hS
  refine ⟨lamStar, hlamStar, hfeas, hmin, ⟨lamStar, hlamStar, fun ρ hρ_mem ↦ ?_⟩, ?_⟩
  · exact (pruneLagrangian_eq_pruneObj q n b η κ S (fun x ↦ x ^ 2) hcomp).symm.trans_le
      (pruneLagrangian_saddle hb hη hρ.le hn hq hlamStar hS_feas hcomp ρ hρ_mem
        lamStar hlamStar).2
  · rintro d ⟨lam, hlam, hd⟩
    exact (hd _ hfeas.1).trans
      (pruneLagrangian_le_pruneObj q n b η κ S (fun x ↦ x ^ 2) hlam hfeas)

/-- Characterization of the unconstrained regime `lamStar = 0` for the unique KKT dual
multiplier `lamStar ≥ 0` of `prune_closed_form_theorem`: `lamStar = 0` if and only if the
unconstrained optimizer `pruneClosedForm q n b η κ ρ_max 0` already satisfies the global sparsity
constraint `S ≤ ∑ k, n k * pruneClosedForm q n b η κ ρ_max 0 k`. -/
theorem prune_unconstrained_feasible_iff {K : ℕ} {q n : Fin K → ℝ} {b η κ ρ_max S lamStar : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hρ : 0 < ρ_max) (hn : ∀ k, 0 < n k)
    (hq : ∀ k, 0 < q k ^ κ) (hS : S < ρ_max * ∑ k, n k) (hlam : 0 ≤ lamStar)
    (hfeas : S ≤ ∑ k, n k * pruneClosedForm q n b η κ ρ_max lamStar k)
    (hcomp : lamStar * (∑ k, n k * pruneClosedForm q n b η κ ρ_max lamStar k - S) = 0) :
    lamStar = 0 ↔ S ≤ ∑ k, n k * pruneClosedForm q n b η κ ρ_max 0 k := by
  refine ⟨fun h0 ↦ h0 ▸ hfeas, fun h0 ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_prune_kkt_multiplier hb hη hρ hn hq hS
  exact (huniq lamStar ⟨hlam, hfeas, hcomp⟩).trans
    (huniq 0 ⟨le_rfl, h0, zero_mul _⟩).symm

/-- Full-sparsity boundary theorem: at `S = ρ_max * ∑ k, n k` with `0 ≤ ρ_max` and
`∀ k, 0 < n k`, the unique feasible pruning vector is `fun _ : Fin K ↦ ρ_max`, which is
therefore the unique global minimizer of `pruneObj q n b η κ ψ` over
`pruneFeasibleSet n S ρ_max`. -/
theorem prune_closed_form_full_sparsity {K : ℕ} (q n : Fin K → ℝ) (b η κ ρ_max : ℝ)
    (ψ : ℝ → ℝ) {S : ℝ} (hρ : 0 ≤ ρ_max) (hn : ∀ k, 0 < n k)
    (hS : S = ρ_max * ∑ k, n k) :
    (fun _ : Fin K ↦ ρ_max) ∈ pruneFeasibleSet n S ρ_max ∧
      IsMinOn (pruneObj q n b η κ ψ) (pruneFeasibleSet n S ρ_max) (fun _ : Fin K ↦ ρ_max) ∧
      ∀ ρ ∈ pruneFeasibleSet n S ρ_max,
        IsMinOn (pruneObj q n b η κ ψ) (pruneFeasibleSet n S ρ_max) ρ →
        ρ = fun _ : Fin K ↦ ρ_max := by
  subst hS
  have huniq_feas :
      ∀ ρ ∈ pruneFeasibleSet n (ρ_max * ∑ k, n k) ρ_max, ρ = fun _ : Fin K ↦ ρ_max := by
    intro ρ hρ_mem
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 ≤ n k * ρ_max - n k * ρ k :=
      fun k _ ↦ by
        have hle : n k * ρ k ≤ n k * ρ_max :=
          mul_le_mul_of_nonneg_left (hρ_mem.1 k).2 (hn k).le
        linarith
    have hsum_zero : ∑ k, (n k * ρ_max - n k * ρ k) = 0 := by
      have hsum_le : ∑ k, (n k * ρ_max - n k * ρ k) ≤ 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm (∑ k, n k) ρ_max]
        linarith [hρ_mem.2]
      exact le_antisymm hsum_le (Finset.sum_nonneg hnonneg)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
    ext k
    have hmul : n k * ρ k = n k * ρ_max := by linarith [hall k (Finset.mem_univ k)]
    exact mul_left_cancel₀ (hn k).ne' hmul
  have hmax_mem : (fun _ : Fin K ↦ ρ_max) ∈ pruneFeasibleSet n (ρ_max * ∑ k, n k) ρ_max :=
    ⟨fun _ ↦ ⟨hρ, le_rfl⟩, by rw [← Finset.sum_mul, mul_comm]⟩
  exact ⟨hmax_mem, isMinOn_iff.mpr fun ρ hρ_mem ↦ (congrArg _ (huniq_feas ρ hρ_mem)).ge,
    fun ρ hρ_mem _ ↦ huniq_feas ρ hρ_mem⟩

/-- KKT optimality with zero quality scores: when `0 < b`, `0 < η`, `0 < κ`, `0 ≤ ρ_max`,
`∀ k, 0 < n k`, `∀ k, 0 ≤ q k`, and `0 ≤ lam`, setting
`ρStar k := if q k = 0 then ρ_max else pruneClosedForm q n b η κ ρ_max lam k`, if primal
feasibility `S ≤ ∑ k, n k * ρStar k` and complementary slackness
`lam * (∑ k, n k * ρStar k - S) = 0` hold, then `ρStar` is the unique global minimizer of
`quadPruneObj q n b η κ` over `pruneFeasibleSet n S ρ_max`. -/
theorem prune_kkt_sufficient_with_zero_scores {K : ℕ} {q n : Fin K → ℝ}
    {b η κ ρ_max S lam : ℝ} (hb : 0 < b) (hη : 0 < η) (hκ : 0 < κ) (hρ : 0 ≤ ρ_max)
    (hn : ∀ k, 0 < n k) (hq : ∀ k, 0 ≤ q k) (hlam : 0 ≤ lam)
    (hS : S ≤ ∑ k, n k * (if q k = 0 then ρ_max else pruneClosedForm q n b η κ ρ_max lam k))
    (hcomp : lam * (∑ k, n k *
        (if q k = 0 then ρ_max else pruneClosedForm q n b η κ ρ_max lam k) - S) = 0) :
    let ρStar : Fin K → ℝ :=
      fun k ↦ if q k = 0 then ρ_max else pruneClosedForm q n b η κ ρ_max lam k
    ρStar ∈ pruneFeasibleSet n S ρ_max ∧
      IsMinOn (quadPruneObj q n b η κ) (pruneFeasibleSet n S ρ_max) ρStar ∧
      ∀ ρ ∈ pruneFeasibleSet n S ρ_max,
        IsMinOn (quadPruneObj q n b η κ) (pruneFeasibleSet n S ρ_max) ρ →
        ρ = ρStar := by
  intro ρStar
  have hfeas : ρStar ∈ pruneFeasibleSet n S ρ_max := by
    refine ⟨fun k ↦ ?_, hS⟩
    dsimp only [ρStar]
    split_ifs
    · exact ⟨hρ, le_rfl⟩
    · exact pruneClosedForm_mem_Icc q n b η κ ρ_max lam k hρ
  let term : (Fin K → ℝ) → Fin K → ℝ := fun ρ k ↦
    η * q k ^ κ * (ρ k - ρStar k) ^ 2 +
      (2 * η * q k ^ κ * ρStar k - (b + lam) * n k) * (ρ k - ρStar k)
  have hterm_nonneg : ∀ ρ ∈ pruneFeasibleSet n S ρ_max, ∀ k, 0 ≤ term ρ k := by
    intro ρ hρ_mem k
    dsimp only [term]
    by_cases hqk0 : q k = 0
    · have hρStar_k : ρStar k = ρ_max := ite_eq_left_iff.mpr fun h ↦ absurd hqk0 h
      have hrpow0 : q k ^ κ = 0 := by rw [hqk0, Real.zero_rpow hκ.ne']
      rw [hrpow0, hρStar_k]
      have hid : η * 0 * (ρ k - ρ_max) ^ 2 +
          (2 * η * 0 * ρ_max - (b + lam) * n k) * (ρ k - ρ_max) =
          (b + lam) * n k * (ρ_max - ρ k) := by ring
      rw [hid]
      have hbl : 0 ≤ b + lam := (add_pos_of_pos_of_nonneg hb hlam).le
      exact mul_nonneg (mul_nonneg hbl (hn k).le) (sub_nonneg.mpr (hρ_mem.1 k).2)
    · have hqk_pos : 0 < q k := lt_of_le_of_ne (hq k) (Ne.symm hqk0)
      have hden : 0 < 2 * η * q k ^ κ :=
        mul_pos (mul_pos zero_lt_two hη) (Real.rpow_pos_of_pos hqk_pos κ)
      set r : ℝ := (b + lam) * n k / (2 * η * q k ^ κ)
      have hr_nonneg : 0 ≤ r := by
        have hnk : 0 < n k := hn k
        have hbl : 0 < b + lam := add_pos_of_pos_of_nonneg hb hlam
        positivity
      have hρStar_k : ρStar k = min ρ_max r := by
        have hif : ρStar k = pruneClosedForm q n b η κ ρ_max lam k :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hqk0
        rw [hif, pruneClosedForm_def]
        exact max_eq_right (le_min hρ hr_nonneg)
      have hid : (2 * η * q k ^ κ * ρStar k - (b + lam) * n k) * (ρ k - ρStar k) =
          (2 * η * q k ^ κ) * ((min ρ_max r - r) * (ρ k - min ρ_max r)) := by
        have hr : (b + lam) * n k = (2 * η * q k ^ κ) * r := (mul_div_cancel₀ _ hden.ne').symm
        rw [hr, hρStar_k]
        ring
      rw [hid]
      have hquad : 0 ≤ η * q k ^ κ * (ρ k - ρStar k) ^ 2 := by
        have hqpow : 0 < q k ^ κ := Real.rpow_pos_of_pos hqk_pos κ
        positivity
      exact add_nonneg hquad
        (mul_nonneg hden.le (coord_kkt_prod_nonneg_of_nonneg (hρ_mem.1 k).2))
  have hterm_pos : ∀ ρ ∈ pruneFeasibleSet n S ρ_max, ∀ k, ρ k ≠ ρStar k → 0 < term ρ k := by
    intro ρ hρ_mem k hne_k
    dsimp only [term]
    by_cases hqk0 : q k = 0
    · have hρStar_k : ρStar k = ρ_max := ite_eq_left_iff.mpr fun h ↦ absurd hqk0 h
      have hrpow0 : q k ^ κ = 0 := by rw [hqk0, Real.zero_rpow hκ.ne']
      rw [hrpow0, hρStar_k]
      have hid : η * 0 * (ρ k - ρ_max) ^ 2 +
          (2 * η * 0 * ρ_max - (b + lam) * n k) * (ρ k - ρ_max) =
          (b + lam) * n k * (ρ_max - ρ k) := by ring
      rw [hid]
      have hlt_rho : ρ k < ρ_max := lt_of_le_of_ne (hρ_mem.1 k).2 (hρStar_k ▸ hne_k)
      have hbl : 0 < b + lam := add_pos_of_pos_of_nonneg hb hlam
      have hnk : 0 < n k := hn k
      have hdiff : 0 < ρ_max - ρ k := sub_pos.mpr hlt_rho
      positivity
    · have hqk_pos : 0 < q k := lt_of_le_of_ne (hq k) (Ne.symm hqk0)
      have hden : 0 < 2 * η * q k ^ κ :=
        mul_pos (mul_pos zero_lt_two hη) (Real.rpow_pos_of_pos hqk_pos κ)
      set r : ℝ := (b + lam) * n k / (2 * η * q k ^ κ)
      have hr_nonneg : 0 ≤ r := by
        have hnk : 0 < n k := hn k
        have hbl : 0 < b + lam := add_pos_of_pos_of_nonneg hb hlam
        positivity
      have hρStar_k : ρStar k = min ρ_max r := by
        have hif : ρStar k = pruneClosedForm q n b η κ ρ_max lam k :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hqk0
        rw [hif, pruneClosedForm_def]
        exact max_eq_right (le_min hρ hr_nonneg)
      have hid : (2 * η * q k ^ κ * ρStar k - (b + lam) * n k) * (ρ k - ρStar k) =
          (2 * η * q k ^ κ) * ((min ρ_max r - r) * (ρ k - min ρ_max r)) := by
        have hr : (b + lam) * n k = (2 * η * q k ^ κ) * r := (mul_div_cancel₀ _ hden.ne').symm
        rw [hr, hρStar_k]
        ring
      rw [hid]
      have hdiff_ne : ρ k - ρStar k ≠ 0 := sub_ne_zero.mpr hne_k
      have hqpow : 0 < q k ^ κ := Real.rpow_pos_of_pos hqk_pos κ
      have hquad : 0 < η * q k ^ κ * (ρ k - ρStar k) ^ 2 := by positivity
      have hlin : 0 ≤ (2 * η * q k ^ κ) * ((min ρ_max r - r) * (ρ k - min ρ_max r)) :=
        mul_nonneg hden.le (coord_kkt_prod_nonneg_of_nonneg (hρ_mem.1 k).2)
      linarith
  have hgap : ∀ ρ ∈ pruneFeasibleSet n S ρ_max,
      ∑ k, term ρ k ≤ quadPruneObj q n b η κ ρ - quadPruneObj q n b η κ ρStar := by
    intro ρ hρ_mem
    have hsum_id : ∑ k, term ρ k =
        (quadPruneObj q n b η κ ρ - lam * (∑ k, n k * ρ k - S)) -
          (quadPruneObj q n b η κ ρStar - lam * (∑ k, n k * ρStar k - S)) := by
      have hrearr :
          (quadPruneObj q n b η κ ρ - lam * (∑ k, n k * ρ k - S)) -
            (quadPruneObj q n b η κ ρStar - lam * (∑ k, n k * ρStar k - S)) =
          (quadPruneObj q n b η κ ρ - quadPruneObj q n b η κ ρStar) -
            (lam * (∑ k, n k * ρ k - S) - lam * (∑ k, n k * ρStar k - S)) := by ring
      have hS_eq : lam * (∑ k, n k * ρ k - S) - lam * (∑ k, n k * ρStar k - S) =
          ∑ k, lam * n k * (ρ k - ρStar k) := by
        rw [← mul_sub, show (∑ k, n k * ρ k - S) - (∑ k, n k * ρStar k - S) =
            ∑ k, n k * (ρ k - ρStar k) by
          rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hrearr, hS_eq]
      simp only [term, quadPruneObj_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_id, hcomp, sub_zero]
    have hlam_nonneg : 0 ≤ lam * (∑ k, n k * ρ k - S) :=
      mul_nonneg hlam (sub_nonneg.mpr hρ_mem.2)
    linarith
  refine ⟨hfeas, isMinOn_iff.mpr fun ρ hρ_mem ↦ ?_, fun ρ hρ_mem hmin_ρ ↦ ?_⟩
  · have hsum_nonneg : 0 ≤ ∑ k, term ρ k := Finset.sum_nonneg fun k _ ↦ hterm_nonneg ρ hρ_mem k
    linarith [hgap ρ hρ_mem]
  · have hle : quadPruneObj q n b η κ ρ ≤ quadPruneObj q n b η κ ρStar := hmin_ρ hfeas
    have hsum_zero : ∑ k, term ρ k = 0 :=
      le_antisymm (by linarith [hgap ρ hρ_mem])
        (Finset.sum_nonneg fun k _ ↦ hterm_nonneg ρ hρ_mem k)
    have hall :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nonneg ρ hρ_mem k).mp hsum_zero
    ext k
    by_contra hne_k
    exact (hterm_pos ρ hρ_mem k hne_k).ne' (hall k (Finset.mem_univ k))

/-- Antitonicity of the scalar closed-form pruning formula
`qVal ↦ max 0 (min ρ_max ((b + lam) * nVal / (2 * η * qVal ^ κ)))` on `(0, ∞)` when `0 ≤ κ`,
`0 ≤ b + lam`, `0 ≤ nVal`, and `0 ≤ η`. -/
theorem pruneClosedForm_score_antitoneOn {b η κ ρ_max lam nVal : ℝ}
    (hκ : 0 ≤ κ) (hbl : 0 ≤ b + lam) (hn : 0 ≤ nVal) (hη : 0 ≤ η) :
    AntitoneOn (fun qVal : ℝ ↦ max 0 (min ρ_max ((b + lam) * nVal / (2 * η * qVal ^ κ))))
      (Set.Ioi 0) := by
  intro q₁ hq₁ q₂ _ hle
  refine max_le_max_left 0 (min_le_min_left ρ_max ?_)
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · simp
  · have hpow_pos : 0 < 2 * η * q₁ ^ κ :=
      mul_pos (mul_pos zero_lt_two hη_pos) (Real.rpow_pos_of_pos hq₁ κ)
    have hpow_le : 2 * η * q₁ ^ κ ≤ 2 * η * q₂ ^ κ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_of_lt hq₁) hle hκ)
        (mul_pos zero_lt_two hη_pos).le
    exact div_le_div_of_nonneg_left (mul_nonneg hbl hn) hpow_pos hpow_le

/-- Strict decrease of the scalar closed-form pruning formula on `(0, ∞)` whenever the larger
score `q₂` stays below the upper clip `ρ_max`. -/
theorem pruneClosedForm_score_strictAnti {b η κ ρ_max lam nVal q₁ q₂ : ℝ}
    (hκ : 0 < κ) (hbl : 0 < b + lam) (hn : 0 < nVal) (hη : 0 < η)
    (hq₁ : 0 < q₁) (hq : q₁ < q₂)
    (hlt_rho : max 0 (min ρ_max ((b + lam) * nVal / (2 * η * q₂ ^ κ))) < ρ_max) :
    max 0 (min ρ_max ((b + lam) * nVal / (2 * η * q₂ ^ κ))) <
      max 0 (min ρ_max ((b + lam) * nVal / (2 * η * q₁ ^ κ))) := by
  have hρ_pos : 0 < ρ_max := (le_max_left _ _).trans_lt hlt_rho
  have hq₂ : 0 < q₂ := lt_trans hq₁ hq
  have hden₁ : 0 < 2 * η * q₁ ^ κ :=
    mul_pos (mul_pos zero_lt_two hη) (Real.rpow_pos_of_pos hq₁ κ)
  have hden₂ : 0 < 2 * η * q₂ ^ κ :=
    mul_pos (mul_pos zero_lt_two hη) (Real.rpow_pos_of_pos hq₂ κ)
  have hden_lt : 2 * η * q₁ ^ κ < 2 * η * q₂ ^ κ :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hq₁.le hq hκ) (mul_pos zero_lt_two hη)
  have hr_lt : (b + lam) * nVal / (2 * η * q₂ ^ κ) <
      (b + lam) * nVal / (2 * η * q₁ ^ κ) :=
    div_lt_div_of_pos_left (mul_pos hbl hn) hden₁ hden_lt
  have hr₂_pos : 0 < (b + lam) * nVal / (2 * η * q₂ ^ κ) := by positivity
  have hr₂_lt_rho : (b + lam) * nVal / (2 * η * q₂ ^ κ) < ρ_max := by
    by_contra hge
    push Not at hge
    rw [min_eq_left hge, max_eq_right hρ_pos.le] at hlt_rho
    exact lt_irrefl _ hlt_rho
  have hEq₂ : max 0 (min ρ_max ((b + lam) * nVal / (2 * η * q₂ ^ κ))) =
      (b + lam) * nVal / (2 * η * q₂ ^ κ) := by
    rw [min_eq_right hr₂_lt_rho.le, max_eq_right hr₂_pos.le]
  rw [hEq₂]
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  exact lt_min hr₂_lt_rho hr_lt

/-- Strict antitonicity of the scalar closed-form pruning formula on the interior region
`{qVal : ℝ | 0 < qVal ∧ max 0 (min ρ_max ((b + lam) * nVal / (2 * η * qVal ^ κ))) < ρ_max}`. -/
theorem pruneClosedForm_score_strictAntiOn {b η κ ρ_max lam nVal : ℝ}
    (hκ : 0 < κ) (hbl : 0 < b + lam) (hn : 0 < nVal) (hη : 0 < η) :
    StrictAntiOn (fun qVal : ℝ ↦ max 0 (min ρ_max ((b + lam) * nVal / (2 * η * qVal ^ κ))))
      {qVal : ℝ | 0 < qVal ∧ max 0 (min ρ_max ((b + lam) * nVal / (2 * η * qVal ^ κ))) < ρ_max} :=
  fun _ hq₁ _ hq₂ hlt ↦ pruneClosedForm_score_strictAnti hκ hbl hn hη hq₁.1 hlt hq₂.2

/-- Strict coordinatewise decrease of `pruneClosedForm` in the layer quality score `q k`
across interior coordinates `{i | 0 < pruneClosedForm q n b η κ ρ_max lam i ∧
pruneClosedForm q n b η κ ρ_max lam i < ρ_max}` with equal layer sizes `n j = n k`. -/
theorem pruneClosedForm_strictAntiOn_interior {K : ℕ} {q n : Fin K → ℝ}
    {b η κ ρ_max lam : ℝ} (hκ : 0 < κ) (hbl : 0 < b + lam) (hη : 0 < η) (hq : ∀ i, 0 ≤ q i)
    {j k : Fin K}
    (hj : j ∈ {i | 0 < pruneClosedForm q n b η κ ρ_max lam i ∧
      pruneClosedForm q n b η κ ρ_max lam i < ρ_max})
    (hk : k ∈ {i | 0 < pruneClosedForm q n b η κ ρ_max lam i ∧
      pruneClosedForm q n b η κ ρ_max lam i < ρ_max})
    (hn : n j = n k) (hqjk : q j < q k) :
    pruneClosedForm q n b η κ ρ_max lam k < pruneClosedForm q n b η κ ρ_max lam j := by
  have hqj_pos : 0 < q j := by
    refine lt_of_le_of_ne (hq j) ?_
    intro h0
    have hzero : pruneClosedForm q n b η κ ρ_max lam j = 0 := by
      simp [pruneClosedForm, ← h0, Real.zero_rpow hκ.ne']
    linarith [hj.1]
  have hqk_pos : 0 < q k := lt_trans hqj_pos hqjk
  have hj_eq : (b + lam) * n j / (2 * η * q j ^ κ) =
      pruneClosedForm q n b η κ ρ_max lam j :=
    eq_div_of_pruneClosedForm_mem_Ioo hj
  have hk_eq : (b + lam) * n k / (2 * η * q k ^ κ) =
      pruneClosedForm q n b η κ ρ_max lam k :=
    eq_div_of_pruneClosedForm_mem_Ioo hk
  have hden_j : 0 < 2 * η * q j ^ κ :=
    mul_pos (mul_pos zero_lt_two hη) (Real.rpow_pos_of_pos hqj_pos κ)
  have hnj_pos : 0 < n j := by
    have hdiv_pos : 0 < (b + lam) * n j / (2 * η * q j ^ κ) := hj_eq ▸ hj.1
    rw [lt_div_iff₀ hden_j, zero_mul] at hdiv_pos
    exact pos_of_mul_pos_right hdiv_pos hbl.le
  have hnumk_pos : 0 < (b + lam) * n k := mul_pos hbl (hn ▸ hnj_pos)
  have hden_lt : 2 * η * q j ^ κ < 2 * η * q k ^ κ :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hqj_pos.le hqjk hκ) (mul_pos zero_lt_two hη)
  rw [← hk_eq, ← hj_eq, hn]
  exact div_lt_div_of_pos_left hnumk_pos hden_j hden_lt

/-- Non-degenerate 2-layer joint-hypothesis witness verifying `strongConvexOn_pruneObj_euclidean`,
`prune_closed_form_theorem`, `prune_strong_duality`, and `pruneClosedForm_strictAntiOn_interior`
simultaneously on the normalized score simplex `q = ![3 / 5, 2 / 5]` (`∑ k, q k = 1`),
`n = ![10, 10]`, `b = 1`, `η = 25`, `κ = 1`, `ρ_max = 4 / 5`, `S = 10`, `lamStar = 1 / 5`, and
`ρStar = ![2 / 5, 3 / 5]`. -/
theorem fin2_pruning_witness :
    let q : Fin 2 → ℝ := ![3 / 5, 2 / 5]
    let n : Fin 2 → ℝ := ![10, 10]
    let b : ℝ := 1; let η : ℝ := 25; let κ : ℝ := 1; let ρ_max : ℝ := 4 / 5
    let S : ℝ := 10; let lamStar : ℝ := 1 / 5; let ρStar : Fin 2 → ℝ := ![2 / 5, 3 / 5]
    (∑ k, q k = 1) ∧
      StrongConvexOn {ρ : EuclideanSpace ℝ (Fin 2) | ∀ k, ρ k ∈ Set.Icc 0 ρ_max}
        (2 * η * Finset.univ.inf' Finset.univ_nonempty (fun k ↦ q k ^ κ))
        (fun ρ ↦ quadPruneObj q n b η κ ρ) ∧
      pruneClosedForm q n b η κ ρ_max lamStar = ρStar ∧
      ρStar ∈ pruneFeasibleSet n S ρ_max ∧
      IsMinOn (quadPruneObj q n b η κ) (pruneFeasibleSet n S ρ_max) ρStar ∧
      IsGreatest
        {d : ℝ | ∃ lam : ℝ, 0 ≤ lam ∧
          ∀ ρ : Fin 2 → ℝ, (∀ k, ρ k ∈ Set.Icc 0 ρ_max) →
            d ≤ pruneLagrangian q n b η κ S (fun x ↦ x ^ 2) ρ lam}
        (quadPruneObj q n b η κ ρStar) ∧
      (∑ k, n k * ρStar k = S ∧ S < ρ_max * ∑ k, n k) ∧
      (0 < ρStar 0 ∧ ρStar 0 < ρStar 1 ∧ ρStar 1 < ρ_max) := by
  intro q n b η κ ρ_max S lamStar ρStar
  have hq_sum : ∑ k, q k = 1 := by simp [Fin.sum_univ_two, q]; norm_num
  have hq_nonneg : ∀ k, 0 ≤ q k := fun k ↦ by fin_cases k <;> norm_num [q]
  have hq : ∀ k, 0 < q k ^ κ := fun k ↦ by fin_cases k <;> norm_num [q, κ]
  have hn : ∀ k, 0 < n k := fun k ↦ by fin_cases k <;> norm_num [n]
  have hρ_pos : 0 < ρ_max := by norm_num [ρ_max]
  have hS : S < ρ_max * ∑ k, n k := by simp [Fin.sum_univ_two, n, S, ρ_max]; norm_num
  have hcf : pruneClosedForm q n b η κ ρ_max lamStar = ρStar := by
    ext k; fin_cases k <;> norm_num [pruneClosedForm_def, q, n, b, η, κ, ρ_max, lamStar, ρStar]
  have hsum : ∑ k, n k * ρStar k = S := by simp [Fin.sum_univ_two, n, ρStar, S]; norm_num
  have hsc := strongConvexOn_pruneObj_euclidean (n := n) (b := b) (κ := κ)
    (strongConvexOn_sq_Icc ρ_max) (by norm_num : (0 : ℝ) < 2) (by norm_num : 0 < η)
    (by decide) hq
  have hkkt := prune_kkt_sufficient (S := S) (lam := lamStar) (by norm_num : 0 < b)
    (by norm_num : 0 < η) hρ_pos.le hn hq (by norm_num [lamStar]) (by rw [hcf, hsum])
    (by rw [hcf, hsum, sub_self, mul_zero])
  obtain ⟨_, h₁, huniq⟩ :=
    prune_closed_form_theorem (by norm_num : 0 < b) (by norm_num : 0 < η) hρ_pos hn hq hS
  have hlam_eq := (huniq lamStar ⟨by norm_num [lamStar], by rw [hcf, hsum],
    by rw [hcf, hsum, sub_self, mul_zero], hkkt.1, hkkt.2.1, hkkt.2.2,
    fun _ ↦ by rw [hcf, hsum], fun h0 ↦ by norm_num [lamStar] at h0⟩).symm
  obtain ⟨_, _, hfeas₂, hmin₂, hgreat₂⟩ :=
    prune_strong_duality (by norm_num : 0 < b) (by norm_num : 0 < η) hρ_pos hn hq hS
  have hfeasStar := hcf ▸ hlam_eq ▸ h₁.2.2.2.1
  have hminStar := hcf ▸ hlam_eq ▸ h₁.2.2.2.2.1
  have hval_eq : _ = quadPruneObj q n b η κ ρStar := le_antisymm (hmin₂ hfeasStar) (hminStar hfeas₂)
  have hanti := pruneClosedForm_strictAntiOn_interior (b := b) (lam := lamStar) (j := 1) (k := 0)
    (by norm_num : 0 < κ) (by norm_num [b, lamStar]) (by norm_num : 0 < η) hq_nonneg
    (by rw [hcf]; norm_num [ρStar, ρ_max]) (by rw [hcf]; norm_num [ρStar, ρ_max]) (by norm_num [n])
    (by norm_num [q])
  exact ⟨hq_sum, hsc, hcf, hfeasStar, hminStar, hval_eq ▸ hgreat₂, ⟨hsum, hS⟩,
    ⟨by norm_num [ρStar], hcf ▸ hanti, by norm_num [ρStar, ρ_max]⟩⟩

end ClosedFormAndKKT

end Papers.arxiv_2603_00910
