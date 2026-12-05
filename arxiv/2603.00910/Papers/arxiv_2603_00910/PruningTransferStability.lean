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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2603_00910.LayerPruning
public import Papers.arxiv_2603_00910.TransferStability
public import TauCeti.Analysis.Convex.Strong

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2603_00910.CapacityAllocation

/-!
# Pruning Transfer Stability and Benchmarks

Formalization in Lean with standard Lean axioms of Appendix C (`\label{sec:transfer}`, lines
1591–1784 of `camera_ready.tex`) for the quadratic layer-pruning transfer stability bounds
(Theorem 4) and two-layer transfer benchmarks of:

* Theophilus Amaefuna, Hitesh Vaidya, Anshuman Chhabra, Ankur Mali,
  *Curvature-Weighted Capacity Allocation: A Minimum Description Length Framework for
  Layer-Adaptive Large Language Model Optimization*, arXiv:2603.00910 (v3).

## Main declarations

* `pruneEuclideanBox` (`_def`, `mem_pruneEuclideanBox_iff`),
  `pruneEuclideanFeasibleSet_subset_pruneEuclideanBox`: Euclidean hypercube $[0, \rho_{\max}]^K$
  and inclusion of the sparsity-constrained pruning polytope.
* `gradQuadPruneObj` (`_def`, `_apply`), `hasGradientAt_quadPruneObj`: Euclidean gradient of
  `quadPruneObj`.
* `quadPruneObj_strongConvexModulus_pos`, `strongConvexOn_quadPruneObj_box`,
  `strongConvexOn_quadPruneObj_feasible`, `lipschitzOn_grad_quadPruneObj`,
  `lipschitzOnWith_grad_quadPruneObj`, `score_grad_lipschitz_quadPruneObj_of_pos`,
  `score_grad_lipschitz_quadPruneObj_of_nonneg`, `score_grad_lipschitz_quadPruneObj`: regularity
  ($\sigma = 2 \eta q_{\min}^\kappa$, $L_x = 2 \eta$,
  $L_{xq} = 2 \eta \kappa \rho_{\max} \max\{1, q_{\min}^{\kappa - 1}\}$ for $\kappa \ge 0$ and
  $\rho_{\max} \ge 0$) for quadratic layer pruning.
* `prune_transfer_regret_sharp_le`, `prune_transfer_regret_sharp_le_of_one_le`,
  `prune_transfer_regret_le`, `prune_transfer_regret_closedForm_le`,
  `prune_transfer_regret_simplex_le`: sharp $L_{xq}^2 / (2\sigma)$, closed-form, and
  lower-bounded score-simplex $\Delta_K(q_{\min})$ transfer regret bounds for quadratic pruning.
* `fin2_alloc_boundary_transfer_benchmark`, `fin2_prune_boundary_transfer_benchmark`,
  `fin2_sub_unit_transfer_benchmark`: two-layer boundary and sub-unit ($0 < \beta, \kappa < 1$,
  $\rho_{\max} < 1$) transfer benchmarks over `scoreSimplex`.

## Source correspondence (`camera_ready.tex`)

* Appendix C: `gradQuadPruneObj`, `hasGradientAt_quadPruneObj`,
  `strongConvexOn_quadPruneObj_box`, `strongConvexOn_quadPruneObj_feasible`,
  `lipschitzOn_grad_quadPruneObj`, `lipschitzOnWith_grad_quadPruneObj`,
  `score_grad_lipschitz_quadPruneObj_of_pos`, `score_grad_lipschitz_quadPruneObj_of_nonneg`,
  `score_grad_lipschitz_quadPruneObj`.
* Appendix C (`\label{thm:transfer}`, Theorem 4):
  `prune_transfer_regret_sharp_le`, `prune_transfer_regret_sharp_le_of_one_le`,
  `prune_transfer_regret_le`, `prune_transfer_regret_closedForm_le`,
  `prune_transfer_regret_simplex_le`.
* Appendix C (Boundary validity and $0 < \beta, \kappa < 1$ regularity regime):
  `fin2_alloc_boundary_transfer_benchmark`, `fin2_prune_boundary_transfer_benchmark`,
  `fin2_sub_unit_transfer_benchmark`.

## Formalization notes

* In `camera_ready.tex` (v3, Appendix C, lines 1663–1686), the pruning
  score-gradient Lipschitz constant is stated as $L_{xq}^{\mathrm{prune}} \le 2 \eta \kappa
  \rho_{\max} \max_{t \in [q_{\min}, 1]} t^{\kappa - 1}$ and Theorem 4
  proves the sharp $L_{xq}^2 / (2\sigma)$ transfer regret bound directly from strong convexity and
  variational optimality across interior and boundary solutions. Accordingly,
  `prune_transfer_regret_sharp_le`, `prune_transfer_regret_le`,
  `prune_transfer_regret_closedForm_le`, and `prune_transfer_regret_simplex_le` state this sharp
  bound for all $\kappa \ge 0$ and $\rho_{\max} \ge 0$ (vanishing at $\kappa = 0$ where
  $q_k^0 = 1$ makes the gradient independent of $q$).
-/

public section

open Filter Set
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2603_00910

section PruningTransferStability

/-- Euclidean hypercube `{ρ : EuclideanSpace ℝ (Fin K) | ∀ k, ρ k ∈ Set.Icc 0 ρ_max}` of
layer pruning ratios capped at `ρ_max`. -/
@[expose] def pruneEuclideanBox (K : ℕ) (ρ_max : ℝ) : Set (EuclideanSpace ℝ (Fin K)) :=
  {ρ | ∀ k, ρ k ∈ Set.Icc 0 ρ_max}

theorem pruneEuclideanBox_def (K : ℕ) (ρ_max : ℝ) :
    pruneEuclideanBox K ρ_max =
      {ρ : EuclideanSpace ℝ (Fin K) | ∀ k, ρ k ∈ Set.Icc 0 ρ_max} := rfl

@[grind =]
theorem mem_pruneEuclideanBox_iff {K : ℕ} {ρ_max : ℝ} {ρ : EuclideanSpace ℝ (Fin K)} :
    ρ ∈ pruneEuclideanBox K ρ_max ↔ ∀ k, ρ k ∈ Set.Icc 0 ρ_max := Iff.rfl

theorem pruneEuclideanFeasibleSet_subset_pruneEuclideanBox {K : ℕ} (n : Fin K → ℝ)
    (S ρ_max : ℝ) :
    pruneEuclideanFeasibleSet n S ρ_max ⊆ pruneEuclideanBox K ρ_max := fun _ hρ ↦ hρ.1

/-- Euclidean gradient of `quadPruneObj q n b η κ`: coordinate `k` is
$-b n_k + 2 \eta q_k^\kappa \rho_k$. -/
@[expose] noncomputable def gradQuadPruneObj {K : ℕ} (q n : Fin K → ℝ) (b η κ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k ↦ -b * n k + 2 * η * q k ^ κ * ρ k

theorem gradQuadPruneObj_def {K : ℕ} (q n : Fin K → ℝ) (b η κ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin K)) :
    gradQuadPruneObj q n b η κ ρ =
      WithLp.toLp 2 fun k ↦ -b * n k + 2 * η * q k ^ κ * ρ k := rfl

@[grind =]
theorem gradQuadPruneObj_apply {K : ℕ} (q n : Fin K → ℝ) (b η κ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    gradQuadPruneObj q n b η κ ρ k = -b * n k + 2 * η * q k ^ κ * ρ k := rfl

/-- `gradQuadPruneObj q n b η κ ρ₀` is the gradient of `quadPruneObj q n b η κ` at every
`ρ₀ : EuclideanSpace ℝ (Fin K)`. -/
theorem hasGradientAt_quadPruneObj {K : ℕ} (q n : Fin K → ℝ) (b η κ : ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin K)) :
    HasGradientAt (fun ρ : EuclideanSpace ℝ (Fin K) ↦ quadPruneObj q n b η κ ρ)
      (gradQuadPruneObj q n b η κ ρ₀) ρ₀ := by
  have hfun : (fun ρ : EuclideanSpace ℝ (Fin K) ↦ quadPruneObj q n b η κ ρ) =
      fun ρ ↦ ∑ k, (b * n k * (1 - ρ k) + η * q k ^ κ * ρ k ^ 2) := by
    ext ρ
    exact quadPruneObj_apply q n b η κ ρ
  rw [hfun, gradQuadPruneObj_def]
  refine hasGradientAt_sum_comp_coord
    (f := fun k t ↦ b * n k * (1 - t) + η * q k ^ κ * t ^ 2) fun k ↦ ?_
  have h1 : HasDerivAt (fun t : ℝ ↦ b * n k * (1 - t)) (-b * n k) (ρ₀ k) := by
    simpa using ((hasDerivAt_id (ρ₀ k)).const_sub 1).const_mul (b * n k)
  have h2 : HasDerivAt (fun t : ℝ ↦ η * q k ^ κ * t ^ 2)
      (2 * η * q k ^ κ * ρ₀ k) (ρ₀ k) := by
    convert (hasDerivAt_pow 2 (ρ₀ k)).const_mul (η * q k ^ κ) using 1
    ring
  exact h1.add h2

/-- Positivity of the strong convexity modulus `2 * η * q_min ^ κ` for `quadPruneObj`. -/
theorem quadPruneObj_strongConvexModulus_pos {η κ q_min : ℝ}
    (hq_min : 0 < q_min) (hη : 0 < η) :
    0 < 2 * η * q_min ^ κ := by
  have hpow : 0 < q_min ^ κ := Real.rpow_pos_of_pos hq_min κ
  positivity

private lemma strongConvexOn_pruneCoord {w₀ w₁ ρ_max : ℝ} (hw₁ : 0 ≤ w₁) :
    StrongConvexOn (Set.Icc (0 : ℝ) ρ_max) (2 * w₁)
      (fun x : ℝ ↦ w₀ * (1 - x) + w₁ * x ^ 2) := by
  refine ⟨convex_Icc 0 ρ_max, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsq := (strongConvexOn_sq_Icc ρ_max).2 hx hy ha hb hab
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at hsq ⊢
  have hmul := mul_le_mul_of_nonneg_left hsq hw₁
  have hlin : w₀ * (1 - (a * x + b * y)) = a * (w₀ * (1 - x)) + b * (w₀ * (1 - y)) := by
    calc
      w₀ * (1 - (a * x + b * y))
          = w₀ * ((a + b) - (a * x + b * y)) := by rw [hab]
      _ = a * (w₀ * (1 - x)) + b * (w₀ * (1 - y)) := by ring
  have hmod : a * b * (2 * w₁ / 2 * (x - y) ^ 2) =
      w₁ * (a * b * (2 / 2 * (x - y) ^ 2)) := by
    ring
  linarith

/-- Strong convexity of `quadPruneObj q n b η κ` on `pruneEuclideanBox K ρ_max` with modulus
`σ = 2 * η * q_min ^ κ` for all `0 ≤ κ`. -/
theorem strongConvexOn_quadPruneObj_box {K : ℕ} {q n : Fin K → ℝ}
    {b η κ ρ_max q_min : ℝ}
    (hq_min : 0 < q_min) (hκ : 0 ≤ κ) (hη : 0 < η) (hq : ∀ k, q k ∈ Set.Icc q_min 1) :
    StrongConvexOn (pruneEuclideanBox K ρ_max) (2 * η * q_min ^ κ)
      (fun ρ : EuclideanSpace ℝ (Fin K) ↦ quadPruneObj q n b η κ ρ) := by
  have hfun : (fun ρ : EuclideanSpace ℝ (Fin K) ↦ quadPruneObj q n b η κ ρ) =
      fun ρ ↦ ∑ k, (b * n k * (1 - ρ k) + η * q k ^ κ * ρ k ^ 2) := by
    ext ρ
    exact quadPruneObj_apply q n b η κ ρ
  rw [hfun, pruneEuclideanBox_def]
  refine strongConvexOn_euclidean_sum_of_coord (convex_Icc 0 ρ_max)
    (f := fun k t ↦ b * n k * (1 - t) + η * q k ^ κ * t ^ 2) fun k ↦ ?_
  have hqk_pos : 0 < q k := hq_min.trans_le (hq k).1
  have hw₁ : 0 ≤ η * q k ^ κ := mul_nonneg hη.le (Real.rpow_pos_of_pos hqk_pos κ).le
  have hcoord := strongConvexOn_pruneCoord (w₀ := b * n k) (ρ_max := ρ_max) hw₁
  have hpow_le : q_min ^ κ ≤ q k ^ κ := Real.rpow_le_rpow hq_min.le (hq k).1 hκ
  have hmod_le : 2 * η * q_min ^ κ ≤ 2 * (η * q k ^ κ) := by
    linarith [mul_le_mul_of_nonneg_left hpow_le hη.le]
  exact hcoord.mono hmod_le

/-- Strong convexity of `quadPruneObj q n b η κ` on `pruneEuclideanFeasibleSet n S ρ_max` with
modulus `σ = 2 * η * q_min ^ κ` for all `0 ≤ κ`. -/
theorem strongConvexOn_quadPruneObj_feasible {K : ℕ} {q n : Fin K → ℝ}
    {b η κ S ρ_max q_min : ℝ}
    (hq_min : 0 < q_min) (hκ : 0 ≤ κ) (hη : 0 < η) (hq : ∀ k, q k ∈ Set.Icc q_min 1) :
    StrongConvexOn (pruneEuclideanFeasibleSet n S ρ_max) (2 * η * q_min ^ κ)
      (fun ρ : EuclideanSpace ℝ (Fin K) ↦ quadPruneObj q n b η κ ρ) :=
  ⟨convex_pruneEuclideanFeasibleSet n S ρ_max, fun _ hx _ hy _ _ ha hb hab ↦
    (strongConvexOn_quadPruneObj_box (ρ_max := ρ_max) hq_min hκ hη hq).2
      (pruneEuclideanFeasibleSet_subset_pruneEuclideanBox n S ρ_max hx)
      (pruneEuclideanFeasibleSet_subset_pruneEuclideanBox n S ρ_max hy) ha hb hab⟩

/-- Global gradient Lipschitz bound (`L_x = 2 * η`) for `gradQuadPruneObj q n b η κ` on
`EuclideanSpace ℝ (Fin K)` for all `0 ≤ κ`. -/
theorem lipschitzOn_grad_quadPruneObj {K : ℕ} {q n : Fin K → ℝ} {b η κ q_min : ℝ}
    (hq_min : 0 < q_min) (hκ : 0 ≤ κ) (hη : 0 < η) (hq : ∀ k, q k ∈ Set.Icc q_min 1)
    (ρ₁ ρ₂ : EuclideanSpace ℝ (Fin K)) :
    ‖gradQuadPruneObj q n b η κ ρ₁ - gradQuadPruneObj q n b η κ ρ₂‖ ≤ (2 * η) * ‖ρ₁ - ρ₂‖ := by
  refine euclidean_norm_sub_le_mul_of_coord (by positivity) fun k ↦ ?_
  simp only [gradQuadPruneObj_apply]
  have hdiff : (-b * n k + 2 * η * q k ^ κ * ρ₁ k) - (-b * n k + 2 * η * q k ^ κ * ρ₂ k) =
      (2 * η * q k ^ κ) * (ρ₁ k - ρ₂ k) := by
    ring
  have hqk_pos : 0 < q k := hq_min.trans_le (hq k).1
  have hpow_le : q k ^ κ ≤ 1 := Real.rpow_le_one hqk_pos.le (hq k).2 hκ
  have hcoeff_nonneg : 0 ≤ 2 * η * q k ^ κ := by positivity
  have hcoeff_le : 2 * η * q k ^ κ ≤ 2 * η := by
    calc
      2 * η * q k ^ κ ≤ 2 * η * 1 := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = 2 * η := mul_one _
  rw [hdiff, abs_mul, abs_of_nonneg hcoeff_nonneg]
  exact mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg _)

/-- `LipschitzOnWith` formulation of `lipschitzOn_grad_quadPruneObj` on
`pruneEuclideanBox K ρ_max`. -/
theorem lipschitzOnWith_grad_quadPruneObj {K : ℕ} {q n : Fin K → ℝ}
    {b η κ ρ_max q_min : ℝ}
    (hq_min : 0 < q_min) (hκ : 0 ≤ κ) (hη : 0 < η) (hq : ∀ k, q k ∈ Set.Icc q_min 1) :
    LipschitzOnWith (2 * η).toNNReal (gradQuadPruneObj q n b η κ)
      (pruneEuclideanBox K ρ_max) := by
  refine LipschitzOnWith.of_dist_le_mul fun ρ₁ _ ρ₂ _ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal (2 * η) (by positivity)]
  exact lipschitzOn_grad_quadPruneObj hq_min hκ hη hq ρ₁ ρ₂

/-- Score-gradient Lipschitz bound (`L_xq = 2 * η * κ * ρ_max * max 1 (q_min ^ (κ - 1))`) for
`gradQuadPruneObj` over `scoreBox K q_min` for arbitrary `0 < κ`, `0 ≤ ρ_max`, and
`ρ k ∈ Set.Icc 0 ρ_max`. -/
theorem score_grad_lipschitz_quadPruneObj_of_pos {K : ℕ} {n : Fin K → ℝ}
    {b η κ ρ_max q_min : ℝ}
    (hq_min : 0 < q_min) (hκ : 0 < κ) (hη : 0 < η) (hρ_max : 0 ≤ ρ_max)
    {ρ : EuclideanSpace ℝ (Fin K)} (hρ : ∀ k, ρ k ∈ Set.Icc 0 ρ_max)
    {qA qB : EuclideanSpace ℝ (Fin K)} (hqA : qA ∈ scoreBox K q_min)
    (hqB : qB ∈ scoreBox K q_min) :
    ‖gradQuadPruneObj qA n b η κ ρ - gradQuadPruneObj qB n b η κ ρ‖ ≤
      (2 * η * κ * ρ_max * max 1 (q_min ^ (κ - 1))) * ‖qA - qB‖ := by
  have hL : 0 ≤ 2 * η * κ * ρ_max * max 1 (q_min ^ (κ - 1)) := by positivity
  refine euclidean_norm_sub_le_mul_of_coord hL fun k ↦ ?_
  simp only [gradQuadPruneObj_apply]
  have hdiff : (-b * n k + 2 * η * qA k ^ κ * ρ k) - (-b * n k + 2 * η * qB k ^ κ * ρ k) =
      (2 * η * ρ k) * (qA k ^ κ - qB k ^ κ) := by
    ring
  have hcoeff_nonneg : 0 ≤ 2 * η * ρ k := mul_nonneg (by positivity) (hρ k).1
  have hcoeff_le : 2 * η * ρ k ≤ 2 * η * ρ_max :=
    mul_le_mul_of_nonneg_left (hρ k).2 (by positivity)
  have hpow_diff : |qA k ^ κ - qB k ^ κ| ≤ (κ * max 1 (q_min ^ (κ - 1))) * |qA k - qB k| :=
    abs_rpow_sub_le_of_mem_Icc_of_pos hq_min hκ (hqA k) (hqB k)
  rw [hdiff, abs_mul, abs_of_nonneg hcoeff_nonneg]
  calc
    (2 * η * ρ k) * |qA k ^ κ - qB k ^ κ|
        ≤ (2 * η * ρ_max) * ((κ * max 1 (q_min ^ (κ - 1))) * |qA k - qB k|) :=
          mul_le_mul hcoeff_le hpow_diff (abs_nonneg _) (by positivity)
    _ = (2 * η * κ * ρ_max * max 1 (q_min ^ (κ - 1))) * |qA k - qB k| := by ring

/-- Score-gradient Lipschitz bound (`L_xq = 2 * η * κ * ρ_max * max 1 (q_min ^ (κ - 1))`) for
`gradQuadPruneObj` over `scoreBox K q_min` for all `0 ≤ κ`, `0 ≤ ρ_max`, and
`ρ k ∈ Set.Icc 0 ρ_max`. -/
theorem score_grad_lipschitz_quadPruneObj_of_nonneg {K : ℕ} {n : Fin K → ℝ}
    {b η κ ρ_max q_min : ℝ}
    (hq_min : 0 < q_min) (hκ : 0 ≤ κ) (hη : 0 < η) (hρ_max : 0 ≤ ρ_max)
    {ρ : EuclideanSpace ℝ (Fin K)} (hρ : ∀ k, ρ k ∈ Set.Icc 0 ρ_max)
    {qA qB : EuclideanSpace ℝ (Fin K)} (hqA : qA ∈ scoreBox K q_min)
    (hqB : qB ∈ scoreBox K q_min) :
    ‖gradQuadPruneObj qA n b η κ ρ - gradQuadPruneObj qB n b η κ ρ‖ ≤
      (2 * η * κ * ρ_max * max 1 (q_min ^ (κ - 1))) * ‖qA - qB‖ := by
  rcases eq_or_lt_of_le hκ with rfl | hκ_pos
  · have hgrad : gradQuadPruneObj qA n b η 0 ρ = gradQuadPruneObj qB n b η 0 ρ := by
      simp only [gradQuadPruneObj_def, Real.rpow_zero]
    rw [hgrad, sub_self, norm_zero]
    simp
  · exact score_grad_lipschitz_quadPruneObj_of_pos hq_min hκ_pos hη hρ_max hρ hqA hqB

/-- Score-gradient Lipschitz bound (`L_xq = 2 * η * κ * ρ_max`) for `gradQuadPruneObj` over
`scoreBox K q_min` when `1 ≤ κ`, `0 ≤ ρ_max`, and `ρ k ∈ Set.Icc 0 ρ_max` for all `k`. -/
theorem score_grad_lipschitz_quadPruneObj {K : ℕ} {n : Fin K → ℝ}
    {b η κ ρ_max q_min : ℝ}
    (hq_min : 0 < q_min) (hκ : 1 ≤ κ) (hη : 0 < η) (hρ_max : 0 ≤ ρ_max)
    {ρ : EuclideanSpace ℝ (Fin K)} (hρ : ∀ k, ρ k ∈ Set.Icc 0 ρ_max)
    {qA qB : EuclideanSpace ℝ (Fin K)} (hqA : qA ∈ scoreBox K q_min)
    (hqB : qB ∈ scoreBox K q_min) :
    ‖gradQuadPruneObj qA n b η κ ρ - gradQuadPruneObj qB n b η κ ρ‖ ≤
      (2 * η * κ * ρ_max) * ‖qA - qB‖ := by
  have h2ηκρ : 0 ≤ 2 * η * κ * ρ_max := by positivity
  refine euclidean_norm_sub_le_mul_of_coord h2ηκρ fun k ↦ ?_
  simp only [gradQuadPruneObj_apply]
  have hdiff : (-b * n k + 2 * η * qA k ^ κ * ρ k) - (-b * n k + 2 * η * qB k ^ κ * ρ k) =
      (2 * η * ρ k) * (qA k ^ κ - qB k ^ κ) := by
    ring
  have hcoeff_nonneg : 0 ≤ 2 * η * ρ k := mul_nonneg (by positivity) (hρ k).1
  have hcoeff_le : 2 * η * ρ k ≤ 2 * η * ρ_max :=
    mul_le_mul_of_nonneg_left (hρ k).2 (by positivity)
  have hpow_diff : |qA k ^ κ - qB k ^ κ| ≤ κ * |qA k - qB k| :=
    abs_rpow_sub_le_of_mem_Icc hq_min hκ (hqA k) (hqB k)
  rw [hdiff, abs_mul, abs_of_nonneg hcoeff_nonneg]
  calc
    (2 * η * ρ k) * |qA k ^ κ - qB k ^ κ|
        ≤ (2 * η * ρ_max) * (κ * |qA k - qB k|) :=
          mul_le_mul hcoeff_le hpow_diff (abs_nonneg _) (by positivity)
    _ = (2 * η * κ * ρ_max) * |qA k - qB k| := by ring

/-- Sharp `L_xq^2 / (2σ)` transfer regret bound for `quadPruneObj` over
`pruneEuclideanFeasibleSet n S ρ_max` and `scoreBox K q_min` for all `0 ≤ κ` and
`0 ≤ ρ_max`. -/
theorem prune_transfer_regret_sharp_le {K : ℕ} {n : Fin K → ℝ}
    {b η κ S ρ_max q_min : ℝ}
    (hq_min : 0 < q_min) (hκ : 0 ≤ κ) (hη : 0 < η) (hρ_max : 0 ≤ ρ_max)
    {qA qB : EuclideanSpace ℝ (Fin K)} (hqA : qA ∈ scoreBox K q_min)
    (hqB : qB ∈ scoreBox K q_min) {ρA ρB : EuclideanSpace ℝ (Fin K)}
    (hρA : ρA ∈ pruneEuclideanFeasibleSet n S ρ_max)
    (hρB : ρB ∈ pruneEuclideanFeasibleSet n S ρ_max)
    (hminA : IsMinOn (fun ρ : EuclideanSpace ℝ (Fin K) ↦ quadPruneObj qA n b η κ ρ)
      (pruneEuclideanFeasibleSet n S ρ_max) ρA) :
    quadPruneObj qB n b η κ ρA - quadPruneObj qB n b η κ ρB ≤
      (η * (κ * ρ_max * max 1 (q_min ^ (κ - 1))) ^ 2 / q_min ^ κ) * ‖qA - qB‖ ^ 2 := by
  have hσ : 0 < 2 * η * q_min ^ κ := quadPruneObj_strongConvexModulus_pos hq_min hη
  have hscB := strongConvexOn_quadPruneObj_feasible (n := n) (b := b) (S := S)
    (ρ_max := ρ_max) hq_min hκ hη hqB
  have hgA := hasGradientAt_quadPruneObj qA n b η κ ρA
  have hgB := hasGradientAt_quadPruneObj qB n b η κ ρA
  have hLip_q := score_grad_lipschitz_quadPruneObj_of_nonneg (n := n) (b := b)
    hq_min hκ hη hρ_max hρA.1 hqB hqA
  rw [norm_sub_rev qB qA, mul_assoc (2 * η) κ ρ_max, mul_assoc (2 * η) (κ * ρ_max)] at hLip_q
  have hreg := transfer_regret_le_sharp
    (J := fun ρ q : EuclideanSpace ℝ (Fin K) ↦ quadPruneObj q n b η κ ρ)
    (g := fun ρ q : EuclideanSpace ℝ (Fin K) ↦ gradQuadPruneObj q n b η κ ρ)
    (convex_pruneEuclideanFeasibleSet n S ρ_max) hσ hρA hρB hscB hgA hgB hminA hLip_q
  have hid :
      ((2 * η) * (κ * ρ_max * max 1 (q_min ^ (κ - 1)))) ^ 2 / (2 * (2 * η * q_min ^ κ)) =
        η * (κ * ρ_max * max 1 (q_min ^ (κ - 1))) ^ 2 / q_min ^ κ := by
    have h1 := regret_sharp_coeff_id (A := 2 * η)
      (B := κ * ρ_max * max 1 (q_min ^ (κ - 1))) (P := q_min ^ κ) (E := 1)
      (mul_ne_zero (by norm_num) hη.ne')
    simp only [one_pow, div_one, mul_one] at h1
    rw [h1]
    ring
  rw [hid] at hreg
  exact hreg

/-- Simplified sharp `L_xq^2 / (2σ)` transfer regret bound for `quadPruneObj` when `1 ≤ κ`. -/
theorem prune_transfer_regret_sharp_le_of_one_le {K : ℕ} {n : Fin K → ℝ}
    {b η κ S ρ_max q_min : ℝ}
    (hq_min : 0 < q_min) (hκ : 1 ≤ κ) (hη : 0 < η) (hρ_max : 0 ≤ ρ_max)
    {qA qB : EuclideanSpace ℝ (Fin K)} (hqA : qA ∈ scoreBox K q_min)
    (hqB : qB ∈ scoreBox K q_min) {ρA ρB : EuclideanSpace ℝ (Fin K)}
    (hρA : ρA ∈ pruneEuclideanFeasibleSet n S ρ_max)
    (hρB : ρB ∈ pruneEuclideanFeasibleSet n S ρ_max)
    (hminA : IsMinOn (fun ρ : EuclideanSpace ℝ (Fin K) ↦ quadPruneObj qA n b η κ ρ)
      (pruneEuclideanFeasibleSet n S ρ_max) ρA) :
    quadPruneObj qB n b η κ ρA - quadPruneObj qB n b η κ ρB ≤
      (η * (κ * ρ_max) ^ 2 / q_min ^ κ) * ‖qA - qB‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h1 : quadPruneObj qB n b η κ ρA = 0 := by simp [quadPruneObj_apply]
    have h2 : quadPruneObj qB n b η κ ρB = 0 := by simp [quadPruneObj_apply]
    have h3 : ‖qA - qB‖ = 0 := by
      rw [← sq_eq_zero_iff, EuclideanSpace.real_norm_sq_eq]
      simp
    rw [h1, h2, h3]
    norm_num
  · have hq_le_one : q_min ≤ 1 := by
      have hk := hqA ⟨0, hK⟩
      exact hk.1.trans hk.2
    have hpow_le : q_min ^ (κ - 1) ≤ 1 :=
      Real.rpow_le_one hq_min.le hq_le_one (sub_nonneg.mpr hκ)
    have hmax : max 1 (q_min ^ (κ - 1)) = 1 := max_eq_left hpow_le
    have h := prune_transfer_regret_sharp_le hq_min (zero_le_one.trans hκ) hη hρ_max
      hqA hqB hρA hρB hminA
    rwa [hmax, mul_one] at h

/-- Sharp `L_xq^2 / (2σ)` transfer regret bound (`camera_ready.tex:1663-1668, 1682-1686`) for
`quadPruneObj` over `pruneEuclideanFeasibleSet n S ρ_max` and `scoreBox K q_min` for all
`0 ≤ κ` and `0 ≤ ρ_max`. -/
theorem prune_transfer_regret_le {K : ℕ} {n : Fin K → ℝ} {b η κ S ρ_max q_min : ℝ}
    (hq_min : 0 < q_min) (hκ : 0 ≤ κ) (hη : 0 < η) (hρ_max : 0 ≤ ρ_max)
    {qA qB : EuclideanSpace ℝ (Fin K)} (hqA : qA ∈ scoreBox K q_min)
    (hqB : qB ∈ scoreBox K q_min) {ρA ρB : EuclideanSpace ℝ (Fin K)}
    (hρA : ρA ∈ pruneEuclideanFeasibleSet n S ρ_max)
    (hρB : ρB ∈ pruneEuclideanFeasibleSet n S ρ_max)
    (hminA : IsMinOn (fun ρ : EuclideanSpace ℝ (Fin K) ↦ quadPruneObj qA n b η κ ρ)
      (pruneEuclideanFeasibleSet n S ρ_max) ρA) :
    quadPruneObj qB n b η κ ρA - quadPruneObj qB n b η κ ρB ≤
      (η * (κ * ρ_max * max 1 (q_min ^ (κ - 1))) ^ 2 / q_min ^ κ) * ‖qA - qB‖ ^ 2 :=
  prune_transfer_regret_sharp_le hq_min hκ hη hρ_max hqA hqB hρA hρB hminA

/-- End-to-end closed-form sharp transfer regret theorem for `quadPruneObj`: under `0 < b`,
`0 < η`, `0 ≤ κ`, `0 < ρ_max`, `∀ k, 0 < n k`, `S < ρ_max * ∑ k, n k`, `0 < q_min`, and
`qA, qB ∈ scoreBox K q_min`, the unique closed-form minimizers exist in
`pruneEuclideanFeasibleSet n S ρ_max` and satisfy the sharp `L_xq^2 / (2σ)` quadratic regret
bound. -/
theorem prune_transfer_regret_closedForm_le {K : ℕ} {n : Fin K → ℝ}
    {b η κ ρ_max S q_min : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hκ : 0 ≤ κ) (hρ_max : 0 < ρ_max) (hn : ∀ k, 0 < n k)
    (hS : S < ρ_max * ∑ k, n k) (hq_min : 0 < q_min)
    {qA qB : EuclideanSpace ℝ (Fin K)} (hqA : qA ∈ scoreBox K q_min)
    (hqB : qB ∈ scoreBox K q_min) :
    ∃ ρA ρB : EuclideanSpace ℝ (Fin K),
      ρA ∈ pruneEuclideanFeasibleSet n S ρ_max ∧
      ρB ∈ pruneEuclideanFeasibleSet n S ρ_max ∧
      IsMinOn (fun ρ : EuclideanSpace ℝ (Fin K) ↦ quadPruneObj qA n b η κ ρ)
        (pruneEuclideanFeasibleSet n S ρ_max) ρA ∧
      IsMinOn (fun ρ : EuclideanSpace ℝ (Fin K) ↦ quadPruneObj qB n b η κ ρ)
        (pruneEuclideanFeasibleSet n S ρ_max) ρB ∧
      0 ≤ quadPruneObj qB n b η κ ρA - quadPruneObj qB n b η κ ρB ∧
      quadPruneObj qB n b η κ ρA - quadPruneObj qB n b η κ ρB ≤
        (η * (κ * ρ_max * max 1 (q_min ^ (κ - 1))) ^ 2 / q_min ^ κ) * ‖qA - qB‖ ^ 2 := by
  obtain ⟨lamA, hA, _⟩ := prune_closed_form_theorem (q := qA) (κ := κ) hb hη hρ_max hn
    (fun k ↦ Real.rpow_pos_of_pos (hq_min.trans_le (hqA k).1) κ) hS
  obtain ⟨lamB, hB, _⟩ := prune_closed_form_theorem (q := qB) (κ := κ) hb hη hρ_max hn
    (fun k ↦ Real.rpow_pos_of_pos (hq_min.trans_le (hqB k).1) κ) hS
  dsimp only at hA hB
  rcases hA with ⟨_, _, _, hρA_mem, hρA_min, _⟩
  rcases hB with ⟨_, _, _, hρB_mem, hρB_min, _⟩
  set ρA : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (pruneClosedForm qA n b η κ ρ_max lamA)
  set ρB : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (pruneClosedForm qB n b η κ ρ_max lamB)
  have hρA_euc : ρA ∈ pruneEuclideanFeasibleSet n S ρ_max := hρA_mem
  have hρB_euc : ρB ∈ pruneEuclideanFeasibleSet n S ρ_max := hρB_mem
  have hρA_min_euc : IsMinOn (fun ρ : EuclideanSpace ℝ (Fin K) ↦ quadPruneObj qA n b η κ ρ)
      (pruneEuclideanFeasibleSet n S ρ_max) ρA := fun ρ hρ ↦ hρA_min hρ
  have hρB_min_euc : IsMinOn (fun ρ : EuclideanSpace ℝ (Fin K) ↦ quadPruneObj qB n b η κ ρ)
      (pruneEuclideanFeasibleSet n S ρ_max) ρB := fun ρ hρ ↦ hρB_min hρ
  have hreg := prune_transfer_regret_le hq_min hκ hη hρ_max.le hqA hqB hρA_euc hρB_euc
    hρA_min_euc
  exact ⟨ρA, ρB, hρA_euc, hρB_euc, hρA_min_euc, hρB_min_euc,
    sub_nonneg.mpr (hρB_min_euc hρA_euc), hreg⟩

/-- End-to-end closed-form sharp transfer regret theorem for `quadPruneObj` over the
lower-bounded score simplex `scoreSimplex K q_min` ($\Delta_K(q_{\min})$,
`camera_ready.tex:1643-1645, 1677-1693`). -/
theorem prune_transfer_regret_simplex_le {K : ℕ} {n : Fin K → ℝ}
    {b η κ ρ_max S q_min : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hκ : 0 ≤ κ) (hρ_max : 0 < ρ_max) (hn : ∀ k, 0 < n k)
    (hS : S < ρ_max * ∑ k, n k) (hq_min : 0 < q_min)
    {qA qB : EuclideanSpace ℝ (Fin K)} (hqA : qA ∈ scoreSimplex K q_min)
    (hqB : qB ∈ scoreSimplex K q_min) :
    ∃ ρA ρB : EuclideanSpace ℝ (Fin K),
      ρA ∈ pruneEuclideanFeasibleSet n S ρ_max ∧
      ρB ∈ pruneEuclideanFeasibleSet n S ρ_max ∧
      IsMinOn (fun ρ : EuclideanSpace ℝ (Fin K) ↦ quadPruneObj qA n b η κ ρ)
        (pruneEuclideanFeasibleSet n S ρ_max) ρA ∧
      IsMinOn (fun ρ : EuclideanSpace ℝ (Fin K) ↦ quadPruneObj qB n b η κ ρ)
        (pruneEuclideanFeasibleSet n S ρ_max) ρB ∧
      0 ≤ quadPruneObj qB n b η κ ρA - quadPruneObj qB n b η κ ρB ∧
      quadPruneObj qB n b η κ ρA - quadPruneObj qB n b η κ ρB ≤
        (η * (κ * ρ_max * max 1 (q_min ^ (κ - 1))) ^ 2 / q_min ^ κ) * ‖qA - qB‖ ^ 2 :=
  prune_transfer_regret_closedForm_le hb hη hκ hρ_max hn hS hq_min
    (scoreSimplex_subset_scoreBox hq_min.le hqA)
    (scoreSimplex_subset_scoreBox hq_min.le hqB)

end PruningTransferStability

section Benchmarks

private lemma fin2_alloc_isMinOn_of_waterfill {c : Fin 2 → ℝ} (α γ β B E_max lam : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) (hc_pos : ∀ k : Fin 2, 0 < c k)
    {q eStar : EuclideanSpace ℝ (Fin 2)} (hq : ∀ k : Fin 2, 0 ≤ q k) (hlam : 0 ≤ lam)
    (hw : allocWaterfill q c α γ β lam = eStar.ofLp)
    (hfeas : ∑ k : Fin 2, c k * eStar k ≤ B)
    (hslack : lam * (∑ k : Fin 2, c k * eStar k - B) = 0) :
    IsMinOn (fun e : EuclideanSpace ℝ (Fin 2) ↦ logAllocObj q c α γ β e)
      (allocBoundedFeasibleSet c B E_max) eStar := by
  have hw' : ∀ k : Fin 2, allocWaterfill q c α γ β lam k = eStar k :=
    fun k ↦ congrFun hw k
  have hfeas' : ∑ k : Fin 2, c k * allocWaterfill q c α γ β lam k ≤ B := by
    simp_rw [hw']
    exact hfeas
  have hslack' : lam * (∑ k : Fin 2, c k * allocWaterfill q c α γ β lam k - B) = 0 := by
    simp_rw [hw']
    exact hslack
  have hkkt := alloc_kkt_sufficient (β := β) hα hγ hc_pos hq hlam hfeas' hslack'
  intro e he
  change logAllocObj q c α γ β eStar.ofLp ≤ logAllocObj q c α γ β e.ofLp
  rw [← hw]
  exact hkkt.2.1 (allocBoundedFeasibleSet_subset_allocEuclideanFeasibleSet c B E_max he)

/-- Two-layer boundary benchmark for allocation transfer stability: `eA` lies on the boundary
(`eA 1 = 0`), all hypotheses of `alloc_transfer_regret_le` are jointly satisfied on
`scoreSimplex`, and the transfer regret is strictly positive and bounded by the sharp v3 upper
bound. -/
theorem fin2_alloc_boundary_transfer_benchmark :
    let c : Fin 2 → ℝ := ![1, 1]
    let qA : EuclideanSpace ℝ (Fin 2) := !₂[3 / 4, 1 / 4]
    let qB : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
    let eA : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let eB : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
    qA ∈ scoreSimplex 2 (1 / 4) ∧
      qB ∈ scoreSimplex 2 (1 / 4) ∧
      eA ∈ allocBoundedFeasibleSet c 1 1 ∧
      eB ∈ allocBoundedFeasibleSet c 1 1 ∧
      IsMinOn (fun e : EuclideanSpace ℝ (Fin 2) ↦ logAllocObj qA c 1 4 1 e)
        (allocBoundedFeasibleSet c 1 1) eA ∧
      IsMinOn (fun e : EuclideanSpace ℝ (Fin 2) ↦ logAllocObj qB c 1 4 1 e)
        (allocBoundedFeasibleSet c 1 1) eB ∧
      0 < logAllocObj qB c 1 4 1 eA - logAllocObj qB c 1 4 1 eB ∧
      logAllocObj qB c 1 4 1 eA - logAllocObj qB c 1 4 1 eB ≤
        (4 * (1 : ℝ) ^ 2 * (1 + 1) ^ 2 / (2 * (1 / 4 : ℝ) ^ (1 : ℝ))) *
          ‖qA - qB‖ ^ 2 := by
  intro c qA qB eA eB
  have hqA : qA ∈ scoreSimplex 2 (1 / 4) :=
    ⟨fun k ↦ by fin_cases k <;> norm_num [qA], by rw [Fin.sum_univ_two]; norm_num [qA]⟩
  have hqB : qB ∈ scoreSimplex 2 (1 / 4) :=
    ⟨fun k ↦ by fin_cases k <;> norm_num [qB], by rw [Fin.sum_univ_two]; norm_num [qB]⟩
  have hqA_box : qA ∈ scoreBox 2 (1 / 4) := scoreSimplex_subset_scoreBox (by norm_num) hqA
  have hqB_box : qB ∈ scoreBox 2 (1 / 4) := scoreSimplex_subset_scoreBox (by norm_num) hqB
  have heA : eA ∈ allocBoundedFeasibleSet c 1 1 :=
    ⟨fun k ↦ by fin_cases k <;> norm_num [eA], by rw [Fin.sum_univ_two]; norm_num [c, eA]⟩
  have heB : eB ∈ allocBoundedFeasibleSet c 1 1 :=
    ⟨fun k ↦ by fin_cases k <;> norm_num [eB], by rw [Fin.sum_univ_two]; norm_num [c, eB]⟩
  have hc_pos : ∀ k : Fin 2, 0 < c k := fun k ↦ by fin_cases k <;> norm_num [c]
  have hwA : allocWaterfill qA c 1 4 1 (1 / 2) = eA.ofLp := by
    ext k
    rw [allocWaterfill_def]
    fin_cases k
    · change max (4 * (3 / 4 : ℝ) ^ (1 : ℝ) / ((1 + 1 / 2) * 1) - 1) 0 = 1
      rw [Real.rpow_one]; norm_num
    · change max (4 * (1 / 4 : ℝ) ^ (1 : ℝ) / ((1 + 1 / 2) * 1) - 1) 0 = 0
      rw [Real.rpow_one]; norm_num
  have hminA := fin2_alloc_isMinOn_of_waterfill 1 4 1 1 1 (1 / 2) zero_lt_one (by norm_num) hc_pos
    (fun k ↦ by fin_cases k <;> norm_num [qA]) (by norm_num) hwA
    (by rw [Fin.sum_univ_two]; norm_num [c, eA])
    (by rw [Fin.sum_univ_two]; norm_num [c, eA])
  have hwB : allocWaterfill qB c 1 4 1 (1 / 3) = eB.ofLp := by
    ext k
    rw [allocWaterfill_def]
    fin_cases k <;>
    · change max (4 * (1 / 2 : ℝ) ^ (1 : ℝ) / ((1 + 1 / 3) * 1) - 1) 0 = 1 / 2
      rw [Real.rpow_one]; norm_num
  have hminB := fin2_alloc_isMinOn_of_waterfill 1 4 1 1 1 (1 / 3) zero_lt_one (by norm_num) hc_pos
    (fun k ↦ by fin_cases k <;> norm_num [qB]) (by norm_num) hwB
    (by rw [Fin.sum_univ_two]; norm_num [c, eB])
    (by rw [Fin.sum_univ_two]; norm_num [c, eB])
  have hpos_reg : 0 < logAllocObj qB c 1 4 1 eA - logAllocObj qB c 1 4 1 eB := by
    have hscB := strongConvexOn_logAllocObj_feasible (c := c) (α := 1) (β := 1) (B := 1)
      (by norm_num : (0 : ℝ) < 1 / 4) zero_le_one (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 4) hqB_box
    have hgB := hasGradientAt_logAllocObj qB c 1 4 1
      (e₀ := eB) (fun k ↦ by fin_cases k <;> norm_num [eB])
    have htan := hscB.add_add_le_of_hasFDerivWithinAt heB heA hgB.hasFDerivAt.hasFDerivWithinAt
    simp only [InnerProductSpace.toDual_apply_apply] at htan
    have hvi := inner_gradient_sub_nonneg_of_isMinOn
      (convex_allocBoundedFeasibleSet c 1 1) heB heA hminB hgB
    have hne : eA ≠ eB := fun h ↦ by
      have h0 : eA 0 = eB 0 := congrArg (fun x ↦ x 0) h
      norm_num [eA, eB] at h0
    have hnorm_pos : 0 < ‖eA - eB‖ := norm_sub_pos_iff.mpr hne
    have hsq_pos : 0 < (4 * (1 / 4 : ℝ) ^ (1 : ℝ) / (1 + 1) ^ 2) / 2 * ‖eA - eB‖ ^ 2 := by
      positivity
    rw [Real.rpow_one] at hsq_pos
    linarith
  have hreg := alloc_transfer_regret_sharp_le_of_one_le (by norm_num : (0 : ℝ) < 1 / 4)
    zero_le_one le_rfl (by norm_num : (0 : ℝ) < 4) hqA_box hqB_box heA heB hminA
  exact ⟨hqA, hqB, heA, heB, hminA, hminB, hpos_reg, hreg⟩

private lemma fin2_prune_isMinOn_of_closedForm {n : Fin 2 → ℝ} (b η κ ρ_max S lam : ℝ)
    (hb : 0 < b) (hη : 0 < η) (hρ : 0 ≤ ρ_max) (hn_pos : ∀ k : Fin 2, 0 < n k)
    {q ρStar : EuclideanSpace ℝ (Fin 2)} (hq : ∀ k : Fin 2, 0 < q k ^ κ) (hlam : 0 ≤ lam)
    (hp : pruneClosedForm q n b η κ ρ_max lam = ρStar.ofLp)
    (hS : S ≤ ∑ k : Fin 2, n k * ρStar k)
    (hcomp : lam * (∑ k : Fin 2, n k * ρStar k - S) = 0) :
    IsMinOn (fun ρ : EuclideanSpace ℝ (Fin 2) ↦ quadPruneObj q n b η κ ρ)
      (pruneEuclideanFeasibleSet n S ρ_max) ρStar := by
  have hp' : ∀ k : Fin 2, pruneClosedForm q n b η κ ρ_max lam k = ρStar k :=
    fun k ↦ congrFun hp k
  have hS' : S ≤ ∑ k : Fin 2, n k * pruneClosedForm q n b η κ ρ_max lam k := by
    simp_rw [hp']
    exact hS
  have hcomp' : lam * (∑ k : Fin 2, n k * pruneClosedForm q n b η κ ρ_max lam k - S) = 0 := by
    simp_rw [hp']
    exact hcomp
  have hkkt := prune_kkt_sufficient hb hη hρ hn_pos hq hlam hS' hcomp'
  intro ρ hρ
  change quadPruneObj q n b η κ ρStar.ofLp ≤ quadPruneObj q n b η κ ρ.ofLp
  rw [← hp]
  exact hkkt.2.1 hρ

/-- Two-layer boundary benchmark for pruning transfer stability: `ρA` lies on the upper
boundary (`ρA 0 = 1`), all hypotheses of `prune_transfer_regret_le` are jointly satisfied on
`scoreSimplex` with `ρ_max = 1`, and the transfer regret is strictly positive and bounded by the
sharp v3 upper bound. -/
theorem fin2_prune_boundary_transfer_benchmark :
    let n : Fin 2 → ℝ := ![1, 1]
    let qA : EuclideanSpace ℝ (Fin 2) := !₂[1 / 4, 3 / 4]
    let qB : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
    let ρA : EuclideanSpace ℝ (Fin 2) := !₂[1, 1 / 2]
    let ρB : EuclideanSpace ℝ (Fin 2) := !₂[3 / 4, 3 / 4]
    qA ∈ scoreSimplex 2 (1 / 4) ∧
      qB ∈ scoreSimplex 2 (1 / 4) ∧
      ρA ∈ pruneEuclideanFeasibleSet n (5 / 4) 1 ∧
      ρB ∈ pruneEuclideanFeasibleSet n (5 / 4) 1 ∧
      IsMinOn (fun ρ : EuclideanSpace ℝ (Fin 2) ↦ quadPruneObj qA n (3 / 4) 1 1 ρ)
        (pruneEuclideanFeasibleSet n (5 / 4) 1) ρA ∧
      IsMinOn (fun ρ : EuclideanSpace ℝ (Fin 2) ↦ quadPruneObj qB n (3 / 4) 1 1 ρ)
        (pruneEuclideanFeasibleSet n (5 / 4) 1) ρB ∧
      0 < quadPruneObj qB n (3 / 4) 1 1 ρA - quadPruneObj qB n (3 / 4) 1 1 ρB ∧
      quadPruneObj qB n (3 / 4) 1 1 ρA - quadPruneObj qB n (3 / 4) 1 1 ρB ≤
        (1 * (1 : ℝ) ^ 2 / (1 / 4 : ℝ) ^ (1 : ℝ)) * ‖qA - qB‖ ^ 2 := by
  intro n qA qB ρA ρB
  have hqA : qA ∈ scoreSimplex 2 (1 / 4) :=
    ⟨fun k ↦ by fin_cases k <;> norm_num [qA], by rw [Fin.sum_univ_two]; norm_num [qA]⟩
  have hqB : qB ∈ scoreSimplex 2 (1 / 4) :=
    ⟨fun k ↦ by fin_cases k <;> norm_num [qB], by rw [Fin.sum_univ_two]; norm_num [qB]⟩
  have hqA_box : qA ∈ scoreBox 2 (1 / 4) := scoreSimplex_subset_scoreBox (by norm_num) hqA
  have hqB_box : qB ∈ scoreBox 2 (1 / 4) := scoreSimplex_subset_scoreBox (by norm_num) hqB
  have hρA : ρA ∈ pruneEuclideanFeasibleSet n (5 / 4) 1 :=
    mem_pruneEuclideanFeasibleSet_iff.mpr
      ⟨fun k ↦ by fin_cases k <;> norm_num [ρA], by rw [Fin.sum_univ_two]; norm_num [n, ρA]⟩
  have hρB : ρB ∈ pruneEuclideanFeasibleSet n (5 / 4) 1 :=
    mem_pruneEuclideanFeasibleSet_iff.mpr
      ⟨fun k ↦ by fin_cases k <;> norm_num [ρB], by rw [Fin.sum_univ_two]; norm_num [n, ρB]⟩
  have hn_pos : ∀ k : Fin 2, 0 < n k := fun k ↦ by fin_cases k <;> norm_num [n]
  have hpA : pruneClosedForm qA n (3 / 4) 1 1 1 0 = ρA.ofLp := by
    ext k; rw [pruneClosedForm_def]; fin_cases k
    · change max 0 (min 1 ((3 / 4 + 0) * 1 / (2 * 1 * (1 / 4 : ℝ) ^ (1 : ℝ)))) = 1
      rw [Real.rpow_one]; norm_num
    · change max 0 (min 1 ((3 / 4 + 0) * 1 / (2 * 1 * (3 / 4 : ℝ) ^ (1 : ℝ)))) = 1 / 2
      rw [Real.rpow_one]; norm_num
  have hminA := fin2_prune_isMinOn_of_closedForm (3 / 4) 1 1 1 (5 / 4) 0
    (by norm_num : (0 : ℝ) < 3 / 4) zero_lt_one zero_le_one hn_pos
    (fun k ↦ by fin_cases k <;> norm_num [qA]) le_rfl hpA
    (by rw [Fin.sum_univ_two]; norm_num [n, ρA]) (zero_mul _)
  have hpB : pruneClosedForm qB n (3 / 4) 1 1 1 0 = ρB.ofLp := by
    ext k; rw [pruneClosedForm_def]; fin_cases k <;>
    · change max 0 (min 1 ((3 / 4 + 0) * 1 / (2 * 1 * (1 / 2 : ℝ) ^ (1 : ℝ)))) = 3 / 4
      rw [Real.rpow_one]; norm_num
  have hminB := fin2_prune_isMinOn_of_closedForm (3 / 4) 1 1 1 (5 / 4) 0
    (by norm_num : (0 : ℝ) < 3 / 4) zero_lt_one zero_le_one hn_pos
    (fun k ↦ by fin_cases k <;> norm_num [qB]) le_rfl hpB
    (by rw [Fin.sum_univ_two]; norm_num [n, ρB]) (zero_mul _)
  have hpos_reg : 0 < quadPruneObj qB n (3 / 4) 1 1 ρA - quadPruneObj qB n (3 / 4) 1 1 ρB := by
    simp only [quadPruneObj_apply, Fin.sum_univ_two]; norm_num [n, qB, ρA, ρB]
  have hreg := prune_transfer_regret_sharp_le_of_one_le (by norm_num : (0 : ℝ) < 1 / 4)
    le_rfl zero_lt_one zero_le_one hqA_box hqB_box hρA hρB hminA
  rw [mul_one] at hreg
  exact ⟨hqA, hqB, hρA, hρB, hminA, hminB, hpos_reg, hreg⟩

/-- Two-layer sub-unit transfer benchmark covering the `0 < β < 1` and `0 < κ < 1` regularity
regime with `ρ_max = 4 / 5 < 1` on `scoreSimplex 2 (9 / 25)` (`q_min = 9 / 25`), verifying both
`alloc_transfer_regret_le` and `prune_transfer_regret_le` simultaneously with strictly positive
regret and active budget/sparsity/box constraints. -/
theorem fin2_sub_unit_transfer_benchmark :
    let qA : EuclideanSpace ℝ (Fin 2) := !₂[9 / 25, 16 / 25]
    let qB : EuclideanSpace ℝ (Fin 2) := !₂[16 / 25, 9 / 25]
    let c : Fin 2 → ℝ := ![1, 1]
    let eA : EuclideanSpace ℝ (Fin 2) := !₂[0, 1 / 3]
    let eB : EuclideanSpace ℝ (Fin 2) := !₂[1 / 3, 0]
    let n : Fin 2 → ℝ := ![1, 1]
    let ρA : EuclideanSpace ℝ (Fin 2) := !₂[4 / 5, 3 / 5]
    let ρB : EuclideanSpace ℝ (Fin 2) := !₂[3 / 5, 4 / 5]
    qA ∈ scoreSimplex 2 (9 / 25) ∧
      qB ∈ scoreSimplex 2 (9 / 25) ∧
      eA ∈ allocBoundedFeasibleSet c (1 / 3) (1 / 3) ∧
      eB ∈ allocBoundedFeasibleSet c (1 / 3) (1 / 3) ∧
      IsMinOn (fun e : EuclideanSpace ℝ (Fin 2) ↦ logAllocObj qA c 1 5 (1 / 2) e)
        (allocBoundedFeasibleSet c (1 / 3) (1 / 3)) eA ∧
      IsMinOn (fun e : EuclideanSpace ℝ (Fin 2) ↦ logAllocObj qB c 1 5 (1 / 2) e)
        (allocBoundedFeasibleSet c (1 / 3) (1 / 3)) eB ∧
      0 < logAllocObj qB c 1 5 (1 / 2) eA - logAllocObj qB c 1 5 (1 / 2) eB ∧
      logAllocObj qB c 1 5 (1 / 2) eA - logAllocObj qB c 1 5 (1 / 2) eB ≤
        (5 * ((1 / 2 : ℝ) * max 1 ((9 / 25 : ℝ) ^ ((1 / 2 : ℝ) - 1))) ^ 2 *
          (1 + (1 / 3 : ℝ)) ^ 2 / (2 * (9 / 25 : ℝ) ^ (1 / 2 : ℝ))) * ‖qA - qB‖ ^ 2 ∧
      ρA ∈ pruneEuclideanFeasibleSet n (7 / 5) (4 / 5) ∧
      ρB ∈ pruneEuclideanFeasibleSet n (7 / 5) (4 / 5) ∧
      IsMinOn (fun ρ : EuclideanSpace ℝ (Fin 2) ↦ quadPruneObj qA n (12 / 25) 1 (1 / 2) ρ)
        (pruneEuclideanFeasibleSet n (7 / 5) (4 / 5)) ρA ∧
      IsMinOn (fun ρ : EuclideanSpace ℝ (Fin 2) ↦ quadPruneObj qB n (12 / 25) 1 (1 / 2) ρ)
        (pruneEuclideanFeasibleSet n (7 / 5) (4 / 5)) ρB ∧
      0 < quadPruneObj qB n (12 / 25) 1 (1 / 2) ρA -
          quadPruneObj qB n (12 / 25) 1 (1 / 2) ρB ∧
      quadPruneObj qB n (12 / 25) 1 (1 / 2) ρA -
          quadPruneObj qB n (12 / 25) 1 (1 / 2) ρB ≤
        (1 * ((1 / 2 : ℝ) * (4 / 5 : ℝ) * max 1 ((9 / 25 : ℝ) ^ ((1 / 2 : ℝ) - 1))) ^ 2 /
          (9 / 25 : ℝ) ^ (1 / 2 : ℝ)) * ‖qA - qB‖ ^ 2 := by
  intro qA qB c eA eB n ρA ρB
  have hpow9 : (9 / 25 : ℝ) ^ (1 / 2 : ℝ) = 3 / 5 := by
    rw [show (9 / 25 : ℝ) = (3 / 5) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (3 / 5) 2,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpow16 : (16 / 25 : ℝ) ^ (1 / 2 : ℝ) = 4 / 5 := by
    rw [show (16 / 25 : ℝ) = (4 / 5) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (4 / 5) 2,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hqA : qA ∈ scoreSimplex 2 (9 / 25) :=
    ⟨fun k ↦ by fin_cases k <;> norm_num [qA], by rw [Fin.sum_univ_two]; norm_num [qA]⟩
  have hqB : qB ∈ scoreSimplex 2 (9 / 25) :=
    ⟨fun k ↦ by fin_cases k <;> norm_num [qB], by rw [Fin.sum_univ_two]; norm_num [qB]⟩
  have hqA_box : qA ∈ scoreBox 2 (9 / 25) := scoreSimplex_subset_scoreBox (by norm_num) hqA
  have hqB_box : qB ∈ scoreBox 2 (9 / 25) := scoreSimplex_subset_scoreBox (by norm_num) hqB
  have heA : eA ∈ allocBoundedFeasibleSet c (1 / 3) (1 / 3) :=
    ⟨fun k ↦ by fin_cases k <;> norm_num [eA], by rw [Fin.sum_univ_two]; norm_num [c, eA]⟩
  have heB : eB ∈ allocBoundedFeasibleSet c (1 / 3) (1 / 3) :=
    ⟨fun k ↦ by fin_cases k <;> norm_num [eB], by rw [Fin.sum_univ_two]; norm_num [c, eB]⟩
  have hc_pos : ∀ k : Fin 2, 0 < c k := fun k ↦ by fin_cases k <;> norm_num [c]
  have hwA : allocWaterfill qA c 1 5 (1 / 2) 2 = eA.ofLp := by
    ext k; rw [allocWaterfill_def]; fin_cases k
    · change max (5 * (9 / 25 : ℝ) ^ (1 / 2 : ℝ) / ((1 + 2) * 1) - 1) 0 = 0
      rw [hpow9]; norm_num
    · change max (5 * (16 / 25 : ℝ) ^ (1 / 2 : ℝ) / ((1 + 2) * 1) - 1) 0 = 1 / 3
      rw [hpow16]; norm_num
  have hminA_alloc := fin2_alloc_isMinOn_of_waterfill 1 5 (1 / 2) (1 / 3) (1 / 3) 2
    zero_lt_one (by norm_num) hc_pos (fun k ↦ by fin_cases k <;> norm_num [qA])
    (by norm_num) hwA (by rw [Fin.sum_univ_two]; norm_num [c, eA])
    (by rw [Fin.sum_univ_two]; norm_num [c, eA])
  have hwB : allocWaterfill qB c 1 5 (1 / 2) 2 = eB.ofLp := by
    ext k; rw [allocWaterfill_def]; fin_cases k
    · change max (5 * (16 / 25 : ℝ) ^ (1 / 2 : ℝ) / ((1 + 2) * 1) - 1) 0 = 1 / 3
      rw [hpow16]; norm_num
    · change max (5 * (9 / 25 : ℝ) ^ (1 / 2 : ℝ) / ((1 + 2) * 1) - 1) 0 = 0
      rw [hpow9]; norm_num
  have hminB_alloc := fin2_alloc_isMinOn_of_waterfill 1 5 (1 / 2) (1 / 3) (1 / 3) 2
    zero_lt_one (by norm_num) hc_pos (fun k ↦ by fin_cases k <;> norm_num [qB])
    (by norm_num) hwB (by rw [Fin.sum_univ_two]; norm_num [c, eB])
    (by rw [Fin.sum_univ_two]; norm_num [c, eB])
  have hpos_alloc : 0 < logAllocObj qB c 1 5 (1 / 2) eA - logAllocObj qB c 1 5 (1 / 2) eB := by
    simp only [logAllocObj_def, Fin.sum_univ_two]
    have hq0 : qB 0 ^ (1 / 2 : ℝ) = 4 / 5 := by simpa [qB] using hpow16
    have hq1 : qB 1 ^ (1 / 2 : ℝ) = 3 / 5 := by simpa [qB] using hpow9
    rw [hq0, hq1]
    have hval :
        (1 * c 0 * eA 0 - 5 * (4 / 5) * Real.log (1 + eA 0) +
          (1 * c 1 * eA 1 - 5 * (3 / 5) * Real.log (1 + eA 1))) -
          (1 * c 0 * eB 0 - 5 * (4 / 5) * Real.log (1 + eB 0) +
            (1 * c 1 * eB 1 - 5 * (3 / 5) * Real.log (1 + eB 1))) =
          Real.log (4 / 3) := by
      have hlog1 : Real.log 1 = 0 := Real.log_one
      norm_num [c, eA, eB]
      linarith [hlog1]
    rw [hval]
    exact Real.log_pos (by norm_num)
  have hreg_alloc := alloc_transfer_regret_le (by norm_num : (0 : ℝ) < 9 / 25)
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) < 5)
    hqA_box hqB_box heA heB hminA_alloc
  have hρA : ρA ∈ pruneEuclideanFeasibleSet n (7 / 5) (4 / 5) :=
    mem_pruneEuclideanFeasibleSet_iff.mpr
      ⟨fun k ↦ by fin_cases k <;> norm_num [ρA], by rw [Fin.sum_univ_two]; norm_num [n, ρA]⟩
  have hρB : ρB ∈ pruneEuclideanFeasibleSet n (7 / 5) (4 / 5) :=
    mem_pruneEuclideanFeasibleSet_iff.mpr
      ⟨fun k ↦ by fin_cases k <;> norm_num [ρB], by rw [Fin.sum_univ_two]; norm_num [n, ρB]⟩
  have hn_pos : ∀ k : Fin 2, 0 < n k := fun k ↦ by fin_cases k <;> norm_num [n]
  have hpA : pruneClosedForm qA n (12 / 25) 1 (1 / 2) (4 / 5) (12 / 25) = ρA.ofLp := by
    ext k; rw [pruneClosedForm_def]; fin_cases k
    · change max 0 (min (4 / 5) ((12 / 25 + 12 / 25) * 1 /
        (2 * 1 * (9 / 25 : ℝ) ^ (1 / 2 : ℝ)))) = 4 / 5
      rw [hpow9]; norm_num
    · change max 0 (min (4 / 5) ((12 / 25 + 12 / 25) * 1 /
        (2 * 1 * (16 / 25 : ℝ) ^ (1 / 2 : ℝ)))) = 3 / 5
      rw [hpow16]; norm_num
  have hminA_prune := fin2_prune_isMinOn_of_closedForm (12 / 25) 1 (1 / 2) (4 / 5) (7 / 5)
    (12 / 25) (by norm_num : (0 : ℝ) < 12 / 25) zero_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5)
    hn_pos (fun k ↦ Real.rpow_pos_of_pos (by fin_cases k <;> norm_num [qA]) _)
    (by norm_num : (0 : ℝ) ≤ 12 / 25) hpA
    (by rw [Fin.sum_univ_two]; norm_num [n, ρA])
    (by rw [Fin.sum_univ_two]; norm_num [n, ρA])
  have hpB : pruneClosedForm qB n (12 / 25) 1 (1 / 2) (4 / 5) (12 / 25) = ρB.ofLp := by
    ext k; rw [pruneClosedForm_def]; fin_cases k
    · change max 0 (min (4 / 5) ((12 / 25 + 12 / 25) * 1 /
        (2 * 1 * (16 / 25 : ℝ) ^ (1 / 2 : ℝ)))) = 3 / 5
      rw [hpow16]; norm_num
    · change max 0 (min (4 / 5) ((12 / 25 + 12 / 25) * 1 /
        (2 * 1 * (9 / 25 : ℝ) ^ (1 / 2 : ℝ)))) = 4 / 5
      rw [hpow9]; norm_num
  have hminB_prune := fin2_prune_isMinOn_of_closedForm (12 / 25) 1 (1 / 2) (4 / 5) (7 / 5)
    (12 / 25) (by norm_num : (0 : ℝ) < 12 / 25) zero_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5)
    hn_pos (fun k ↦ Real.rpow_pos_of_pos (by fin_cases k <;> norm_num [qB]) _)
    (by norm_num : (0 : ℝ) ≤ 12 / 25) hpB
    (by rw [Fin.sum_univ_two]; norm_num [n, ρB])
    (by rw [Fin.sum_univ_two]; norm_num [n, ρB])
  have hpos_prune :
      0 < quadPruneObj qB n (12 / 25) 1 (1 / 2) ρA -
        quadPruneObj qB n (12 / 25) 1 (1 / 2) ρB := by
    simp only [quadPruneObj_apply, Fin.sum_univ_two]
    have hq0 : qB 0 ^ (1 / 2 : ℝ) = 4 / 5 := by simpa [qB] using hpow16
    have hq1 : qB 1 ^ (1 / 2 : ℝ) = 3 / 5 := by simpa [qB] using hpow9
    rw [hq0, hq1]
    norm_num [n, ρA, ρB]
  have hreg_prune := prune_transfer_regret_le (by norm_num : (0 : ℝ) < 9 / 25)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5)
    hqA_box hqB_box hρA hρB hminA_prune
  exact ⟨hqA, hqB, heA, heB, hminA_alloc, hminB_alloc, hpos_alloc, hreg_alloc,
    hρA, hρB, hminA_prune, hminB_prune, hpos_prune, hreg_prune⟩

end Benchmarks

end Papers.arxiv_2603_00910
