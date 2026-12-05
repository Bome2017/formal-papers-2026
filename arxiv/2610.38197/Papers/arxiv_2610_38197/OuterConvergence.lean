module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Zhu, Xiaochen Zhang, Qingchun Hou,
   "Convex-SKM-Net: Low-Latency Block Halfspace Corrections for Neural Convex Constraint
   Satisfaction", arXiv:2610.38197 (v1), https://arxiv.org/abs/2610.38197. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38197.InnerLoop
public import PaperLib.Analysis.FormalizedPaper.FejerMonotone

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Outer Convergence, Slater Error Bound, Main Corollary, and Block-Dependent Rates

Formalizes the outer-iteration convergence theory of Convex-SKM-Net on finite-dimensional Euclidean
spaces (`EuclideanSpace ℝ (Fin q)`):

- **Native-to-normalized violation bridge**: `maxViolation_le_mul_sqrt_totalNormViolationSq` and
  `maxViolation_sq_le_mul_totalNormViolationSq` bounding `v(z) = max_i [h_i(z)]_+` by
  `max M ε * √Ψ(z)` (reducing to `M * √Ψ(z)` when `ε = 0`).
- **Fejér monotonicity of `outerIter`**: `outerIter_norm_sq_descent`,
  `outerIter_infDist_sq_descent`, and `isFejerMonotone_outerIter`.
- **General outer convergence (`cor:outer-general`)**: weighted descent, telescoping,
  best-iterate `O(K^{-1/2})` and positive-tolerance complexity bounds, full-sequence feasible-point
  convergence via compactness and Fejér monotonicity, linear rates under a normalized-residual
  error bound, and the standard `1 / L_B` top-`b` specialization
  (`outer_weighted_descent_and_best_iterate`, `outer_positive_tol_complexity`,
  `outer_tendsto_feasible`, `outer_linear_rate_of_error_bound`, `outer_general_standard_step`).
- **Slater error bound (`lem:slater-error-bound`)**:
  `slater_implies_normalized_residual_error_bound` and its norm-floor (`ε > 0`) specialization.
- **Main paper headline corollary (`cor:progress`)**: `main_convergence_and_slater_linear_rate`
  establishing feasible-point convergence, Slater linear rate with `0 < γ ≤ 1`, and fixed-point
  invariance of feasible starts.
- **Block-geometry linear rates (`cor:block-rate`) & Gershgorin outer rate constants**:
  `block_geometry_linear_rate`, `block_geometry_linear_rate_gershgorin`, and fixed top-`b`
  Gershgorin weight bounds (`gershgorin_topB_weight_ge_of_infNorm_le`,
  `gershgorin_topB_weight_ge_unit_rows`).

## Main declarations

- **Violation bridge**: `maxViolation_le_mul_sqrt_totalNormViolationSq`,
  `maxViolation_sq_le_mul_totalNormViolationSq`.
- **Fejér monotonicity**: `outerIter_norm_sq_descent`, `outerIter_infDist_sq_descent`,
  `isFejerMonotone_outerIter`.
- **General outer convergence**:
  `outer_weighted_descent_and_best_iterate`, `outer_positive_tol_complexity`,
  `outer_tendsto_feasible`, `outer_linear_rate_of_error_bound`, `outer_general_standard_step`.
- **Slater error bound**:
  `slater_implies_normalized_residual_error_bound`,
  `slater_implies_normalized_residual_error_bound_norm_floor`.
- **Main corollary**: `main_convergence_and_slater_linear_rate`.
- **Block geometry rates & Gershgorin constants**:
  `block_geometry_linear_rate`, `block_geometry_linear_rate_gershgorin`,
  `gershgorin_topB_weight_ge_of_infNorm_le`, `gershgorin_topB_weight_ge_unit_rows`,
  `gershgorin_topB_exact_infNorm`.

## Source correspondence

Formalizes `sections/05_theory.tex` and
`sections/app_a_theory.tex` Section `app:block-gain` (lines 246–332)
of `arXiv:2610.38197v1`:

- Violation bridge (`app_a_theory.tex` L276, L300, L302):
  `maxViolation_le_mul_sqrt_totalNormViolationSq`, `maxViolation_sq_le_mul_totalNormViolationSq`.
- `\label{cor:outer-general}` (`app_a_theory.tex` L258–284, L331):
  `outer_weighted_descent_and_best_iterate`, `outer_positive_tol_complexity`,
  `outer_tendsto_feasible`, `outer_linear_rate_of_error_bound`, `outer_general_standard_step`.
- `\label{lem:slater-error-bound}` (`app_a_theory.tex` L286–302):
  `slater_implies_normalized_residual_error_bound`,
  `slater_implies_normalized_residual_error_bound_norm_floor`.
- `\label{cor:progress}` (`05_theory.tex` L21–31): `main_convergence_and_slater_linear_rate`.
- `\label{cor:block-rate}` & Gershgorin constants (`app_a_theory.tex` L306–328):
  `block_geometry_linear_rate`, `block_geometry_linear_rate_gershgorin`,
  `gershgorin_topB_weight_ge_of_infNorm_le`, `gershgorin_topB_weight_ge_unit_rows`,
  `gershgorin_topB_exact_infNorm`.

## Formalization Notes

None.
-/

public section

open Filter Set BigOperators Matrix Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2610_38197

/-! ### 1. Violated-Row Subgradient Bound and Native Violation Bridge -/

section ViolationBridge

variable {q m : ℕ}

private lemma pos_violation_le_mul_normViolation {ε M : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z : EuclideanSpace ℝ (Fin q)}
    (hM : 0 ≤ M) (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ i, a i ∈ Optimization.hilbertSubdiff (h i) z)
    (hMbound : ∀ i, 0 < h i z → ‖a i‖ ≤ M) (i : Fin m) :
    max (0 : ℝ) (h i z) ≤ max M ε * normViolation ε h a z i := by
  by_cases hpos : 0 < h i z
  · have ha0 : a i ≠ 0 := subgradient_ne_zero_of_pos hpos (hsub i) hne
    have hden_pos : 0 < normDenom ε (a i) := normDenom_pos_of_ne_zero ε ha0
    have hden_le : normDenom ε (a i) ≤ max M ε := by
      rw [normDenom_def]
      exact max_le_max (hMbound i hpos) le_rfl
    have hres_pos : 0 < normalizedResidual ε (h i z) (a i) := by
      rw [normalizedResidual_of_pos (h i z) hden_pos]
      exact div_pos hpos hden_pos
    have hδ_eq : normViolation ε h a z i = h i z / normDenom ε (a i) := by
      rw [normViolation_def, max_eq_right hres_pos.le, normalizedResidual_of_pos (h i z) hden_pos]
    rw [max_eq_right hpos.le, hδ_eq]
    calc
      h i z = normDenom ε (a i) * (h i z / normDenom ε (a i)) :=
        (mul_div_cancel₀ (h i z) hden_pos.ne').symm
      _ ≤ max M ε * (h i z / normDenom ε (a i)) :=
        mul_le_mul_of_nonneg_right hden_le (div_nonneg hpos.le hden_pos.le)
  · push Not at hpos
    rw [max_eq_left hpos]
    exact mul_nonneg (hM.trans (le_max_left M ε)) (normViolation_nonneg ε h a z i)

/-- **Native violation squared bound**: under violated-row subgradient bound `M ≥ 0` and norm
floor `ε`, `v(z)² ≤ (max M ε)² * Ψ(z)`. When `ε = 0`, `max M 0 = M` yields `v(z)² ≤ M² Ψ(z)`. -/
theorem maxViolation_sq_le_mul_totalNormViolationSq {ε M : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z : EuclideanSpace ℝ (Fin q)}
    (hM : 0 ≤ M) (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ i, a i ∈ Optimization.hilbertSubdiff (h i) z)
    (hMbound : ∀ i, 0 < h i z → ‖a i‖ ≤ M) :
    (maxViolation h z) ^ 2 ≤ (max M ε) ^ 2 * totalNormViolationSq ε h a z := by
  have hrow_sq : ∀ i : Fin m, (max (0 : ℝ) (h i z)) ^ 2 ≤
      (max M ε) ^ 2 * totalNormViolationSq ε h a z := fun i ↦ by
    have hi := pos_violation_le_mul_normViolation (ε := ε) hM hne hsub hMbound i
    have hsq := pow_le_pow_left₀ (le_max_left 0 (h i z)) hi 2
    rw [mul_pow] at hsq
    have hsingle : (normViolation ε h a z i) ^ 2 ≤ totalNormViolationSq ε h a z := by
      rw [totalNormViolationSq_def]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact hsq.trans (mul_le_mul_of_nonneg_left hsingle (sq_nonneg _))
  rw [maxViolation_def]
  split_ifs with hm
  · obtain ⟨i0, _, hi0_eq⟩ :=
      Finset.exists_mem_eq_sup' hm (fun i : Fin m ↦ max (0 : ℝ) (h i z))
    rw [hi0_eq]
    exact hrow_sq i0
  · rw [zero_pow (by norm_num)]
    exact mul_nonneg (sq_nonneg _) (totalNormViolationSq_nonneg ε h a z)

/-- **Native violation square-root bound**: under violated-row subgradient bound `M ≥ 0` and norm
floor `ε`, `v(z) ≤ (max M ε) * √Ψ(z)`. When `ε = 0`, `max M 0 = M` yields `v(z) ≤ M √Ψ(z)`. -/
theorem maxViolation_le_mul_sqrt_totalNormViolationSq {ε M : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z : EuclideanSpace ℝ (Fin q)}
    (hM : 0 ≤ M) (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ i, a i ∈ Optimization.hilbertSubdiff (h i) z)
    (hMbound : ∀ i, 0 < h i z → ‖a i‖ ≤ M) :
    maxViolation h z ≤ max M ε * Real.sqrt (totalNormViolationSq ε h a z) := by
  have hMeff : 0 ≤ max M ε := hM.trans (le_max_left M ε)
  have hsq := maxViolation_sq_le_mul_totalNormViolationSq (ε := ε) hM hne hsub hMbound
  calc
    maxViolation h z = Real.sqrt ((maxViolation h z) ^ 2) :=
      (Real.sqrt_sq (maxViolation_nonneg h z)).symm
    _ ≤ Real.sqrt ((max M ε) ^ 2 * totalNormViolationSq ε h a z) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((max M ε) ^ 2) * Real.sqrt (totalNormViolationSq ε h a z) :=
      Real.sqrt_mul (sq_nonneg _) _
    _ = max M ε * Real.sqrt (totalNormViolationSq ε h a z) := by rw [Real.sqrt_sq hMeff]

end ViolationBridge

/-! ### 2. Fejér Monotonicity and One-Step Descent of `outerIter` -/

section OuterFejerMonotonicity

variable {q m b : ℕ}

/-- Pointwise squared-distance descent of one outer step `z^{k+1} = outerStep ... (z^k)`:
`‖z^{k+1} - z⋆‖² ≤ ‖z^k - z⋆‖² - C_k` with `0 ≤ C_k` for every `z⋆ ∈ Ω`. -/
theorem outerIter_norm_sq_descent [NeZero b] {ε : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {select : ℕ → ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {stepSize : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ}
    {depth : ℕ → ℕ → ℕ} {S : ℕ → ℕ} {z0 : EuclideanSpace ℝ (Fin q)}
    (hsub : ∀ k i, a i (outerIter ε h a select stepSize depth S z0 k) ∈
      Optimization.hilbertSubdiff (h i) (outerIter ε h a select stepSize depth S z0 k))
    (hsafe : ∀ k, ∀ t < S k,
      let zk := outerIter ε h a select stepSize depth S z0 k
      let U := innerStepMatrix (fullRowMatrix ε (fun i ↦ a i zk))
        (fullResidual ε h (fun i ↦ a i zk) zk) zk (select k) (stepSize k) (depth k) (fun _ ↦ 1) t
      gramMatrix U ≠ 0 → 0 < stepSize k t U ∧ stepSize k t U < 2 / gramMaxEig U)
    {zStar : EuclideanSpace ℝ (Fin q)} (hzStar : zStar ∈ feasibleSet h) (k : ℕ) :
    let z := outerIter ε h a select stepSize depth S z0
    let Ck := innerProgressSum (fullRowMatrix ε (fun i ↦ a i (z k)))
      (fullResidual ε h (fun i ↦ a i (z k)) (z k)) (z k) (select k) (stepSize k) (depth k)
      (fun _ ↦ 1) (S k)
    0 ≤ Ck ∧ ‖z (k + 1) - zStar‖ ^ 2 ≤ ‖z k - zStar‖ ^ 2 - Ck := by
  dsimp only
  set z := outerIter ε h a select stepSize depth S z0
  set Ubar := fullRowMatrix ε (fun i ↦ a i (z k))
  set sbar := fullResidual ε h (fun i ↦ a i (z k)) (z k)
  have hdesc := inner_composition_descent (S k) (fullRowMatrix_containment ε (hsub k) hzStar)
    (hsafe k)
  have hC_nn : 0 ≤ innerProgressSum Ubar sbar (z k) (select k) (stepSize k) (depth k)
      (fun _ ↦ 1) (S k) := by
    rw [innerProgressSum_def]
    exact Finset.sum_nonneg fun t ht ↦ hdesc.1 t (Finset.mem_range.mp ht)
  refine ⟨hC_nn, ?_⟩
  rw [show z (k + 1) = outerStep ε h a (select k) (stepSize k) (depth k) (S k) (z k) from
    outerIter_succ _ _ _ _ _ _ _ _ _, outerStep_def]
  exact hdesc.2

/-- Distance-to-feasible-set squared descent across an outer step with `S k ≥ 1`:
`c_{k,0} ≤ C_k ≤ d_k²` and `d_{k+1}² ≤ d_k² - C_k ≤ d_k² - c_{k,0}`. -/
theorem outerIter_infDist_sq_descent [NeZero b] {ε : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {select : ℕ → ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {stepSize : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ}
    {depth : ℕ → ℕ → ℕ} {S : ℕ → ℕ} {z0 : EuclideanSpace ℝ (Fin q)}
    (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ k i, a i (outerIter ε h a select stepSize depth S z0 k) ∈
      Optimization.hilbertSubdiff (h i) (outerIter ε h a select stepSize depth S z0 k))
    (hsafe : ∀ k, ∀ t < S k,
      let zk := outerIter ε h a select stepSize depth S z0 k
      let U := innerStepMatrix (fullRowMatrix ε (fun i ↦ a i zk))
        (fullResidual ε h (fun i ↦ a i zk) zk) zk (select k) (stepSize k) (depth k) (fun _ ↦ 1) t
      gramMatrix U ≠ 0 → 0 < stepSize k t U ∧ stepSize k t U < 2 / gramMaxEig U)
    (hS : ∀ k, 1 ≤ S k) (k : ℕ) :
    let z := outerIter ε h a select stepSize depth S z0
    let Ubar := fullRowMatrix ε (fun i ↦ a i (z k))
    let sbar := fullResidual ε h (fun i ↦ a i (z k)) (z k)
    let ck := innerStepProgress Ubar sbar (z k) (select k) (stepSize k) (depth k) (fun _ ↦ 1) 0
    let Ck := innerProgressSum Ubar sbar (z k) (select k) (stepSize k) (depth k) (fun _ ↦ 1) (S k)
    ck ≤ Ck ∧ Ck ≤ (Metric.infDist (z k) (feasibleSet h)) ^ 2 ∧
      (Metric.infDist (z (k + 1)) (feasibleSet h)) ^ 2 ≤
        (Metric.infDist (z k) (feasibleSet h)) ^ 2 - Ck ∧
      (Metric.infDist (z (k + 1)) (feasibleSet h)) ^ 2 ≤
        (Metric.infDist (z k) (feasibleSet h)) ^ 2 - ck := by
  dsimp only
  set z := outerIter ε h a select stepSize depth S z0
  have hres := innerProgress_zero_le_sum_le_infDist_sq (hS k) hne
    (fun zStar hzStar ↦ fullRowMatrix_containment ε (hsub k) hzStar) (hsafe k)
  dsimp only at hres
  rw [show z (k + 1) = innerLoop (fullRowMatrix ε (fun i ↦ a i (z k)))
    (fullResidual ε h (fun i ↦ a i (z k)) (z k)) (z k) (select k) (stepSize k) (depth k) (S k) by
      rw [show z (k + 1) = outerStep ε h a (select k) (stepSize k) (depth k) (S k) (z k) from
        outerIter_succ _ _ _ _ _ _ _ _ _, outerStep_def]]
  exact ⟨hres.1, hres.2.1, hres.2.2, by linarith [hres.1, hres.2.2]⟩

/-- **Fejér monotonicity of `outerIter`**: under subgradient validity and safe PGD step sizes on
nonzero blocks, the outer iterate sequence `z = outerIter ...` is Fejér monotone with respect to
`feasibleSet h`. -/
theorem isFejerMonotone_outerIter [NeZero b] {ε : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {select : ℕ → ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {stepSize : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ}
    {depth : ℕ → ℕ → ℕ} {S : ℕ → ℕ} {z0 : EuclideanSpace ℝ (Fin q)}
    (hsub : ∀ k i, a i (outerIter ε h a select stepSize depth S z0 k) ∈
      Optimization.hilbertSubdiff (h i) (outerIter ε h a select stepSize depth S z0 k))
    (hsafe : ∀ k, ∀ t < S k,
      let zk := outerIter ε h a select stepSize depth S z0 k
      let U := innerStepMatrix (fullRowMatrix ε (fun i ↦ a i zk))
        (fullResidual ε h (fun i ↦ a i zk) zk) zk (select k) (stepSize k) (depth k) (fun _ ↦ 1) t
      gramMatrix U ≠ 0 → 0 < stepSize k t U ∧ stepSize k t U < 2 / gramMaxEig U) :
    Metric.IsFejerMonotone (feasibleSet h) (outerIter ε h a select stepSize depth S z0) := by
  rw [Metric.isFejerMonotone_iff]
  intro zStar hzStar k
  obtain ⟨hC_nn, hdesc⟩ := outerIter_norm_sq_descent hsub hsafe hzStar k
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖outerIter ε h a select stepSize depth S z0 (k + 1) - zStar‖ ^ 2 ≤
      ‖outerIter ε h a select stepSize depth S z0 k - zStar‖ ^ 2 := by linarith
  calc
    ‖outerIter ε h a select stepSize depth S z0 (k + 1) - zStar‖
        = Real.sqrt (‖outerIter ε h a select stepSize depth S z0 (k + 1) - zStar‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖outerIter ε h a select stepSize depth S z0 k - zStar‖ ^ 2) :=
          Real.sqrt_le_sqrt hsq
    _ = ‖outerIter ε h a select stepSize depth S z0 k - zStar‖ := Real.sqrt_sq (norm_nonneg _)

end OuterFejerMonotonicity

/-! ### 3. Corollary `cor:outer-general` — General Outer Convergence and Linear Rates -/

section OuterGeneral

variable {q m b : ℕ}

/-- **Corollary `cor:outer-general` (weighted descent, telescoping, and best-iterate bound)**:
given first-block progress weights `w k ≥ 0` with `w k * Ψ_k ≤ c_{k,0}`, the outer iterates satisfy
`d_{k+1}² ≤ d_k² - w_k Ψ_k`, `∑_{k<K} w_k Ψ_k ≤ d_0²`, and the weighted best-iterate bound
`min_{k<K} v_k ≤ (max M ε) d_0 / √(∑_{k<K} w_k)`. -/
theorem outer_weighted_descent_and_best_iterate [NeZero b] {ε M : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {select : ℕ → ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {stepSize : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ}
    {depth : ℕ → ℕ → ℕ} {S : ℕ → ℕ} {z0 : EuclideanSpace ℝ (Fin q)} {w : ℕ → ℝ}
    (hM : 0 ≤ M) (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ k i, a i (outerIter ε h a select stepSize depth S z0 k) ∈
      Optimization.hilbertSubdiff (h i) (outerIter ε h a select stepSize depth S z0 k))
    (hMbound : ∀ k i, 0 < h i (outerIter ε h a select stepSize depth S z0 k) →
      ‖a i (outerIter ε h a select stepSize depth S z0 k)‖ ≤ M)
    (hsafe : ∀ k, ∀ t < S k,
      let zk := outerIter ε h a select stepSize depth S z0 k
      let U := innerStepMatrix (fullRowMatrix ε (fun i ↦ a i zk))
        (fullResidual ε h (fun i ↦ a i zk) zk) zk (select k) (stepSize k) (depth k) (fun _ ↦ 1) t
      gramMatrix U ≠ 0 → 0 < stepSize k t U ∧ stepSize k t U < 2 / gramMaxEig U)
    (hS : ∀ k, 1 ≤ S k) (hw_nn : ∀ k, 0 ≤ w k)
    (hw_prog : ∀ k,
      let zk := outerIter ε h a select stepSize depth S z0 k
      w k * totalNormViolationSq ε h (fun i ↦ a i zk) zk ≤
        innerStepProgress (fullRowMatrix ε (fun i ↦ a i zk))
          (fullResidual ε h (fun i ↦ a i zk) zk) zk (select k) (stepSize k) (depth k)
          (fun _ ↦ 1) 0) :
    let z := outerIter ε h a select stepSize depth S z0
    let d := fun k ↦ Metric.infDist (z k) (feasibleSet h)
    let Ψ := fun k ↦ totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k)
    let v := fun k ↦ maxViolation h (z k)
    (∀ k, (d (k + 1)) ^ 2 ≤ (d k) ^ 2 - w k * Ψ k) ∧
    (∀ K, ∑ k ∈ Finset.range K, w k * Ψ k ≤ (d 0) ^ 2) ∧
    (∀ (K : ℕ) (hK : 1 ≤ K), 0 < ∑ k ∈ Finset.range K, w k →
      Finset.inf' (Finset.range K)
        (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hK)) v ≤
          max M ε * d 0 / Real.sqrt (∑ k ∈ Finset.range K, w k)) := by
  dsimp only
  set z := outerIter ε h a select stepSize depth S z0
  set d := fun k ↦ Metric.infDist (z k) (feasibleSet h)
  set Ψ := fun k ↦ totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k)
  set v := fun k ↦ maxViolation h (z k)
  have hdesc : ∀ k, (d (k + 1)) ^ 2 ≤ (d k) ^ 2 - w k * Ψ k := fun k ↦ by
    have hd := (outerIter_infDist_sq_descent hne hsub hsafe hS k).2.2.2
    linarith [hw_prog k]
  have htel : ∀ K, ∑ k ∈ Finset.range K, w k * Ψ k ≤ (d 0) ^ 2 := fun K ↦ by
    calc
      ∑ k ∈ Finset.range K, w k * Ψ k
          ≤ ∑ k ∈ Finset.range K, ((d k) ^ 2 - (d (k + 1)) ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ by linarith [hdesc k]
      _ = (d 0) ^ 2 - (d K) ^ 2 := Finset.sum_range_sub' (fun k ↦ (d k) ^ 2) K
      _ ≤ (d 0) ^ 2 := by linarith [sq_nonneg (d K)]
  refine ⟨hdesc, htel, fun K hK hWpos ↦ ?_⟩
  set hneK : (Finset.range K).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hK)
  set vmin := Finset.inf' (Finset.range K) hneK v
  have hvmin_nn : 0 ≤ vmin := by
    obtain ⟨k0, _, hk0⟩ := Finset.exists_mem_eq_inf' hneK v
    rw [show vmin = v k0 from hk0]
    exact maxViolation_nonneg h (z k0)
  have hMeff_nn : 0 ≤ max M ε := hM.trans (le_max_left M ε)
  have hvmin_sq_mul : vmin ^ 2 * ∑ k ∈ Finset.range K, w k ≤ (max M ε * d 0) ^ 2 := by
    calc
      vmin ^ 2 * ∑ k ∈ Finset.range K, w k
          = ∑ k ∈ Finset.range K, w k * vmin ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ ≤ ∑ k ∈ Finset.range K, w k * (v k) ^ 2 :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hvmin_nn (Finset.inf'_le v hk) 2) (hw_nn k)
      _ ≤ ∑ k ∈ Finset.range K, w k * ((max M ε) ^ 2 * Ψ k) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (maxViolation_sq_le_mul_totalNormViolationSq hM hne (hsub k) (hMbound k)) (hw_nn k)
      _ = (max M ε) ^ 2 * ∑ k ∈ Finset.range K, w k * Ψ k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (max M ε) ^ 2 * (d 0) ^ 2 := mul_le_mul_of_nonneg_left (htel K) (sq_nonneg _)
      _ = (max M ε * d 0) ^ 2 := by ring
  have hsqrt_pos : 0 < Real.sqrt (∑ k ∈ Finset.range K, w k) := Real.sqrt_pos.mpr hWpos
  rw [le_div_iff₀ hsqrt_pos]
  calc
    vmin * Real.sqrt (∑ k ∈ Finset.range K, w k)
        = Real.sqrt ((vmin * Real.sqrt (∑ k ∈ Finset.range K, w k)) ^ 2) :=
          (Real.sqrt_sq (mul_nonneg hvmin_nn hsqrt_pos.le)).symm
    _ ≤ Real.sqrt ((max M ε * d 0) ^ 2) := by
          rw [mul_pow, Real.sq_sqrt hWpos.le]; exact Real.sqrt_le_sqrt hvmin_sq_mul
    _ = max M ε * d 0 := Real.sqrt_sq (mul_nonneg hMeff_nn Metric.infDist_nonneg)

/-- **Uniform `O(K^{-1/2})` best-iterate bound and positive-tolerance complexity
(`app_a_theory.tex` L269, L331)**: when `w k ≥ wUnder > 0`, for every `K ≥ 1`,
`min_{k<K} v_k ≤ (max M ε) d_0 / √(K wUnder)`, and whenever `(max M ε * d_0)² ≤ K wUnder tol²`
with `tol > 0`, some iterate `k < K` achieves `v_k ≤ tol`. -/
theorem outer_positive_tol_complexity [NeZero b] {ε M wUnder : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {select : ℕ → ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {stepSize : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ}
    {depth : ℕ → ℕ → ℕ} {S : ℕ → ℕ} {z0 : EuclideanSpace ℝ (Fin q)} {w : ℕ → ℝ}
    (hM : 0 ≤ M) (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ k i, a i (outerIter ε h a select stepSize depth S z0 k) ∈
      Optimization.hilbertSubdiff (h i) (outerIter ε h a select stepSize depth S z0 k))
    (hMbound : ∀ k i, 0 < h i (outerIter ε h a select stepSize depth S z0 k) →
      ‖a i (outerIter ε h a select stepSize depth S z0 k)‖ ≤ M)
    (hsafe : ∀ k, ∀ t < S k,
      let zk := outerIter ε h a select stepSize depth S z0 k
      let U := innerStepMatrix (fullRowMatrix ε (fun i ↦ a i zk))
        (fullResidual ε h (fun i ↦ a i zk) zk) zk (select k) (stepSize k) (depth k) (fun _ ↦ 1) t
      gramMatrix U ≠ 0 → 0 < stepSize k t U ∧ stepSize k t U < 2 / gramMaxEig U)
    (hS : ∀ k, 1 ≤ S k) (hw_pos : 0 < wUnder) (hw_ge : ∀ k, wUnder ≤ w k)
    (hw_prog : ∀ k,
      let zk := outerIter ε h a select stepSize depth S z0 k
      w k * totalNormViolationSq ε h (fun i ↦ a i zk) zk ≤
        innerStepProgress (fullRowMatrix ε (fun i ↦ a i zk))
          (fullResidual ε h (fun i ↦ a i zk) zk) zk (select k) (stepSize k) (depth k)
          (fun _ ↦ 1) 0) :
    let z := outerIter ε h a select stepSize depth S z0
    let d0 := Metric.infDist z0 (feasibleSet h)
    let v := fun k ↦ maxViolation h (z k)
    (∀ (K : ℕ) (hK : 1 ≤ K),
      Finset.inf' (Finset.range K)
        (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hK)) v ≤
          max M ε * d0 / Real.sqrt ((K : ℝ) * wUnder)) ∧
    (∀ {tol : ℝ} {K : ℕ}, 0 < tol → 1 ≤ K →
      (max M ε * d0) ^ 2 ≤ (K : ℝ) * wUnder * tol ^ 2 →
      ∃ k < K, v k ≤ tol) := by
  dsimp only
  set z := outerIter ε h a select stepSize depth S z0
  set d0 := Metric.infDist z0 (feasibleSet h)
  set v := fun k ↦ maxViolation h (z k)
  have hgen := (outer_weighted_descent_and_best_iterate hM hne hsub hMbound hsafe hS
    (fun k ↦ hw_pos.le.trans (hw_ge k)) hw_prog).2.2
  have hbest : ∀ (K : ℕ) (hK : 1 ≤ K),
      Finset.inf' (Finset.range K)
        (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hK)) v ≤
          max M ε * d0 / Real.sqrt ((K : ℝ) * wUnder) := fun K hK ↦ by
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
    have hKw_pos : 0 < (K : ℝ) * wUnder := mul_pos hKpos hw_pos
    have hsum_ge : (K : ℝ) * wUnder ≤ ∑ k ∈ Finset.range K, w k := by
      calc
        (K : ℝ) * wUnder = ∑ _k ∈ Finset.range K, wUnder := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range K, w k := Finset.sum_le_sum fun k _ ↦ hw_ge k
    have hle := hgen K hK (hKw_pos.trans_le hsum_ge)
    dsimp only at hle
    rw [outerIter_zero] at hle
    have hnum_nn : 0 ≤ max M ε * d0 :=
      mul_nonneg (hM.trans (le_max_left M ε)) Metric.infDist_nonneg
    exact hle.trans (div_le_div_of_nonneg_left hnum_nn (Real.sqrt_pos.mpr hKw_pos)
      (Real.sqrt_le_sqrt hsum_ge))
  refine ⟨hbest, fun {tol K} htol hK hbound ↦ ?_⟩
  set hneK : (Finset.range K).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hK)
  obtain ⟨k0, hk0_mem, hk0_eq⟩ := Finset.exists_mem_eq_inf' hneK v
  refine ⟨k0, Finset.mem_range.mp hk0_mem, ?_⟩
  change v k0 ≤ tol
  rw [← hk0_eq]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hKw_pos : 0 < (K : ℝ) * wUnder := mul_pos hKpos hw_pos
  have hnum_nn : 0 ≤ max M ε * d0 :=
    mul_nonneg (hM.trans (le_max_left M ε)) Metric.infDist_nonneg
  have hdiv_le : max M ε * d0 / Real.sqrt ((K : ℝ) * wUnder) ≤ tol := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hKw_pos)]
    have hrhs_nn : 0 ≤ tol * Real.sqrt ((K : ℝ) * wUnder) :=
      mul_nonneg htol.le (Real.sqrt_nonneg _)
    have hsq_rhs : (tol * Real.sqrt ((K : ℝ) * wUnder)) ^ 2 = (K : ℝ) * wUnder * tol ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hKw_pos.le, mul_comm (tol ^ 2)]
    calc
      max M ε * d0 = Real.sqrt ((max M ε * d0) ^ 2) := (Real.sqrt_sq hnum_nn).symm
      _ ≤ Real.sqrt ((tol * Real.sqrt ((K : ℝ) * wUnder)) ^ 2) := by
            rw [hsq_rhs]; exact Real.sqrt_le_sqrt hbound
      _ = tol * Real.sqrt ((K : ℝ) * wUnder) := Real.sqrt_sq hrhs_nn
  exact (hbest K hK).trans hdiv_le

/-- **Full-sequence feasible-point convergence (`cor:outer-general`, `app_a_theory.tex` L281)**:
when every `h_i` is convex on `ℝ^q`, `Ω` is nonempty, subgradients are bounded by `M` on violated
rows, and first-block progress satisfies `w k * Ψ_k ≤ c_{k,0}` with `w k ≥ wUnder > 0`, the full
outer sequence `z k` converges to a feasible point `z⋆ ∈ Ω`. -/
theorem outer_tendsto_feasible [NeZero b] {ε M wUnder : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {select : ℕ → ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {stepSize : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ}
    {depth : ℕ → ℕ → ℕ} {S : ℕ → ℕ} {z0 : EuclideanSpace ℝ (Fin q)} {w : ℕ → ℝ}
    (hM : 0 ≤ M) (hconv : ∀ i, ConvexOn ℝ Set.univ (h i)) (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ k i, a i (outerIter ε h a select stepSize depth S z0 k) ∈
      Optimization.hilbertSubdiff (h i) (outerIter ε h a select stepSize depth S z0 k))
    (hMbound : ∀ k i, 0 < h i (outerIter ε h a select stepSize depth S z0 k) →
      ‖a i (outerIter ε h a select stepSize depth S z0 k)‖ ≤ M)
    (hsafe : ∀ k, ∀ t < S k,
      let zk := outerIter ε h a select stepSize depth S z0 k
      let U := innerStepMatrix (fullRowMatrix ε (fun i ↦ a i zk))
        (fullResidual ε h (fun i ↦ a i zk) zk) zk (select k) (stepSize k) (depth k) (fun _ ↦ 1) t
      gramMatrix U ≠ 0 → 0 < stepSize k t U ∧ stepSize k t U < 2 / gramMaxEig U)
    (hS : ∀ k, 1 ≤ S k) (hw_pos : 0 < wUnder) (hw_ge : ∀ k, wUnder ≤ w k)
    (hw_prog : ∀ k,
      let zk := outerIter ε h a select stepSize depth S z0 k
      w k * totalNormViolationSq ε h (fun i ↦ a i zk) zk ≤
        innerStepProgress (fullRowMatrix ε (fun i ↦ a i zk))
          (fullResidual ε h (fun i ↦ a i zk) zk) zk (select k) (stepSize k) (depth k)
          (fun _ ↦ 1) 0) :
    ∃ zStar ∈ feasibleSet h,
      Tendsto (outerIter ε h a select stepSize depth S z0) atTop (𝓝 zStar) := by
  set z := outerIter ε h a select stepSize depth S z0
  set Ψ := fun k ↦ totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k)
  set v := fun k ↦ maxViolation h (z k)
  have htel := (outer_weighted_descent_and_best_iterate hM hne hsub hMbound hsafe hS
    (fun k ↦ hw_pos.le.trans (hw_ge k)) hw_prog).2.1
  have hsum_Ψ : Summable Ψ := by
    refine summable_of_sum_range_le (fun k ↦ totalNormViolationSq_nonneg ε h _ (z k))
      (c := (Metric.infDist (z 0) (feasibleSet h)) ^ 2 / wUnder) fun K ↦ ?_
    rw [le_div_iff₀ hw_pos, Finset.sum_mul]
    calc
      ∑ k ∈ Finset.range K, Ψ k * wUnder
          ≤ ∑ k ∈ Finset.range K, w k * Ψ k := Finset.sum_le_sum fun k _ ↦ by
            rw [mul_comm (Ψ k) wUnder]
            exact mul_le_mul_of_nonneg_right (hw_ge k) (totalNormViolationSq_nonneg ε h _ (z k))
      _ ≤ (Metric.infDist (z 0) (feasibleSet h)) ^ 2 := htel K
  have hv_zero : Tendsto v atTop (𝓝 0) := by
    have hupper : Tendsto (fun k ↦ max M ε * Real.sqrt (Ψ k)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun k ↦ Real.sqrt (Ψ k)) atTop (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hsum_Ψ.tendsto_atTop_zero
      rw [Real.sqrt_zero] at hsq
      simpa only [mul_zero] using hsq.const_mul (max M ε)
    exact squeeze_zero (fun k ↦ maxViolation_nonneg h (z k))
      (fun k ↦ maxViolation_le_mul_sqrt_totalNormViolationSq hM hne (hsub k) (hMbound k)) hupper
  have hfejer : Metric.IsFejerMonotone (feasibleSet h) z := isFejerMonotone_outerIter hsub hsafe
  rcases hne with ⟨z0_feas, hz0_feas⟩
  have hball_mem : ∀ k, z k ∈ Metric.closedBall z0_feas (dist (z 0) z0_feas) := fun k ↦
    Metric.mem_closedBall.mpr (hfejer.dist_le_of_le hz0_feas (Nat.zero_le k))
  obtain ⟨zStar, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall z0_feas (dist (z 0) z0_feas)).tendsto_subseq hball_mem
  have hzStar_mem : zStar ∈ feasibleSet h := by
    rw [mem_feasibleSet_iff]
    intro i
    have hcont_i : Continuous (h i) := continuousOn_univ.mp ((hconv i).continuousOn isOpen_univ)
    exact le_of_tendsto_of_tendsto ((hcont_i.tendsto zStar).comp hφ_lim)
      (hv_zero.comp hφ_mono.tendsto_atTop) (Eventually.of_forall fun n ↦
        (le_max_right (0 : ℝ) (h i (z (φ n)))).trans (max_zero_le_maxViolation h (z (φ n)) i))
  obtain ⟨l, _, hl⟩ := hfejer.exists_tendsto_dist hzStar_mem
  have hl0 : l = 0 := tendsto_nhds_unique (hl.comp hφ_mono.tendsto_atTop)
    (tendsto_iff_dist_tendsto_zero.mp hφ_lim)
  rw [hl0] at hl
  exact ⟨zStar, hzStar_mem, tendsto_iff_dist_tendsto_zero.mpr hl⟩

/-- **Linear convergence under a normalized-residual error bound (`cor:outer-general`,
`app_a_theory.tex` L269–284)**: if `d_k² ≤ κ₂² Ψ_k`, `w k * Ψ_k ≤ c_{k,0}`, and
`0 < wUnder ≤ w k`, then for every infeasible prefix `∀ k < K, 0 < Ψ_k`, all factors
`1 - w_k / κ₂²` are nonnegative and `d_K² ≤ d_0² ∏_{k<K} (1 - w_k / κ₂²)` with
`d_0² ∏_{k<K} (1 - w_k / κ₂²) ≤ (1 - wUnder / κ₂²)^K d_0²`, `d_K = 0` after any step
with `Ψ_k = 0`, and unconditionally `d_K² ≤ (1 - wUnder / κ₂²)^K d_0²` for every `K`. -/
theorem outer_linear_rate_of_error_bound [NeZero b] {ε κ2 wUnder : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {select : ℕ → ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {stepSize : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ}
    {depth : ℕ → ℕ → ℕ} {S : ℕ → ℕ} {z0 : EuclideanSpace ℝ (Fin q)} {w : ℕ → ℝ}
    (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ k i, a i (outerIter ε h a select stepSize depth S z0 k) ∈
      Optimization.hilbertSubdiff (h i) (outerIter ε h a select stepSize depth S z0 k))
    (hsafe : ∀ k, ∀ t < S k,
      let zk := outerIter ε h a select stepSize depth S z0 k
      let U := innerStepMatrix (fullRowMatrix ε (fun i ↦ a i zk))
        (fullResidual ε h (fun i ↦ a i zk) zk) zk (select k) (stepSize k) (depth k) (fun _ ↦ 1) t
      gramMatrix U ≠ 0 → 0 < stepSize k t U ∧ stepSize k t U < 2 / gramMaxEig U)
    (hS : ∀ k, 1 ≤ S k) (hκ2 : 0 < κ2)
    (hEB : ∀ k,
      let zk := outerIter ε h a select stepSize depth S z0 k
      (Metric.infDist zk (feasibleSet h)) ^ 2 ≤
        κ2 ^ 2 * totalNormViolationSq ε h (fun i ↦ a i zk) zk)
    (hw_pos : 0 < wUnder) (hw_ge : ∀ k, wUnder ≤ w k)
    (hw_prog : ∀ k,
      let zk := outerIter ε h a select stepSize depth S z0 k
      w k * totalNormViolationSq ε h (fun i ↦ a i zk) zk ≤
        innerStepProgress (fullRowMatrix ε (fun i ↦ a i zk))
          (fullResidual ε h (fun i ↦ a i zk) zk) zk (select k) (stepSize k) (depth k)
          (fun _ ↦ 1) 0) :
    let z := outerIter ε h a select stepSize depth S z0
    let d := fun k ↦ Metric.infDist (z k) (feasibleSet h)
    let Ψ := fun k ↦ totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k)
    (∀ k, 0 < Ψ k → 0 ≤ 1 - w k / κ2 ^ 2) ∧
    (∀ K, (∀ k < K, 0 < Ψ k) →
      (d K) ^ 2 ≤ (d 0) ^ 2 * ∏ k ∈ Finset.range K, (1 - w k / κ2 ^ 2) ∧
      (d 0) ^ 2 * ∏ k ∈ Finset.range K, (1 - w k / κ2 ^ 2) ≤
        (1 - wUnder / κ2 ^ 2) ^ K * (d 0) ^ 2) ∧
    (∀ K, (∃ k < K, Ψ k = 0) → d K = 0) ∧
    (∀ K, (d K) ^ 2 ≤ (1 - wUnder / κ2 ^ 2) ^ K * (d 0) ^ 2) := by
  dsimp only
  set z := outerIter ε h a select stepSize depth S z0
  set d := fun k ↦ Metric.infDist (z k) (feasibleSet h)
  set Ψ := fun k ↦ totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k)
  have hκ2_sq_pos : 0 < κ2 ^ 2 := sq_pos_of_pos hκ2
  have hw_le_κ2 : ∀ k, 0 < Ψ k → w k ≤ κ2 ^ 2 := fun k hΨpos ↦ by
    have hstep := outerIter_infDist_sq_descent hne hsub hsafe hS k
    have hmul : w k * Ψ k ≤ κ2 ^ 2 * Ψ k := by linarith [hw_prog k, hstep.1, hstep.2.1, hEB k]
    exact le_of_mul_le_mul_right hmul hΨpos
  have hfac_nn : ∀ k, 0 < Ψ k → 0 ≤ 1 - w k / κ2 ^ 2 := fun k hΨpos ↦
    sub_nonneg.mpr ((div_le_one hκ2_sq_pos).mpr (hw_le_κ2 k hΨpos))
  have hanti : Antitone (fun k ↦ (d k) ^ 2) := antitone_nat_of_succ_le fun k ↦ by
    have hk := outerIter_infDist_sq_descent hne hsub hsafe hS k
    have hck_nn := innerStepProgress_nonneg (hsafe k 0 (hS k))
    linarith [hk.2.2.2]
  have hd_zero : ∀ k, Ψ k = 0 → d k = 0 := fun k hΨ0 ↦ by
    have hk : (d k) ^ 2 ≤ κ2 ^ 2 * Ψ k := hEB k
    rw [hΨ0, mul_zero] at hk
    exact sq_eq_zero_iff.mp (le_antisymm hk (sq_nonneg _))
  have hzero_tail : ∀ K, (∃ k < K, Ψ k = 0) → d K = 0 := fun K ⟨k, hkK, hk0⟩ ↦ by
    have hle : (d K) ^ 2 ≤ (d k) ^ 2 := hanti hkK.le
    rw [hd_zero k hk0, zero_pow (by norm_num)] at hle
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  have hone_step : ∀ k, (d (k + 1)) ^ 2 ≤ (1 - w k / κ2 ^ 2) * (d k) ^ 2 := fun k ↦ by
    have hstep := outerIter_infDist_sq_descent hne hsub hsafe hS k
    have hdesc : (d (k + 1)) ^ 2 ≤ (d k) ^ 2 - w k * Ψ k := by linarith [hw_prog k, hstep.2.2.2]
    have hmul : w k * ((d k) ^ 2 / κ2 ^ 2) ≤ w k * Ψ k :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀' hκ2_sq_pos).mpr (hEB k)) (hw_pos.le.trans (hw_ge k))
    have halg : (d k) ^ 2 - w k * ((d k) ^ 2 / κ2 ^ 2) = (1 - w k / κ2 ^ 2) * (d k) ^ 2 := by ring
    linarith
  have hpref : ∀ K, (∀ k < K, 0 < Ψ k) →
      (d K) ^ 2 ≤ (d 0) ^ 2 * ∏ k ∈ Finset.range K, (1 - w k / κ2 ^ 2) ∧
      (d 0) ^ 2 * ∏ k ∈ Finset.range K, (1 - w k / κ2 ^ 2) ≤
        (1 - wUnder / κ2 ^ 2) ^ K * (d 0) ^ 2 := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ K ih =>
      intro hK
      obtain ⟨ih_d, ih_u⟩ := ih fun k hk ↦ hK k (Nat.lt_succ_of_lt hk)
      have hfacK := hfac_nn K (hK K (Nat.lt_succ_self K))
      have hstep_le : 1 - w K / κ2 ^ 2 ≤ 1 - wUnder / κ2 ^ 2 :=
        sub_le_sub_left (div_le_div_of_nonneg_right (hw_ge K) hκ2_sq_pos.le) 1
      have h0nn : 0 ≤ 1 - wUnder / κ2 ^ 2 := (hfac_nn 0 (hK 0 (Nat.zero_lt_succ K))).trans
        (sub_le_sub_left (div_le_div_of_nonneg_right (hw_ge 0) hκ2_sq_pos.le) 1)
      refine ⟨?_, ?_⟩
      · rw [Finset.prod_range_succ, ← mul_assoc, mul_comm (d 0 ^ 2 * _)]
        exact (hone_step K).trans (by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ih_d hfacK)
      · rw [Finset.prod_range_succ, pow_succ (1 - wUnder / κ2 ^ 2) K]
        simpa only [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul ih_u hstep_le hfacK (mul_nonneg (pow_nonneg h0nn K) (sq_nonneg _))
  refine ⟨hfac_nn, hpref, hzero_tail, fun K ↦ ?_⟩
  by_cases hall : ∀ k < K, 0 < Ψ k
  · exact (hpref K hall).1.trans (hpref K hall).2
  · push Not at hall
    rcases hall with ⟨k, hkK, hk_le⟩
    have hk0 : Ψ k = 0 := le_antisymm hk_le (totalNormViolationSq_nonneg ε h _ (z k))
    change (d K) ^ 2 ≤ (1 - wUnder / κ2 ^ 2) ^ K * (d 0) ^ 2
    rw [hzero_tail K ⟨k, hkK, hk0⟩, zero_pow (by norm_num)]
    rcases eq_or_lt_of_le (totalNormViolationSq_nonneg ε h (fun i ↦ a i (z 0)) (z 0)) with
      hΨ0 | hΨ0_pos
    · rw [hd_zero 0 hΨ0.symm, zero_pow (by norm_num), mul_zero]
    · have h0nn : 0 ≤ 1 - wUnder / κ2 ^ 2 := (hfac_nn 0 hΨ0_pos).trans
        (sub_le_sub_left (div_le_div_of_nonneg_right (hw_ge 0) hκ2_sq_pos.le) 1)
      exact mul_nonneg (pow_nonneg h0nn K) (sq_nonneg _)

private lemma outer_linear_rate_const_weight [NeZero b] {ε κ2 wUnder : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {select : ℕ → ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {stepSize : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ}
    {depth : ℕ → ℕ → ℕ} {S : ℕ → ℕ} {z0 : EuclideanSpace ℝ (Fin q)}
    (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ k i, a i (outerIter ε h a select stepSize depth S z0 k) ∈
      Optimization.hilbertSubdiff (h i) (outerIter ε h a select stepSize depth S z0 k))
    (hsafe : ∀ k, ∀ t < S k,
      let zk := outerIter ε h a select stepSize depth S z0 k
      let U := innerStepMatrix (fullRowMatrix ε (fun i ↦ a i zk))
        (fullResidual ε h (fun i ↦ a i zk) zk) zk (select k) (stepSize k) (depth k) (fun _ ↦ 1) t
      gramMatrix U ≠ 0 → 0 < stepSize k t U ∧ stepSize k t U < 2 / gramMaxEig U)
    (hS : ∀ k, 1 ≤ S k) (hκ2 : 0 < κ2) (hw_pos : 0 < wUnder)
    (hEB : ∀ k,
      let zk := outerIter ε h a select stepSize depth S z0 k
      (Metric.infDist zk (feasibleSet h)) ^ 2 ≤
        κ2 ^ 2 * totalNormViolationSq ε h (fun i ↦ a i zk) zk)
    (hw_prog : ∀ k,
      let zk := outerIter ε h a select stepSize depth S z0 k
      wUnder * totalNormViolationSq ε h (fun i ↦ a i zk) zk ≤
        innerStepProgress (fullRowMatrix ε (fun i ↦ a i zk))
          (fullResidual ε h (fun i ↦ a i zk) zk) zk (select k) (stepSize k) (depth k)
          (fun _ ↦ 1) 0) :
    ∀ K, (Metric.infDist (outerIter ε h a select stepSize depth S z0 K) (feasibleSet h)) ^ 2 ≤
      (1 - wUnder / κ2 ^ 2) ^ K * (Metric.infDist z0 (feasibleSet h)) ^ 2 := by
  have hlin := outer_linear_rate_of_error_bound hne hsub hsafe hS hκ2 hEB hw_pos
    (fun _ ↦ le_rfl) hw_prog
  intro K
  simpa only [outerIter_zero] using hlin.2.2.2 K

private lemma inv_step_safe [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ} {L : ℝ}
    (hLpos : 0 < L) (hρ : gramMaxEig U ≤ L) (hG : gramMatrix U ≠ 0) :
    0 < 1 / L ∧ 1 / L < 2 / gramMaxEig U := by
  have hρpos : 0 < gramMaxEig U := gramMaxEig_pos_of_ne_zero hG
  refine ⟨div_pos one_pos hLpos, ?_⟩
  rw [div_lt_div_iff₀ hLpos hρpos]
  linarith

private lemma firstBlock_energy_ge_div_card [NeZero m] {ε : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z : EuclideanSpace ℝ (Fin q)}
    {select : ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ} {depth : ℕ → ℕ}
    (htop : ∀ δ, IsTopBSelection δ (select 0 δ)) :
    ((b : ℝ) / (m : ℝ)) * totalNormViolationSq ε h a z ≤
      blockEnergy (innerStepResidual (fullRowMatrix ε a) (fullResidual ε h a z) z
        select stepSize depth (fun _ ↦ 1) 0) := by
  set Ubar := fullRowMatrix ε a
  set sbar := fullResidual ε h a z
  have htop0 : IsTopBSelection (normViolation ε h a z)
      (innerStepIdx Ubar sbar z select stepSize depth (fun _ ↦ 1) 0) := by
    rw [innerStepIdx_def, innerLoopRelaxed_zero, shiftedResidual_self]
    have hpos_eq : posPart sbar = normViolation ε h a z := by
      ext i
      rw [posPart_apply, show sbar i = fullResidual ε h a z i from rfl, fullResidual_apply,
        normViolation_def]
    rw [hpos_eq]
    exact htop _
  rw [firstBlock_energy_eq_sum_sq, totalNormViolationSq_def]
  exact topB_sq_sum_ge_div_card (fun i ↦ normViolation_nonneg ε h a z i) htop0

private lemma firstBlock_polyhedron_nonempty {ε : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z : EuclideanSpace ℝ (Fin q)}
    (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ)
    (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ i, a i ∈ Optimization.hilbertSubdiff (h i) z) :
    (blockPolyhedron
      (innerStepMatrix (fullRowMatrix ε a) (fullResidual ε h a z) z select stepSize depth
        (fun _ ↦ 1) 0)
      (innerStepResidual (fullRowMatrix ε a) (fullResidual ε h a z) z select stepSize depth
        (fun _ ↦ 1) 0)).Nonempty := by
  rcases hne with ⟨zStar, hzStar⟩
  refine ⟨zStar - z, ?_⟩
  rw [innerStepMatrix_def, innerStepResidual_def, innerLoopRelaxed_zero]
  exact shifted_containment_mem_blockPolyhedron _ (fullRowMatrix_containment ε hsub hzStar)

private lemma firstBlock_progress_ge_of_topB [NeZero b] [NeZero m] {ε β : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z : EuclideanSpace ℝ (Fin q)}
    {select : ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ} {depth : ℕ → ℕ}
    (hβ : 0 ≤ β) (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ i, a i ∈ Optimization.hilbertSubdiff (h i) z)
    (htop : ∀ δ, IsTopBSelection δ (select 0 δ))
    (hstep_nn : ∀ idx : Fin b → Fin m, 0 ≤ stepSize 0 (blockMatrix (fullRowMatrix ε a) idx))
    (hgain : ∀ (idx : Fin b → Fin m) (s : Fin b → ℝ),
      let U := blockMatrix (fullRowMatrix ε a) idx
      (blockPolyhedron U s).Nonempty → 0 < blockEnergy s →
      β * blockEnergy s ≤ dualProgress U s (dualPGD U s (stepSize 0 U) (depth 0))) :
    (β * ((b : ℝ) / (m : ℝ))) * totalNormViolationSq ε h a z ≤
      innerStepProgress (fullRowMatrix ε a) (fullResidual ε h a z) z
        select stepSize depth (fun _ ↦ 1) 0 := by
  set Ubar := fullRowMatrix ε a
  set sbar := fullResidual ε h a z
  set idx0 := innerStepIdx Ubar sbar z select stepSize depth (fun _ ↦ 1) 0
  set U0 := innerStepMatrix Ubar sbar z select stepSize depth (fun _ ↦ 1) 0
  set s0 := innerStepResidual Ubar sbar z select stepSize depth (fun _ ↦ 1) 0
  have hE_ge := firstBlock_energy_ge_div_card (ε := ε) (h := h) (a := a) (z := z)
    (stepSize := stepSize) (depth := depth) htop
  rw [innerStepProgress_def, innerStepDual_def]
  change (β * ((b : ℝ) / (m : ℝ))) * totalNormViolationSq ε h a z ≤
    dualProgress U0 s0 (dualPGD U0 s0 (stepSize 0 U0) (depth 0))
  rcases eq_or_lt_of_le (blockEnergy_nonneg s0) with hE0 | hEpos
  · have hΨ0 : totalNormViolationSq ε h a z = 0 := by
      have hbm_pos : (0 : ℝ) < (b : ℝ) / (m : ℝ) :=
        div_pos (Nat.cast_pos.mpr (NeZero.pos b)) (Nat.cast_pos.mpr (NeZero.pos m))
      nlinarith [totalNormViolationSq_nonneg ε h a z]
    have hnn0 : 0 ≤ stepSize 0 U0 := by
      rw [show U0 = blockMatrix Ubar idx0 from innerStepMatrix_def ..]
      exact hstep_nn idx0
    rw [hΨ0, mul_zero, dualPGD_eq_zero_of_energy_eq_zero U0 hnn0 hE0.symm (depth 0),
      dualProgress_zero]
  · have hpoly : (blockPolyhedron (blockMatrix Ubar idx0) s0).Nonempty := by
      rw [← show U0 = blockMatrix Ubar idx0 from innerStepMatrix_def ..]
      exact firstBlock_polyhedron_nonempty select stepSize depth hne hsub
    have hg := hgain idx0 s0 hpoly hEpos
    rw [← show U0 = blockMatrix Ubar idx0 from innerStepMatrix_def ..] at hg
    calc
      (β * ((b : ℝ) / (m : ℝ))) * totalNormViolationSq ε h a z
          = β * (((b : ℝ) / (m : ℝ)) * totalNormViolationSq ε h a z) := by ring
      _ ≤ β * blockEnergy s0 := mul_le_mul_of_nonneg_left hE_ge hβ
      _ ≤ dualProgress U0 s0 (dualPGD U0 s0 (stepSize 0 U0) (depth 0)) := hg

private lemma firstBlock_progress_ge_standard_step [NeZero b] [NeZero m] {ε Lbar : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z : EuclideanSpace ℝ (Fin q)}
    {select : ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {L : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ} {depth : ℕ → ℕ}
    (hLbar : 0 < Lbar) (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ i, a i ∈ Optimization.hilbertSubdiff (h i) z)
    (htop : ∀ δ, IsTopBSelection δ (select 0 δ))
    (hL : ∀ idx : Fin b → Fin m,
      let U := blockMatrix (fullRowMatrix ε a) idx
      0 < L 0 U ∧ gramMaxEig U ≤ L 0 U ∧ L 0 U ≤ Lbar)
    (hT0 : 1 ≤ depth 0) :
    ((b : ℝ) / ((m : ℝ) * Lbar)) * totalNormViolationSq ε h a z ≤
      innerStepProgress (fullRowMatrix ε a) (fullResidual ε h a z) z
        select (fun t U ↦ 1 / L t U) depth (fun _ ↦ 1) 0 := by
  have hcoef : (b : ℝ) / ((m : ℝ) * Lbar) = Lbar⁻¹ * ((b : ℝ) / (m : ℝ)) := by
    rw [div_mul_eq_div_div, div_eq_mul_inv]; ring
  rw [hcoef]
  refine firstBlock_progress_ge_of_topB (inv_nonneg.mpr hLbar.le) hne hsub htop
    (fun idx ↦ div_nonneg zero_le_one (hL idx).1.le) fun idx s hpoly hEpos ↦ ?_
  set U := blockMatrix (fullRowMatrix ε a) idx
  obtain ⟨hL0_pos, hρ_le, hL_le⟩ := hL idx
  have hinv_le : Lbar⁻¹ ≤ max (L 0 U)⁻¹ ((blockRayleigh U s + L 0 U / (depth 0 : ℝ))⁻¹) :=
    ((inv_le_inv₀ hLbar hL0_pos).mpr hL_le).trans (le_max_left _ _)
  calc
    Lbar⁻¹ * blockEnergy s = blockEnergy s * Lbar⁻¹ := mul_comm _ _
    _ ≤ blockEnergy s * max (L 0 U)⁻¹ ((blockRayleigh U s + L 0 U / (depth 0 : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_le hEpos.le
    _ ≤ dualProgress U s (dualPGD U s (1 / L 0 U) (depth 0)) :=
          dualProgress_inv_step_ge hpoly hEpos hT0 hρ_le

/-- **Corollary `cor:outer-general` (standard `1 / L_B` step size and fixed top-`b`
specialization)**: with `stepSize k t U = 1 / L k t U`, `0 < L k t U`, `ρ_B ≤ L k t U ≤ Lbar` on
normalized blocks, fixed top-`b` first-block selection, `S k ≥ 1`, and `depth k 0 ≥ 1`, the uniform
weight `wUnder = b / (m * Lbar) > 0` yields descent, `O(K^{-1/2})` best-iterate violation decay,
full-sequence convergence to a feasible point, and linear convergence under any normalized-residual
error bound `d_k² ≤ κ₂² Ψ_k`. -/
theorem outer_general_standard_step [NeZero b] [NeZero m] {ε M Lbar : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {select : ℕ → ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {L : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ}
    {depth : ℕ → ℕ → ℕ} {S : ℕ → ℕ} {z0 : EuclideanSpace ℝ (Fin q)}
    (hM : 0 ≤ M) (hLbar : 0 < Lbar)
    (hconv : ∀ i, ConvexOn ℝ Set.univ (h i)) (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ k i, a i (outerIter ε h a select (fun k t U ↦ 1 / L k t U) depth S z0 k) ∈
      Optimization.hilbertSubdiff (h i)
        (outerIter ε h a select (fun k t U ↦ 1 / L k t U) depth S z0 k))
    (hMbound : ∀ k i, 0 < h i (outerIter ε h a select (fun k t U ↦ 1 / L k t U) depth S z0 k) →
      ‖a i (outerIter ε h a select (fun k t U ↦ 1 / L k t U) depth S z0 k)‖ ≤ M)
    (htop : ∀ k δ, IsTopBSelection δ (select k 0 δ))
    (hL : ∀ k t (idx : Fin b → Fin m),
      let zk := outerIter ε h a select (fun k t U ↦ 1 / L k t U) depth S z0 k
      let U := blockMatrix (fullRowMatrix ε (fun i ↦ a i zk)) idx
      0 < L k t U ∧ gramMaxEig U ≤ L k t U ∧ L k t U ≤ Lbar)
    (hS : ∀ k, 1 ≤ S k) (hT0 : ∀ k, 1 ≤ depth k 0) :
    let z := outerIter ε h a select (fun k t U ↦ 1 / L k t U) depth S z0
    let wUnder := (b : ℝ) / ((m : ℝ) * Lbar)
    let d := fun k ↦ Metric.infDist (z k) (feasibleSet h)
    let Ψ := fun k ↦ totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k)
    let v := fun k ↦ maxViolation h (z k)
    0 < wUnder ∧
    (∀ k, (d (k + 1)) ^ 2 ≤ (d k) ^ 2 - wUnder * Ψ k) ∧
    (∀ (K : ℕ) (hK : 1 ≤ K),
      Finset.inf' (Finset.range K)
        (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hK)) v ≤
          max M ε * d 0 / Real.sqrt ((K : ℝ) * wUnder)) ∧
    (∃ zStar ∈ feasibleSet h, Tendsto z atTop (𝓝 zStar)) ∧
    (∀ {κ2 : ℝ}, 0 < κ2 → z0 ∉ feasibleSet h → (∀ k, (d k) ^ 2 ≤ κ2 ^ 2 * Ψ k) →
      wUnder ≤ κ2 ^ 2 ∧ ∀ K, (d K) ^ 2 ≤ (1 - wUnder / κ2 ^ 2) ^ K * (d 0) ^ 2) := by
  dsimp only
  set stepSize : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ := fun k t U ↦ 1 / L k t U
  set z := outerIter ε h a select stepSize depth S z0
  set wUnder : ℝ := (b : ℝ) / ((m : ℝ) * Lbar)
  set d := fun k ↦ Metric.infDist (z k) (feasibleSet h)
  set Ψ := fun k ↦ totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k)
  have hw_pos : 0 < wUnder :=
    div_pos (Nat.cast_pos.mpr (NeZero.pos b)) (mul_pos (Nat.cast_pos.mpr (NeZero.pos m)) hLbar)
  have hsafe : ∀ k, ∀ t < S k,
      let U := innerStepMatrix (fullRowMatrix ε (fun i ↦ a i (z k)))
        (fullResidual ε h (fun i ↦ a i (z k)) (z k)) (z k) (select k) (stepSize k) (depth k)
        (fun _ ↦ 1) t
      gramMatrix U ≠ 0 → 0 < stepSize k t U ∧ stepSize k t U < 2 / gramMaxEig U := by
    intro k t _
    dsimp only
    rw [innerStepMatrix_def]
    exact inv_step_safe (hL k t _).1 (hL k t _).2.1
  have hw_prog : ∀ k,
      wUnder * Ψ k ≤
        innerStepProgress (fullRowMatrix ε (fun i ↦ a i (z k)))
          (fullResidual ε h (fun i ↦ a i (z k)) (z k)) (z k) (select k) (stepSize k) (depth k)
          (fun _ ↦ 1) 0 := fun k ↦
    firstBlock_progress_ge_standard_step hLbar hne (hsub k) (htop k) (hL k 0) (hT0 k)
  have hdesc := (outer_weighted_descent_and_best_iterate hM hne hsub hMbound hsafe hS
    (fun _ ↦ hw_pos.le) hw_prog).1
  have hbest := (outer_positive_tol_complexity hM hne hsub hMbound hsafe hS hw_pos
    (fun _ ↦ le_rfl) hw_prog).1
  have hconv_seq := outer_tendsto_feasible hM hconv hne hsub hMbound hsafe hS hw_pos
    (fun _ ↦ le_rfl) hw_prog
  refine ⟨hw_pos, hdesc, ?_, hconv_seq, fun {κ2} hκ2 hz0 hEB ↦ ?_⟩
  · intro K hK
    rw [show z 0 = z0 from outerIter_zero ..]
    exact hbest K hK
  · have hΨ0_pos : 0 < Ψ 0 := by
      have hz0' : z 0 ∉ feasibleSet h := by simpa only [show z 0 = z0 from outerIter_zero ..]
      rw [mem_feasibleSet_iff] at hz0'
      push Not at hz0'
      rcases hz0' with ⟨i0, hi0⟩
      have ha0 : a i0 (z 0) ≠ 0 := subgradient_ne_zero_of_pos hi0 (hsub 0 i0) hne
      have hden : 0 < normDenom ε (a i0 (z 0)) := normDenom_pos_of_ne_zero ε ha0
      have hδ : 0 < normViolation ε h (fun i ↦ a i (z 0)) (z 0) i0 := by
        rw [normViolation_def, normalizedResidual_of_pos (h i0 (z 0)) hden]
        exact lt_max_of_lt_right (div_pos hi0 hden)
      rw [show Ψ 0 = ∑ i : Fin m, (normViolation ε h (fun j ↦ a j (z 0)) (z 0) i) ^ 2 from
        totalNormViolationSq_def ..]
      exact lt_of_lt_of_le (sq_pos_of_pos hδ)
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i0))
    have hstep0 := outerIter_infDist_sq_descent hne hsub hsafe hS 0
    have hw_le_κ2 : wUnder ≤ κ2 ^ 2 := by
      have hmul : wUnder * Ψ 0 ≤ κ2 ^ 2 * Ψ 0 := by
        linarith [hw_prog 0, hstep0.1, hstep0.2.1, hEB 0]
      exact le_of_mul_le_mul_right hmul hΨ0_pos
    have hlin := outer_linear_rate_of_error_bound hne hsub hsafe hS hκ2 hEB hw_pos
      (fun _ ↦ le_rfl) hw_prog
    exact ⟨hw_le_κ2, hlin.2.2.2⟩

end OuterGeneral

/-! ### 4. Lemma `lem:slater-error-bound` — Slater Condition Implies Residual Error Bound -/

section SlaterErrorBound

variable {q m : ℕ}

/-- **Lemma `lem:slater-error-bound` (`app_a_theory.tex` L286–302)**: if every `h_i` is convex on
`ℝ^q`, `zBar` satisfies `h_i(zBar) ≤ -σ` (`σ > 0`) for all `i`, `z` is Fejér monotone with respect
to `feasibleSet h`, `a_i(z^k) ∈ ∂h_i(z^k)`, and `‖a_i(z^k)‖ ≤ M` on violated rows, then with
`R = ‖z^0 - zBar‖` and `M_eff = max M ε`, every iterate satisfies
`d_k ≤ (R / σ) v_k ≤ (R M_eff / σ) √Ψ_k` and `d_k² ≤ (R M_eff / σ)² Ψ_k`.
When `ε = 0`, `max M 0 = M` recovers the exact `R M / σ` constant; when `z^0 ∉ Ω`,
`0 < R M_eff / σ`. -/
theorem slater_implies_normalized_residual_error_bound {ε M σ : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {z : ℕ → EuclideanSpace ℝ (Fin q)} {zBar : EuclideanSpace ℝ (Fin q)}
    (hM : 0 ≤ M) (hσ : 0 < σ)
    (hconv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hslater : ∀ i, h i zBar ≤ -σ)
    (hfejer : Metric.IsFejerMonotone (feasibleSet h) z)
    (hsub : ∀ k i, a i (z k) ∈ Optimization.hilbertSubdiff (h i) (z k))
    (hMbound : ∀ k i, 0 < h i (z k) → ‖a i (z k)‖ ≤ M) :
    let R := ‖z 0 - zBar‖
    let Meff := max M ε
    (∀ k, Metric.infDist (z k) (feasibleSet h) ≤ (R / σ) * maxViolation h (z k)) ∧
    (∀ k, (R / σ) * maxViolation h (z k) ≤
      (R * Meff / σ) * Real.sqrt (totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k))) ∧
    (∀ k, (Metric.infDist (z k) (feasibleSet h)) ^ 2 ≤
      (R * Meff / σ) ^ 2 * totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k)) ∧
    (z 0 ∉ feasibleSet h → 0 < R * Meff / σ) := by
  dsimp only
  set R := ‖z 0 - zBar‖
  set Meff := max M ε
  have hzBar_mem : zBar ∈ feasibleSet h :=
    mem_feasibleSet_iff.mpr fun i ↦ by linarith [hslater i]
  have hne : (feasibleSet h).Nonempty := ⟨zBar, hzBar_mem⟩
  have hzk_le_R : ∀ k, ‖z k - zBar‖ ≤ R := fun k ↦ by
    simpa only [dist_eq_norm] using hfejer.dist_le_of_le hzBar_mem (Nat.zero_le k)
  have hdist_le_v :
      ∀ k, Metric.infDist (z k) (feasibleSet h) ≤ (R / σ) * maxViolation h (z k) := by
    intro k
    set vk := maxViolation h (z k)
    rcases eq_or_lt_of_le (maxViolation_nonneg h (z k)) with hv0 | hvpos
    · have hzk_mem : z k ∈ feasibleSet h := maxViolation_eq_zero_iff.mp hv0.symm
      rw [Metric.infDist_zero_of_mem hzk_mem, show vk = 0 from hv0.symm, mul_zero]
    · set θ : ℝ := vk / (σ + vk)
      have hden_pos : 0 < σ + vk := add_pos hσ hvpos
      have hθ_nn : 0 ≤ θ := div_nonneg hvpos.le hden_pos.le
      have h1mθ_nn : 0 ≤ 1 - θ := by
        dsimp only [θ]
        rw [sub_nonneg, div_le_one hden_pos]
        linarith
      let y : EuclideanSpace ℝ (Fin q) := (1 - θ) • z k + θ • zBar
      have hy_mem : y ∈ feasibleSet h := by
        rw [mem_feasibleSet_iff]
        intro i
        have hcv :=
          (hconv i).2 (mem_univ (z k)) (mem_univ zBar) h1mθ_nn hθ_nn (sub_add_cancel 1 θ)
        simp only [smul_eq_mul] at hcv
        have hi_le : h i (z k) ≤ vk :=
          (le_max_right 0 (h i (z k))).trans (max_zero_le_maxViolation h (z k) i)
        have hlin : (1 - θ) * vk + θ * (-σ) = 0 := by
          dsimp only [θ]; field_simp [hden_pos.ne']; ring
        have h1 : (1 - θ) * h i (z k) ≤ (1 - θ) * vk := mul_le_mul_of_nonneg_left hi_le h1mθ_nn
        have h2 : θ * h i zBar ≤ θ * (-σ) := mul_le_mul_of_nonneg_left (hslater i) hθ_nn
        change h i ((1 - θ) • z k + θ • zBar) ≤ 0
        linarith
      have hdiff : z k - y = θ • (z k - zBar) := by
        dsimp only [y]; rw [smul_sub, sub_smul, one_smul]; abel
      have hθ_le : θ ≤ vk / σ := div_le_div_of_nonneg_left hvpos.le hσ (by linarith)
      calc
        Metric.infDist (z k) (feasibleSet h) ≤ dist (z k) y := Metric.infDist_le_dist_of_mem hy_mem
        _ = ‖z k - y‖ := dist_eq_norm _ _
        _ = ‖θ • (z k - zBar)‖ := by rw [hdiff]
        _ = θ * ‖z k - zBar‖ := by rw [norm_smul, Real.norm_of_nonneg hθ_nn]
        _ ≤ (vk / σ) * R :=
              mul_le_mul hθ_le (hzk_le_R k) (norm_nonneg _) (div_nonneg hvpos.le hσ.le)
        _ = (R / σ) * vk := by ring
  have hv_le_sqrt : ∀ k, (R / σ) * maxViolation h (z k) ≤
      (R * Meff / σ) * Real.sqrt (totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k)) := fun k ↦ by
    have hv := maxViolation_le_mul_sqrt_totalNormViolationSq (ε := ε) hM hne (hsub k) (hMbound k)
    calc
      (R / σ) * maxViolation h (z k)
          ≤ (R / σ) * (Meff * Real.sqrt (totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k))) :=
            mul_le_mul_of_nonneg_left hv (div_nonneg (norm_nonneg _) hσ.le)
      _ = (R * Meff / σ) * Real.sqrt (totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k)) := by
            ring
  have hsq : ∀ k, (Metric.infDist (z k) (feasibleSet h)) ^ 2 ≤
      (R * Meff / σ) ^ 2 * totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k) := fun k ↦ by
    have hpow := pow_le_pow_left₀ Metric.infDist_nonneg ((hdist_le_v k).trans (hv_le_sqrt k)) 2
    rwa [mul_pow, Real.sq_sqrt (totalNormViolationSq_nonneg ε h _ (z k))] at hpow
  refine ⟨hdist_le_v, hv_le_sqrt, hsq, fun hz0 ↦ ?_⟩
  have hR_pos : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hz0 (by rwa [heq]))
  have hMeff_pos : 0 < Meff := by
    rw [mem_feasibleSet_iff] at hz0
    push Not at hz0
    rcases hz0 with ⟨i0, hi0⟩
    have ha0 : a i0 (z 0) ≠ 0 := subgradient_ne_zero_of_pos hi0 (hsub 0 i0) hne
    exact ((norm_pos_iff.mpr ha0).trans_le (hMbound 0 i0 hi0)).trans_le (le_max_left M ε)
  exact div_pos (mul_pos hR_pos hMeff_pos) hσ

/-- **Norm-floor specialization of Lemma `lem:slater-error-bound` (`app_a_theory.tex` L302)**:
for strictly positive norm floor `ε > 0`, `M_eff = max M ε > 0` holds unconditionally and yields
`d_k² ≤ (R * max M ε / σ)² * Ψ_k`. -/
theorem slater_implies_normalized_residual_error_bound_norm_floor {ε M σ : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {z : ℕ → EuclideanSpace ℝ (Fin q)} {zBar : EuclideanSpace ℝ (Fin q)}
    (hε : 0 < ε) (hM : 0 ≤ M) (hσ : 0 < σ)
    (hconv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hslater : ∀ i, h i zBar ≤ -σ)
    (hfejer : Metric.IsFejerMonotone (feasibleSet h) z)
    (hsub : ∀ k i, a i (z k) ∈ Optimization.hilbertSubdiff (h i) (z k))
    (hMbound : ∀ k i, 0 < h i (z k) → ‖a i (z k)‖ ≤ M) :
    let R := ‖z 0 - zBar‖
    let Meff := max M ε
    0 < Meff ∧
    ∀ k, (Metric.infDist (z k) (feasibleSet h)) ^ 2 ≤
      (R * Meff / σ) ^ 2 * totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k) :=
  ⟨hε.trans_le (le_max_right M ε),
    (slater_implies_normalized_residual_error_bound hM hσ hconv hslater hfejer hsub hMbound).2.2.1⟩

end SlaterErrorBound

/-! ### 5. Corollary `cor:progress` — Main Paper Convergence and Slater Linear Rate -/

section MainCorollary

variable {q m b : ℕ}

/-- **Corollary `cor:progress` (Convergence and linear rate, `05_theory.tex` L21–31)**:
with fixed `S, T ≥ 1`, zero dual PGD initialization, top-`b` selection, exact normalization
(`ε = 0`), and standard step sizes `1 / L_B` (`0 < L_B`, `ρ_B ≤ L_B ≤ Lbar`):
1. The outer iterates converge to a feasible point `z⋆ ∈ Ω`.
2. If `z^0 ∉ Ω` and `h_i(zBar) ≤ -σ` (`σ > 0`) for all `i`, then with
   `κ₂ = M ‖z^0 - zBar‖ / σ` and `γ = b / (m Lbar κ₂²)`, we have `0 < γ ≤ 1` and
   `d_K² ≤ (1 - γ)^K d_0²` for all `K`.
3. If `z^0 ∈ Ω`, then `z^K = z^0` for all `K`. -/
theorem main_convergence_and_slater_linear_rate [NeZero b] [NeZero m] {M Lbar : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {select : ℕ → ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {L : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ}
    {S T : ℕ} {z0 : EuclideanSpace ℝ (Fin q)}
    (hS : 1 ≤ S) (hT : 1 ≤ T) (hLbar : 0 < Lbar)
    (hconv : ∀ i, ConvexOn ℝ Set.univ (h i)) (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ k i, a i (outerIter 0 h a select (fun k t U ↦ 1 / L k t U)
        (fun _ _ ↦ T) (fun _ ↦ S) z0 k) ∈
      Optimization.hilbertSubdiff (h i)
        (outerIter 0 h a select (fun k t U ↦ 1 / L k t U) (fun _ _ ↦ T) (fun _ ↦ S) z0 k))
    (hM : 0 ≤ M)
    (hMbound : ∀ k i, 0 < h i (outerIter 0 h a select (fun k t U ↦ 1 / L k t U)
        (fun _ _ ↦ T) (fun _ ↦ S) z0 k) →
      ‖a i (outerIter 0 h a select (fun k t U ↦ 1 / L k t U)
        (fun _ _ ↦ T) (fun _ ↦ S) z0 k)‖ ≤ M)
    (htop : ∀ k δ, IsTopBSelection δ (select k 0 δ))
    (hL : ∀ k t (idx : Fin b → Fin m),
      let zk := outerIter 0 h a select (fun k t U ↦ 1 / L k t U) (fun _ _ ↦ T) (fun _ ↦ S) z0 k
      let U := blockMatrix (fullRowMatrix 0 (fun i ↦ a i zk)) idx
      0 < L k t U ∧ gramMaxEig U ≤ L k t U ∧ L k t U ≤ Lbar) :
    let z := outerIter 0 h a select (fun k t U ↦ 1 / L k t U) (fun _ _ ↦ T) (fun _ ↦ S) z0
    (∃ zStar ∈ feasibleSet h, Tendsto z atTop (𝓝 zStar)) ∧
    (z0 ∉ feasibleSet h → ∀ (zBar : EuclideanSpace ℝ (Fin q)) {σ : ℝ}, 0 < σ →
      (∀ i, h i zBar ≤ -σ) →
      let κ2 := M * ‖z0 - zBar‖ / σ
      let γ := (b : ℝ) / ((m : ℝ) * Lbar * κ2 ^ 2)
      0 < γ ∧ γ ≤ 1 ∧
        ∀ K, (Metric.infDist (z K) (feasibleSet h)) ^ 2 ≤
          (1 - γ) ^ K * (Metric.infDist z0 (feasibleSet h)) ^ 2) ∧
    (z0 ∈ feasibleSet h → ∀ K, z K = z0) := by
  dsimp only
  set stepSize : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ := fun k t U ↦ 1 / L k t U
  set z := outerIter 0 h a select stepSize (fun _ _ ↦ T) (fun _ ↦ S) z0
  have hgen := outer_general_standard_step (ε := 0) hM hLbar hconv hne hsub hMbound htop hL
    (fun _ ↦ hS) (fun _ ↦ hT)
  have hsafe : ∀ k, ∀ t < S,
      let U := innerStepMatrix (fullRowMatrix 0 (fun i ↦ a i (z k)))
        (fullResidual 0 h (fun i ↦ a i (z k)) (z k)) (z k) (select k) (stepSize k) (fun _ ↦ T)
        (fun _ ↦ 1) t
      gramMatrix U ≠ 0 → 0 < stepSize k t U ∧ stepSize k t U < 2 / gramMaxEig U := by
    intro k t _
    dsimp only
    rw [innerStepMatrix_def]
    exact inv_step_safe (hL k t _).1 (hL k t _).2.1
  have hfejer : Metric.IsFejerMonotone (feasibleSet h) z :=
    isFejerMonotone_outerIter hsub hsafe
  refine ⟨hgen.2.2.2.1, fun hz0 zBar {σ} hσ hslater ↦ ?_, ?_⟩
  · have hsl := slater_implies_normalized_residual_error_bound (ε := 0) hM hσ hconv hslater hfejer
      hsub hMbound
    have hz0_eq : z 0 = z0 := outerIter_zero ..
    have hκ2_eq : ‖z 0 - zBar‖ * max M 0 / σ = M * ‖z0 - zBar‖ / σ := by
      rw [hz0_eq, max_eq_left hM, mul_comm]
    set κ2 : ℝ := M * ‖z0 - zBar‖ / σ
    have hκ2_pos : 0 < κ2 := by
      have hp := hsl.2.2.2 (by simpa only [hz0_eq] using hz0)
      rwa [hκ2_eq] at hp
    have hEB : ∀ k, (Metric.infDist (z k) (feasibleSet h)) ^ 2 ≤
        κ2 ^ 2 * totalNormViolationSq 0 h (fun i ↦ a i (z k)) (z k) := fun k ↦ by
      have hk := hsl.2.2.1 k
      rwa [hκ2_eq] at hk
    obtain ⟨hw_le, hrate⟩ := hgen.2.2.2.2 hκ2_pos hz0 hEB
    have hγ_eq : (b : ℝ) / ((m : ℝ) * Lbar) / κ2 ^ 2 = (b : ℝ) / ((m : ℝ) * Lbar * κ2 ^ 2) :=
      div_div ..
    have hκ2_sq_pos : 0 < κ2 ^ 2 := sq_pos_of_pos hκ2_pos
    refine ⟨by rw [← hγ_eq]; exact div_pos hgen.1 hκ2_sq_pos,
      by rw [← hγ_eq]; exact (div_le_one hκ2_sq_pos).mpr hw_le, fun K ↦ ?_⟩
    have hK := hrate K
    dsimp only at hK
    rwa [hγ_eq, outerIter_zero] at hK
  · intro hz0 K
    induction K with
    | zero => exact outerIter_zero ..
    | succ K ih =>
      rw [show z (K + 1) = outerStep 0 h a (select K) (stepSize K) (fun _ ↦ T) S (z K) from
        outerIter_succ .., ih]
      refine outerStep_eq_self_of_mem_feasibleSet hz0 fun t ↦ ?_
      have hK := hL K t (innerStepIdx (fullRowMatrix 0 (fun i ↦ a i z0))
        (fullResidual 0 h (fun i ↦ a i z0) z0) z0 (select K) (stepSize K) (fun _ ↦ T)
        (fun _ ↦ 1) t)
      dsimp only at hK
      rw [ih] at hK
      rw [innerStepMatrix_def]
      exact div_nonneg zero_le_one hK.1.le

end MainCorollary

/-! ### 6. Corollary `cor:block-rate` and Gershgorin Outer Rate Constants -/

section BlockGeometryAndGershgorinRates

variable {q m b : ℕ}

/-- **Corollary `cor:block-rate` (Block geometry and dual depth in a linear bound,
`app_a_theory.tex` L310–321)**: for standard step size `α_k = 1 / L_k` (`0 < L_k`,
`ρ_k ≤ L_k ≤ Lbar`), `T_k ≥ Tunder ≥ 1`, first-block capture `τ_k ≥ τUnder > 0`, directional
Rayleigh bound `r_k ≤ rBar` on infeasible iterates, and error bound `d_k² ≤ κ₂² Ψ_k`, setting
`wUnder = τUnder * max(Lbar⁻¹, (rBar + Lbar / Tunder)⁻¹)` gives
`d_K² ≤ (1 - wUnder / κ₂²)^K d_0²` for all `K`. -/
theorem block_geometry_linear_rate [NeZero b] {ε Lbar τUnder rBar κ2 : ℝ} {Tunder : ℕ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {select : ℕ → ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {L : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ}
    {depth : ℕ → ℕ → ℕ} {S : ℕ → ℕ} {z0 : EuclideanSpace ℝ (Fin q)}
    (hLbar : 0 < Lbar) (hτ : 0 < τUnder) (hTunder : 1 ≤ Tunder) (hκ2 : 0 < κ2)
    (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ k i, a i (outerIter ε h a select (fun k t U ↦ 1 / L k t U) depth S z0 k) ∈
      Optimization.hilbertSubdiff (h i)
        (outerIter ε h a select (fun k t U ↦ 1 / L k t U) depth S z0 k))
    (hL : ∀ k t (idx : Fin b → Fin m),
      let zk := outerIter ε h a select (fun k t U ↦ 1 / L k t U) depth S z0 k
      let U := blockMatrix (fullRowMatrix ε (fun i ↦ a i zk)) idx
      0 < L k t U ∧ gramMaxEig U ≤ L k t U ∧ L k t U ≤ Lbar)
    (hS : ∀ k, 1 ≤ S k) (hT : ∀ k, Tunder ≤ depth k 0)
    (hcapture : ∀ k,
      let zk := outerIter ε h a select (fun k t U ↦ 1 / L k t U) depth S z0 k
      let Ubar := fullRowMatrix ε (fun i ↦ a i zk)
      let sbar := fullResidual ε h (fun i ↦ a i zk) zk
      τUnder * totalNormViolationSq ε h (fun i ↦ a i zk) zk ≤
        blockEnergy (innerStepResidual Ubar sbar zk (select k) (fun t U ↦ 1 / L k t U) (depth k)
          (fun _ ↦ 1) 0))
    (hRayleigh : ∀ k,
      let zk := outerIter ε h a select (fun k t U ↦ 1 / L k t U) depth S z0 k
      let Ubar := fullRowMatrix ε (fun i ↦ a i zk)
      let sbar := fullResidual ε h (fun i ↦ a i zk) zk
      let U0 := innerStepMatrix Ubar sbar zk (select k) (fun t U ↦ 1 / L k t U) (depth k)
        (fun _ ↦ 1) 0
      let s0 := innerStepResidual Ubar sbar zk (select k) (fun t U ↦ 1 / L k t U) (depth k)
        (fun _ ↦ 1) 0
      0 < blockEnergy s0 → blockRayleigh U0 s0 ≤ rBar)
    (hEB : ∀ k,
      let zk := outerIter ε h a select (fun k t U ↦ 1 / L k t U) depth S z0 k
      (Metric.infDist zk (feasibleSet h)) ^ 2 ≤
        κ2 ^ 2 * totalNormViolationSq ε h (fun i ↦ a i zk) zk) :
    let z := outerIter ε h a select (fun k t U ↦ 1 / L k t U) depth S z0
    let wUnder := τUnder * max (Lbar⁻¹) ((rBar + Lbar / (Tunder : ℝ))⁻¹)
    ∀ K, (Metric.infDist (z K) (feasibleSet h)) ^ 2 ≤
      (1 - wUnder / κ2 ^ 2) ^ K * (Metric.infDist z0 (feasibleSet h)) ^ 2 := by
  dsimp only
  set stepSize : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ := fun k t U ↦ 1 / L k t U
  set z := outerIter ε h a select stepSize depth S z0
  set wUnder : ℝ := τUnder * max (Lbar⁻¹) ((rBar + Lbar / (Tunder : ℝ))⁻¹)
  have hTunder_pos : (0 : ℝ) < (Tunder : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hTunder)
  have hw_pos : 0 < wUnder :=
    mul_pos hτ (lt_of_lt_of_le (inv_pos.mpr hLbar) (le_max_left _ _))
  refine outer_linear_rate_const_weight hne hsub
    (fun k t _ ↦ by
      dsimp only
      rw [innerStepMatrix_def]
      exact inv_step_safe (hL k t _).1 (hL k t _).2.1) hS hκ2 hw_pos hEB fun k ↦ ?_
  dsimp only
  set Ubar := fullRowMatrix ε (fun i ↦ a i (z k))
  set sbar := fullResidual ε h (fun i ↦ a i (z k)) (z k)
  set idx0 := innerStepIdx Ubar sbar (z k) (select k) (stepSize k) (depth k) (fun _ ↦ 1) 0
  set U0 := innerStepMatrix Ubar sbar (z k) (select k) (stepSize k) (depth k) (fun _ ↦ 1) 0
  set s0 := innerStepResidual Ubar sbar (z k) (select k) (stepSize k) (depth k) (fun _ ↦ 1) 0
  rw [innerStepProgress_def, innerStepDual_def]
  change wUnder * totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k) ≤
    dualProgress U0 s0 (dualPGD U0 s0 (1 / L k 0 U0) (depth k 0))
  have hLk0 := hL k 0 idx0
  dsimp only at hLk0
  rw [← show U0 = blockMatrix Ubar idx0 from innerStepMatrix_def ..] at hLk0
  obtain ⟨hL0_pos, hρ_le, hL_le⟩ := hLk0
  rcases eq_or_lt_of_le (blockEnergy_nonneg s0) with hE0 | hEpos
  · have hΨ0 : totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k) = 0 := by
      have hcap := hcapture k
      nlinarith [totalNormViolationSq_nonneg ε h (fun i ↦ a i (z k)) (z k)]
    rw [hΨ0, mul_zero, dualPGD_eq_zero_of_energy_eq_zero U0 (div_nonneg zero_le_one hL0_pos.le)
      hE0.symm (depth k 0), dualProgress_zero]
  · have hpoly : (blockPolyhedron U0 s0).Nonempty :=
      firstBlock_polyhedron_nonempty (select k) (stepSize k) (depth k) hne (hsub k)
    have hTk : 1 ≤ depth k 0 := hTunder.trans (hT k)
    have hTk_pos : (0 : ℝ) < (depth k 0 : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hTk)
    have hden_pos : 0 < blockRayleigh U0 s0 + L k 0 U0 / (depth k 0 : ℝ) :=
      add_pos (blockRayleigh_pos_and_le_maxEig hpoly hEpos).1 (div_pos hL0_pos hTk_pos)
    have hden_le : blockRayleigh U0 s0 + L k 0 U0 / (depth k 0 : ℝ) ≤
        rBar + Lbar / (Tunder : ℝ) := add_le_add (hRayleigh k hEpos)
      (div_le_div₀ hLbar.le hL_le hTunder_pos (Nat.cast_le.mpr (hT k)))
    have hmax_le : max (Lbar⁻¹) ((rBar + Lbar / (Tunder : ℝ))⁻¹) ≤
        max (L k 0 U0)⁻¹ ((blockRayleigh U0 s0 + L k 0 U0 / (depth k 0 : ℝ))⁻¹) :=
      max_le_max ((inv_le_inv₀ hLbar hL0_pos).mpr hL_le)
        ((inv_le_inv₀ (hden_pos.trans_le hden_le) hden_pos).mpr hden_le)
    calc
      wUnder * totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k)
          = (τUnder * totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k)) *
              max (Lbar⁻¹) ((rBar + Lbar / (Tunder : ℝ))⁻¹) := by dsimp only [wUnder]; ring
      _ ≤ blockEnergy s0 * max (Lbar⁻¹) ((rBar + Lbar / (Tunder : ℝ))⁻¹) :=
            mul_le_mul_of_nonneg_right (hcapture k)
              ((inv_nonneg.mpr hLbar.le).trans (le_max_left ..))
      _ ≤ blockEnergy s0 *
            max (L k 0 U0)⁻¹ ((blockRayleigh U0 s0 + L k 0 U0 / (depth k 0 : ℝ))⁻¹) :=
            mul_le_mul_of_nonneg_left hmax_le hEpos.le
      _ ≤ dualProgress U0 s0 (dualPGD U0 s0 (1 / L k 0 U0) (depth k 0)) :=
            dualProgress_inv_step_ge hpoly hEpos hTk hρ_le

private lemma gershgorin_step_safe [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ} {ω l : ℝ}
    (hω₀ : 0 < ω) (hω₂ : ω < 2) (hl_pos : 0 < l) (hl : gramInfNorm U ≤ l)
    (hG : gramMatrix U ≠ 0) :
    0 < ω / l ∧ ω / l < 2 / gramMaxEig U := by
  have hρ_pos : 0 < gramMaxEig U := gramMaxEig_pos_of_ne_zero hG
  have hρ_le : gramMaxEig U ≤ l := (gramMaxEig_le_gramInfNorm U).trans hl
  refine ⟨div_pos hω₀ hl_pos, ?_⟩
  rw [div_lt_div_iff₀ hl_pos hρ_pos]
  nlinarith

/-- **Amplified Gershgorin block-geometry linear rate (`app_a_theory.tex` Eq. 324–328)**:
for fixed `0 < ω < 2`, Gershgorin step `α_k = ω / l_k` with `0 < l_k`, `‖G_B‖_∞ ≤ l_k ≤ lBar`,
`T_k ≥ Tunder ≥ 1`, capture `τ_k ≥ τUnder > 0`, Rayleigh bound `r_k ≤ rBar` on infeasible
iterates, and error bound `d_k² ≤ κ₂² Ψ_k`, setting
`wUnder = τUnder * max(ω (2 - ω) / lBar, (Tunder / (Tunder + ξ_ω)) * (rBar + lBar / (ω Tunder))⁻¹)`
gives `d_K² ≤ (1 - wUnder / κ₂²)^K d_0²` for all `K`. -/
theorem block_geometry_linear_rate_gershgorin [NeZero b] {ε ω lBar τUnder rBar κ2 : ℝ}
    {Tunder : ℕ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {select : ℕ → ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {l : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ}
    {depth : ℕ → ℕ → ℕ} {S : ℕ → ℕ} {z0 : EuclideanSpace ℝ (Fin q)}
    (hω₀ : 0 < ω) (hω₂ : ω < 2) (hlBar : 0 < lBar) (hτ : 0 < τUnder)
    (hTunder : 1 ≤ Tunder) (hκ2 : 0 < κ2) (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ k i, a i (outerIter ε h a select (fun k t U ↦ ω / l k t U) depth S z0 k) ∈
      Optimization.hilbertSubdiff (h i)
        (outerIter ε h a select (fun k t U ↦ ω / l k t U) depth S z0 k))
    (hl : ∀ k t (idx : Fin b → Fin m),
      let zk := outerIter ε h a select (fun k t U ↦ ω / l k t U) depth S z0 k
      let U := blockMatrix (fullRowMatrix ε (fun i ↦ a i zk)) idx
      0 < l k t U ∧ gramInfNorm U ≤ l k t U ∧ l k t U ≤ lBar)
    (hS : ∀ k, 1 ≤ S k) (hT : ∀ k, Tunder ≤ depth k 0)
    (hcapture : ∀ k,
      let zk := outerIter ε h a select (fun k t U ↦ ω / l k t U) depth S z0 k
      let Ubar := fullRowMatrix ε (fun i ↦ a i zk)
      let sbar := fullResidual ε h (fun i ↦ a i zk) zk
      τUnder * totalNormViolationSq ε h (fun i ↦ a i zk) zk ≤
        blockEnergy (innerStepResidual Ubar sbar zk (select k) (fun t U ↦ ω / l k t U) (depth k)
          (fun _ ↦ 1) 0))
    (hRayleigh : ∀ k,
      let zk := outerIter ε h a select (fun k t U ↦ ω / l k t U) depth S z0 k
      let Ubar := fullRowMatrix ε (fun i ↦ a i zk)
      let sbar := fullResidual ε h (fun i ↦ a i zk) zk
      let U0 := innerStepMatrix Ubar sbar zk (select k) (fun t U ↦ ω / l k t U) (depth k)
        (fun _ ↦ 1) 0
      let s0 := innerStepResidual Ubar sbar zk (select k) (fun t U ↦ ω / l k t U) (depth k)
        (fun _ ↦ 1) 0
      0 < blockEnergy s0 → blockRayleigh U0 s0 ≤ rBar)
    (hEB : ∀ k,
      let zk := outerIter ε h a select (fun k t U ↦ ω / l k t U) depth S z0 k
      (Metric.infDist zk (feasibleSet h)) ^ 2 ≤
        κ2 ^ 2 * totalNormViolationSq ε h (fun i ↦ a i zk) zk) :
    let z := outerIter ε h a select (fun k t U ↦ ω / l k t U) depth S z0
    let wUnder := τUnder * max (ω * (2 - ω) / lBar)
      (((Tunder : ℝ) / ((Tunder : ℝ) + overshootPenalty ω)) *
        (rBar + lBar / (ω * (Tunder : ℝ)))⁻¹)
    ∀ K, (Metric.infDist (z K) (feasibleSet h)) ^ 2 ≤
      (1 - wUnder / κ2 ^ 2) ^ K * (Metric.infDist z0 (feasibleSet h)) ^ 2 := by
  dsimp only
  set stepSize : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ := fun k t U ↦ ω / l k t U
  set z := outerIter ε h a select stepSize depth S z0
  set wUnder : ℝ := τUnder * max (ω * (2 - ω) / lBar)
    (((Tunder : ℝ) / ((Tunder : ℝ) + overshootPenalty ω)) *
      (rBar + lBar / (ω * (Tunder : ℝ)))⁻¹)
  have hTunder_pos : (0 : ℝ) < (Tunder : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hTunder)
  have hξ_nn : 0 ≤ overshootPenalty ω := overshootPenalty_nonneg hω₂
  have hbase_pos : 0 < ω * (2 - ω) / lBar := div_pos (mul_pos hω₀ (by linarith)) hlBar
  have hw_pos : 0 < wUnder := mul_pos hτ (lt_of_lt_of_le hbase_pos (le_max_left _ _))
  refine outer_linear_rate_const_weight hne hsub
    (fun k t _ ↦ by
      dsimp only
      rw [innerStepMatrix_def]
      exact gershgorin_step_safe hω₀ hω₂ (hl k t _).1 (hl k t _).2.1) hS hκ2 hw_pos hEB
    fun k ↦ ?_
  dsimp only
  set Ubar := fullRowMatrix ε (fun i ↦ a i (z k))
  set sbar := fullResidual ε h (fun i ↦ a i (z k)) (z k)
  set idx0 := innerStepIdx Ubar sbar (z k) (select k) (stepSize k) (depth k) (fun _ ↦ 1) 0
  set U0 := innerStepMatrix Ubar sbar (z k) (select k) (stepSize k) (depth k) (fun _ ↦ 1) 0
  set s0 := innerStepResidual Ubar sbar (z k) (select k) (stepSize k) (depth k) (fun _ ↦ 1) 0
  rw [innerStepProgress_def, innerStepDual_def]
  change wUnder * totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k) ≤
    dualProgress U0 s0 (dualPGD U0 s0 (ω / l k 0 U0) (depth k 0))
  have hlk0 := hl k 0 idx0
  dsimp only at hlk0
  rw [← show U0 = blockMatrix Ubar idx0 from innerStepMatrix_def ..] at hlk0
  obtain ⟨hl0_pos, hinf_le, hl_le⟩ := hlk0
  rcases eq_or_lt_of_le (blockEnergy_nonneg s0) with hE0 | hEpos
  · have hΨ0 : totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k) = 0 := by
      have hcap := hcapture k
      nlinarith [totalNormViolationSq_nonneg ε h (fun i ↦ a i (z k)) (z k)]
    rw [hΨ0, mul_zero, dualPGD_eq_zero_of_energy_eq_zero U0 (div_nonneg hω₀.le hl0_pos.le)
      hE0.symm (depth k 0), dualProgress_zero]
  · have hpoly : (blockPolyhedron U0 s0).Nonempty :=
      firstBlock_polyhedron_nonempty (select k) (stepSize k) (depth k) hne (hsub k)
    have hTk : 1 ≤ depth k 0 := hTunder.trans (hT k)
    have hTk_pos : (0 : ℝ) < (depth k 0 : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hTk)
    have hTk_ge : (Tunder : ℝ) ≤ (depth k 0 : ℝ) := Nat.cast_le.mpr (hT k)
    have h1_le : ω * (2 - ω) / lBar ≤ ω * (2 - ω) / l k 0 U0 :=
      div_le_div_of_nonneg_left (mul_pos hω₀ (by linarith)).le hl0_pos hl_le
    have hfrac_le : (Tunder : ℝ) / ((Tunder : ℝ) + overshootPenalty ω) ≤
        (depth k 0 : ℝ) / ((depth k 0 : ℝ) + overshootPenalty ω) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hden_pos : 0 < blockRayleigh U0 s0 + l k 0 U0 / (ω * (depth k 0 : ℝ)) :=
      add_pos (blockRayleigh_pos_and_le_maxEig hpoly hEpos).1
        (div_pos hl0_pos (mul_pos hω₀ hTk_pos))
    have hden_le : blockRayleigh U0 s0 + l k 0 U0 / (ω * (depth k 0 : ℝ)) ≤
        rBar + lBar / (ω * (Tunder : ℝ)) :=
      add_le_add (hRayleigh k hEpos) (div_le_div₀ hlBar.le hl_le (mul_pos hω₀ hTunder_pos)
        (mul_le_mul_of_nonneg_left hTk_ge hω₀.le))
    have h2_le : ((Tunder : ℝ) / ((Tunder : ℝ) + overshootPenalty ω)) *
          (rBar + lBar / (ω * (Tunder : ℝ)))⁻¹ ≤
        ((depth k 0 : ℝ) / ((depth k 0 : ℝ) + overshootPenalty ω)) *
          (blockRayleigh U0 s0 + l k 0 U0 / (ω * (depth k 0 : ℝ)))⁻¹ :=
      mul_le_mul hfrac_le ((inv_le_inv₀ (hden_pos.trans_le hden_le) hden_pos).mpr hden_le)
        (inv_nonneg.mpr (hden_pos.trans_le hden_le).le) (div_nonneg hTk_pos.le (by linarith))
    calc
      wUnder * totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k)
          = (τUnder * totalNormViolationSq ε h (fun i ↦ a i (z k)) (z k)) *
              max (ω * (2 - ω) / lBar) (((Tunder : ℝ) / ((Tunder : ℝ) + overshootPenalty ω)) *
                (rBar + lBar / (ω * (Tunder : ℝ)))⁻¹) := by dsimp only [wUnder]; ring
      _ ≤ blockEnergy s0 * max (ω * (2 - ω) / lBar)
            (((Tunder : ℝ) / ((Tunder : ℝ) + overshootPenalty ω)) *
              (rBar + lBar / (ω * (Tunder : ℝ)))⁻¹) :=
            mul_le_mul_of_nonneg_right (hcapture k) (hbase_pos.le.trans (le_max_left ..))
      _ ≤ blockEnergy s0 * max (ω * (2 - ω) / l k 0 U0)
            (((depth k 0 : ℝ) / ((depth k 0 : ℝ) + overshootPenalty ω)) *
              (blockRayleigh U0 s0 + l k 0 U0 / (ω * (depth k 0 : ℝ)))⁻¹) :=
            mul_le_mul_of_nonneg_left (max_le_max h1_le h2_le) hEpos.le
      _ ≤ dualProgress U0 s0 (dualPGD U0 s0 (ω / l k 0 U0) (depth k 0)) :=
            dualProgress_gershgorin_finite_depth_ge hpoly hEpos hω₀ hω₂ hinf_le hTk

/-- **Fixed top-`b` Gershgorin outer weight constant with general upper bound `l_B ≤ lBar`
(`app_a_theory.tex` L308)**: for `0 < ω < 2`, `‖G_B‖_∞ ≤ l_B ≤ lBar`, `0 < l_B`, `1 ≤ T`, and
top-`b` selection at `t = 0`, the first-block progress satisfies
`c_{k,0} ≥ (ω (2 - ω) b / (m lBar)) * Ψ_k`. -/
theorem gershgorin_topB_weight_ge_of_infNorm_le [NeZero b] [NeZero m] {ε ω lBar : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z : EuclideanSpace ℝ (Fin q)}
    {select : ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {l : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ} {depth : ℕ → ℕ}
    (hω₀ : 0 < ω) (hω₂ : ω < 2) (hlBar : 0 < lBar) (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ i, a i ∈ Optimization.hilbertSubdiff (h i) z)
    (htop : ∀ δ, IsTopBSelection δ (select 0 δ))
    (hl : ∀ idx : Fin b → Fin m,
      let U := blockMatrix (fullRowMatrix ε a) idx
      0 < l 0 U ∧ gramInfNorm U ≤ l 0 U ∧ l 0 U ≤ lBar)
    (hT0 : 1 ≤ depth 0) :
    (ω * (2 - ω) * (b : ℝ) / ((m : ℝ) * lBar)) * totalNormViolationSq ε h a z ≤
      innerStepProgress (fullRowMatrix ε a) (fullResidual ε h a z) z
        select (fun t U ↦ ω / l t U) depth (fun _ ↦ 1) 0 := by
  have hcoef : ω * (2 - ω) * (b : ℝ) / ((m : ℝ) * lBar) =
      (ω * (2 - ω) / lBar) * ((b : ℝ) / (m : ℝ)) := by ring
  rw [hcoef]
  refine firstBlock_progress_ge_of_topB (div_nonneg (mul_pos hω₀ (by linarith)).le hlBar.le) hne
    hsub htop (fun idx ↦ div_nonneg hω₀.le (hl idx).1.le) fun idx s hpoly hEpos ↦ ?_
  set U := blockMatrix (fullRowMatrix ε a) idx
  obtain ⟨hl0_pos, hinf_le, hl_le⟩ := hl idx
  have hle : ω * (2 - ω) / lBar ≤ ω * (2 - ω) / l 0 U :=
    div_le_div_of_nonneg_left (mul_pos hω₀ (by linarith)).le hl0_pos hl_le
  exact (mul_le_mul_of_nonneg_right hle hEpos.le).trans
    (dualProgress_ge_gershgorin hpoly hω₀ hω₂ hinf_le hl0_pos hT0)

/-- **Fixed top-`b` Gershgorin outer weight constant using unit-norm rows (`app_a_theory.tex`
L308)**: since every normalized row has norm `≤ 1`, `‖G_B‖_∞ ≤ b`, so choosing `l_B = ‖G_B‖_∞`
(on nonzero blocks) or any `l_B ∈ [‖G_B‖_∞, b]` gives `w_k ≥ (b / m) * (ω (2 - ω) / b) =
ω (2 - ω) / m` and first-block progress `c_{k,0} ≥ (ω (2 - ω) / m) * Ψ_k`. -/
theorem gershgorin_topB_weight_ge_unit_rows [NeZero b] [NeZero m] {ε ω : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z : EuclideanSpace ℝ (Fin q)}
    {select : ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {l : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ} {depth : ℕ → ℕ}
    (hω₀ : 0 < ω) (hω₂ : ω < 2) (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ i, a i ∈ Optimization.hilbertSubdiff (h i) z)
    (htop : ∀ δ, IsTopBSelection δ (select 0 δ))
    (hl_pos : ∀ idx : Fin b → Fin m, 0 < l 0 (blockMatrix (fullRowMatrix ε a) idx))
    (hl_ge : ∀ idx : Fin b → Fin m,
      gramInfNorm (blockMatrix (fullRowMatrix ε a) idx) ≤ l 0 (blockMatrix (fullRowMatrix ε a) idx))
    (hl_le : ∀ idx : Fin b → Fin m, l 0 (blockMatrix (fullRowMatrix ε a) idx) ≤ (b : ℝ))
    (hT0 : 1 ≤ depth 0) :
    ((b : ℝ) / (m : ℝ)) * (ω * (2 - ω) / (b : ℝ)) = ω * (2 - ω) / (m : ℝ) ∧
    (ω * (2 - ω) / (m : ℝ)) * totalNormViolationSq ε h a z ≤
      innerStepProgress (fullRowMatrix ε a) (fullResidual ε h a z) z
        select (fun t U ↦ ω / l t U) depth (fun _ ↦ 1) 0 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  have hcancel : ((b : ℝ) / (m : ℝ)) * (ω * (2 - ω) / (b : ℝ)) = ω * (2 - ω) / (m : ℝ) := by
    field_simp [hb_pos.ne']
  refine ⟨hcancel, ?_⟩
  have hcoef : ω * (2 - ω) / (m : ℝ) = (ω * (2 - ω) / (b : ℝ)) * ((b : ℝ) / (m : ℝ)) := by
    rw [← hcancel]; ring
  rw [hcoef]
  refine firstBlock_progress_ge_of_topB (div_nonneg (mul_pos hω₀ (by linarith)).le hb_pos.le) hne
    hsub htop (fun idx ↦ div_nonneg hω₀.le (hl_pos idx).le) fun idx s hpoly hEpos ↦ ?_
  set U := blockMatrix (fullRowMatrix ε a) idx
  have hle : ω * (2 - ω) / (b : ℝ) ≤ ω * (2 - ω) / l 0 U :=
    div_le_div_of_nonneg_left (mul_pos hω₀ (by linarith)).le (hl_pos idx) (hl_le idx)
  exact (mul_le_mul_of_nonneg_right hle hEpos.le).trans
    (dualProgress_ge_gershgorin hpoly hω₀ hω₂ (hl_ge idx) (hl_pos idx) hT0)

/-- **Exact `l_B = gramInfNorm U` Gershgorin constant**: directly instantiates
`gramInfNorm_blockMatrix_fullRowMatrix_le` to verify `‖G_B‖_∞ ≤ b` and
`c_{k,0} ≥ (ω (2 - ω) / m) * Ψ_k` on normalized rows when `l_B = ‖G_B‖_∞`. -/
theorem gershgorin_topB_exact_infNorm [NeZero b] [NeZero m] {ε ω : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z : EuclideanSpace ℝ (Fin q)}
    {select : ℕ → (Fin m → ℝ) → (Fin b → Fin m)} {depth : ℕ → ℕ}
    (hω₀ : 0 < ω) (hω₂ : ω < 2) (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ i, a i ∈ Optimization.hilbertSubdiff (h i) z)
    (htop : ∀ δ, IsTopBSelection δ (select 0 δ)) (hT0 : 1 ≤ depth 0) :
    (ω * (2 - ω) / (m : ℝ)) * totalNormViolationSq ε h a z ≤
      innerStepProgress (fullRowMatrix ε a) (fullResidual ε h a z) z
        select (fun _ U ↦ if gramInfNorm U = 0 then 0 else ω / gramInfNorm U) depth
        (fun _ ↦ 1) 0 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  have hcoef : ω * (2 - ω) / (m : ℝ) = (ω * (2 - ω) / (b : ℝ)) * ((b : ℝ) / (m : ℝ)) := by
    field_simp [hb_pos.ne']
  rw [hcoef]
  refine firstBlock_progress_ge_of_topB (div_nonneg (mul_pos hω₀ (by linarith)).le hb_pos.le) hne
    hsub htop (fun idx ↦ ?_) fun idx s hpoly hEpos ↦ ?_
  · split_ifs
    · exact le_rfl
    · exact div_nonneg hω₀.le ((gramMaxEig_nonneg _).trans (gramMaxEig_le_gramInfNorm _))
  · set U := blockMatrix (fullRowMatrix ε a) idx
    have hinf_pos : 0 < gramInfNorm U :=
      (gramMaxEig_pos_of_ne_zero (gramMatrix_ne_zero_of_energy_pos hpoly hEpos)).trans_le
        (gramMaxEig_le_gramInfNorm U)
    simp only [hinf_pos.ne', ↓reduceIte]
    have hle : ω * (2 - ω) / (b : ℝ) ≤ ω * (2 - ω) / gramInfNorm U :=
      div_le_div_of_nonneg_left (mul_pos hω₀ (by linarith)).le hinf_pos
        (gramInfNorm_blockMatrix_fullRowMatrix_le ε a idx)
    exact (mul_le_mul_of_nonneg_right hle hEpos.le).trans
      (dualProgress_ge_gershgorin hpoly hω₀ hω₂ le_rfl hinf_pos hT0)

end BlockGeometryAndGershgorinRates

end Papers.arxiv_2610_38197
