module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Majdoub, "An extension of a
   critical Hardy--Rellich inequality: explicit constants and the sharp weight range",
   arXiv:2606.15668, https://arxiv.org/abs/2606.15668. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2606_15668.PointwiseBounds
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2606_15668.MainInequalities
import Papers.arxiv_2606_15668.WeightedCalderonZygmund
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Critical Exponent Obstructions, Sharp Weight Ranges, and Laplacian Corollaries

This module establishes under standard Lean axioms the critical-exponent obstructions, exact
weight-range characterizations, and Laplacian Hardy–Rellich inequalities on punctured Euclidean
space `ℝ^N \ {0}`:

* the Emden–Fowler logarithmic integral identities at the critical weight exponent `a = N` for
  radial test functions `radialFromLog N v` (`N ≥ 1`), and the exact equivalence between the
  radial Hardy–Rellich inequality at `a = N` and the one-dimensional translational inequality on
  `𝓓(⊤, ℝ)`;
* smooth long-plateau bump families violating the Emden–Fowler critical inequality for every
  `N ≥ 1`, yielding failure of both the Hessian and Laplacian Hardy–Rellich inequalities at `a = N`
  already on the radial subspace;
* smooth non-radial dipole-cutoff counterexamples `u_M(x) = x_0 η(log ‖x‖ / M)` (`N ≥ 2`) proving
  that the unweighted (`a = 0`) critical Hardy–Rellich Hessian and Laplacian inequalities fail on
  all of `𝓓(puncturedEuclidean N, ℝ)` whenever `N ≥ 2`;
* necessary and sufficient weight-exponent characterizations (`iff` theorems) for the radial
  inequality (`a ≠ N` for `N ≥ 1`), the one-dimensional inequality (`a ≠ 1`), and the full
  non-radial Hessian inequality (`a ≠ 0 ∧ a ≠ N` for `N ≥ 2`);
* the weighted and unweighted Laplacian Hardy–Rellich inequalities obtained via the Muckenhoupt
  $A_N(\mathbb{R}^N)$ weighted Calderón–Zygmund estimate on `-N < a < N(N - 1)` (`a ∉ {0, N}` on
  general test functions, `a ≠ N` on radial test functions, and `a ≠ 1` in dimension one with sharp
  constant `1 / |1 - a|`).

## Main declarations

* `Papers.arxiv_2606_15668.integral_norm_gradient_radialFromLog_at_dim`,
  `integral_hessianHSNorm_radialFromLog_at_dim`,
  `radial_hardy_rellich_at_dim_iff_emdenFowler`
* `Papers.arxiv_2606_15668.not_exists_emdenFowler_critical_bound`,
  `not_exists_radial_hardy_rellich_at_dim`,
  `not_exists_hardy_rellich_hessian_at_dim`,
  `not_exists_radial_hardy_rellich_laplacian_at_dim`,
  `not_exists_hardy_rellich_laplacian_at_dim`
* `Papers.arxiv_2606_15668.not_exists_unweighted_hardy_rellich_hessian`,
  `not_exists_pos_unweighted_hardy_rellich_hessian`,
  `not_exists_unweighted_hardy_rellich_laplacian`,
  `not_exists_pos_unweighted_hardy_rellich_laplacian`
* `Papers.arxiv_2606_15668.exists_radial_hardy_rellich_hessian_iff`,
  `exists_hardy_rellich_hessian_dim_one_iff`,
  `exists_hardy_rellich_hessian_iff`
* `Papers.arxiv_2606_15668.exists_weighted_hardy_rellich_laplacian`,
  `exists_weighted_hardy_rellich_laplacian_two`,
  `exists_radial_weighted_hardy_rellich_laplacian`,
  `weighted_hardy_rellich_laplacian_dim_one`,
  `unweighted_hardy_rellich_laplacian_dim_one`,
  `exists_gt_mul_unweighted_hardy_rellich_laplacian_dim_one`,
  `exists_radial_unweighted_hardy_rellich_laplacian`,
  `exists_weighted_hardy_rellich_laplacian_lt_one`,
  `exists_weighted_hardy_rellich_laplacian_iff_of_mem_muckenhoupt`,
  `exists_radial_weighted_hardy_rellich_laplacian_iff_of_mem_muckenhoupt`

## Source correspondence

* `Final12062026.tex`:
  * Section 1, Theorem 1.1:
    `unweighted_hardy_rellich_laplacian_dim_one`,
    `exists_gt_mul_unweighted_hardy_rellich_laplacian_dim_one`,
    `exists_radial_unweighted_hardy_rellich_laplacian`,
    `not_exists_unweighted_hardy_rellich_laplacian`.
  * Section 1, Corollary 1.3:
    `exists_weighted_hardy_rellich_laplacian_lt_one`,
    `weighted_hardy_rellich_laplacian_dim_one`.
  * Section 1, Theorem 1.5:
    `exists_radial_hardy_rellich_hessian_iff`,
    `exists_hardy_rellich_hessian_dim_one_iff`,
    `exists_hardy_rellich_hessian_iff`.
  * Section 1, Corollary 1.6 and Section 3.6:
    `exists_weighted_hardy_rellich_laplacian`,
    `exists_weighted_hardy_rellich_laplacian_two`,
    `exists_radial_weighted_hardy_rellich_laplacian`.
  * Section 3.6, Remark 3.4 (lines 526–531):
    `not_exists_radial_hardy_rellich_laplacian_at_dim`,
    `not_exists_hardy_rellich_laplacian_at_dim`,
    `exists_weighted_hardy_rellich_laplacian_iff_of_mem_muckenhoupt`,
    `exists_radial_weighted_hardy_rellich_laplacian_iff_of_mem_muckenhoupt`.
  * Section 4 (lines 533–592):
    `integral_norm_gradient_radialFromLog_at_dim`,
    `integral_hessianHSNorm_radialFromLog_at_dim`,
    `radial_hardy_rellich_at_dim_iff_emdenFowler`,
    `not_exists_emdenFowler_critical_bound`,
    `not_exists_radial_hardy_rellich_at_dim`,
    `not_exists_hardy_rellich_hessian_at_dim`.

## Formalization Notes

* In `arXiv:2606.15668v1` (Theorem 1.1 citing Castro, Corollary 1.3, Theorem 1.4, Theorem 1.5, and
  Corollary 1.6), the unweighted case `a = 0` for `N ≥ 2` on `C_c^∞(ℝ^N \ {0})` is inherited from
  `arXiv:2511.16537`. As proved in `not_exists_unweighted_hardy_rellich_hessian` and
  `not_exists_unweighted_hardy_rellich_laplacian` via the smooth compactly supported dipole family
  `u_M(x) = x_0 η(log ‖x‖ / M)`, no finite constant satisfies the unweighted (`a = 0`) Hessian or
  Laplacian inequality on all of `C_c^∞(ℝ^N \ {0})` when `N ≥ 2`. On radial test functions
  (`N ≥ 1`) and in dimension `N = 1`, `a = N` is indeed the sole excluded exponent (`a = 0` holds),
  whereas on general test functions in dimension `N ≥ 2` the sharp admissible set is
  `a ∉ {0, N}`. Accordingly, `exists_hardy_rellich_hessian_iff`,
  `exists_weighted_hardy_rellich_laplacian`, `exists_weighted_hardy_rellich_laplacian_two`, and
  `exists_weighted_hardy_rellich_laplacian_lt_one` include `a ≠ 0` when `2 ≤ N`, while their radial
  and one-dimensional counterparts hold at `a = 0`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2606_15668

/-! ### 1. Critical-exponent (`a = N`) Emden–Fowler reduction on radial test functions -/

private theorem nontrivial_euclideanSpace {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) := by
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  exact ⟨⟨e₀, 0, fun h ↦ by simp [h] at he₀⟩⟩

private theorem toSphere_real_univ_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < ((volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere).real Set.univ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hball_pos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)
  exact mul_pos hN_pos (ENNReal.toReal_pos hball_pos.ne' measure_ball_lt_top.ne)

private theorem sq_rpow_half_eq_pow (N : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (z ^ 2) ^ ((N : ℝ) / 2) = z ^ N := by
  rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hz]
  have hexp : ((2 : ℕ) : ℝ) * ((N : ℝ) / 2) = (N : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]

private theorem logProfile_comp_norm_eq {N : ℕ} (v : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (radialFromLog N v : EuclideanSpace ℝ (Fin N) → ℝ) =
      fun y ↦ if ‖y‖ = 0 then 0 else v (Real.log ‖y‖) := by
  ext y
  rcases eq_or_ne y 0 with rfl | hy
  · rw [radialFromLog_apply_zero, norm_zero]; simp
  · rw [radialFromLog_apply_of_ne_zero v hy]; simp [norm_ne_zero_iff.mpr hy]

private theorem hasDerivAt_logProfile (v : 𝓓((⊤ : Opens ℝ), ℝ)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ if s = 0 then 0 else v (Real.log s))
      (deriv v (Real.log r) * r⁻¹) r := by
  have hv_diff : Differentiable ℝ v :=
    (v.contDiff.of_le (by simp) : ContDiff ℝ 1 v).differentiable one_ne_zero
  refine ((hv_diff (Real.log r)).hasDerivAt.comp r
    (Real.hasDerivAt_log hr.ne')).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
  simp [hs.ne']

private theorem iteratedDeriv_two_logProfile (v : 𝓓((⊤ : Opens ℝ), ℝ)) {r : ℝ} (hr : 0 < r) :
    iteratedDeriv 2 (fun s : ℝ ↦ if s = 0 then 0 else v (Real.log s)) r =
      (iteratedDeriv 2 v (Real.log r) - deriv v (Real.log r)) / r ^ 2 := by
  let ψ : ℝ → ℝ := fun s ↦ if s = 0 then 0 else v (Real.log s)
  have hdv_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv v) := (contDiff_infty_iff_deriv.mp v.contDiff).2
  have hdv_diff : Differentiable ℝ (deriv v) :=
    (hdv_smooth.of_le (by simp) : ContDiff ℝ 1 (deriv v)).differentiable one_ne_zero
  have hψ_deriv_ev : deriv ψ =ᶠ[𝓝 r] fun s ↦ deriv v (Real.log s) * s⁻¹ := by
    filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
    exact (hasDerivAt_logProfile v hs).deriv
  change iteratedDeriv 2 ψ r = (iteratedDeriv 2 v (Real.log r) - deriv v (Real.log r)) / r ^ 2
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one, hψ_deriv_ev.deriv_eq]
  have hd1 : HasDerivAt (fun s : ℝ ↦ deriv v (Real.log s))
      (deriv (deriv v) (Real.log r) * r⁻¹) r :=
    (hdv_diff (Real.log r)).hasDerivAt.comp r (Real.hasDerivAt_log hr.ne')
  have hmul := hd1.mul (hasDerivAt_inv hr.ne')
  have hfun : (fun s : ℝ ↦ deriv v (Real.log s) * s⁻¹) =
      (fun s ↦ deriv v (Real.log s)) * Inv.inv := rfl
  rw [hfun, hmul.deriv]
  field_simp [hr.ne']
  ring

private theorem contDiffOn_two_logProfile (v : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ContDiffOn ℝ 2 (fun s : ℝ ↦ if s = 0 then 0 else v (Real.log s)) (Set.Ioi 0) := by
  have hcomp : ContDiffOn ℝ 2 (fun s : ℝ ↦ v (Real.log s)) (Set.Ioi 0) := by
    intro r (hr : 0 < r)
    exact (((v.contDiff.of_le (by simp) : ContDiff ℝ 2 v).contDiffAt).comp r
      (Real.contDiffAt_log.mpr hr.ne')).contDiffWithinAt
  exact hcomp.congr fun r (hr : 0 < r) ↦ by simp [hr.ne']

private theorem integral_polar_at_dim_eq {N : ℕ} (hN : 1 ≤ N)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF_int : Integrable F volume) (G : ℝ → ℝ)
    (hray : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ {r : ℝ}, 0 < r →
      F (r • ω.1) = G (Real.log r) / r ^ (2 * N) * r ^ (N : ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin N), F x =
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere).real Set.univ *
        ∫ t : ℝ, G t := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hF_int, finrank_euclideanSpace_fin]
  have hray_eq : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      (∫ r in Set.Ioi (0 : ℝ), r ^ (N - 1) • F (r • ω.1)) = ∫ t : ℝ, G t := by
    intro ω
    have hcongr : ∫ r in Set.Ioi (0 : ℝ), r ^ (N - 1) • F (r • ω.1) =
        ∫ r in Set.Ioi (0 : ℝ), r⁻¹ • G (Real.log r) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [smul_eq_mul, smul_eq_mul, hray ω hr, Real.rpow_natCast]
      have hpow1 : r * r ^ (N - 1) = r ^ N := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hN]
      have hpow2 : r ^ (2 * N) = r ^ N * r ^ N := by rw [two_mul, pow_add]
      field_simp [hr.ne', pow_ne_zero N hr.ne']
      rw [hpow2]
      linear_combination G (Real.log r) * r ^ N * hpow1
    rw [hcongr, integral_comp_log_Ioi_zero]
  rw [integral_congr_ae (ae_of_all _ hray_eq), integral_const, smul_eq_mul]

/-- **Emden–Fowler identity for the critical `∇(u / ‖x‖)` integral at `a = N`.**
For `1 ≤ N` and any one-dimensional test function `v ∈ 𝓓(⊤, ℝ)`,
$$\int_{\mathbb{R}^N} \left\|\nabla\left(\frac{v(\log \|x\|)}{\|x\|}\right)\right\|^N
  \|x\|^N\,\mathrm{d}x
  = \omega_{N - 1} \int_{\mathbb{R}} |v'(t) - v(t)|^N\,\mathrm{d}t.$$ -/
theorem integral_norm_gradient_radialFromLog_at_dim {N : ℕ} (hN : 1 ≤ N)
    (v : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        ‖gradient (fun y ↦ radialFromLog N v y / ‖y‖) x‖ ^ N * ‖x‖ ^ (N : ℝ) =
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere).real Set.univ *
        ∫ t : ℝ, |deriv v t - v t| ^ N := by
  let ψ : ℝ → ℝ := fun s ↦ if s = 0 then 0 else v (Real.log s)
  refine integral_polar_at_dim_eq hN
    (integrable_norm_gradient_div_norm_pow_mul_rpow hN (N : ℝ) (radialFromLog N v))
    (fun t ↦ |deriv v t - v t| ^ N) fun ω r hr ↦ ?_
  have hnorm : ‖r • ω.1‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
  have hu_eq : (fun y : EuclideanSpace ℝ (Fin N) ↦ radialFromLog N v y / ‖y‖) =
      fun y ↦ ψ ‖y‖ / ‖y‖ := by
    ext y; rw [congrFun (logProfile_comp_norm_eq v) y]
  have hψ_r : r * deriv ψ r - ψ r = deriv v (Real.log r) - v (Real.log r) := by
    rw [(hasDerivAt_logProfile v hr).deriv]
    simp only [ψ, hr.ne', ↓reduceIte]
    field_simp [hr.ne']
  rw [hu_eq, norm_gradient_comp_norm_div_norm ω hr (hasDerivAt_logProfile v hr).differentiableAt,
    hψ_r, hnorm, div_pow, ← pow_mul]

/-- **Emden–Fowler identity for the critical Hilbert–Schmidt Hessian integral at `a = N`.**
For `1 ≤ N` and any one-dimensional test function `v ∈ 𝓓(⊤, ℝ)`,
$$\int_{\mathbb{R}^N} |D^2(v(\log \|\cdot\|))(x)|^N \|x\|^N\,\mathrm{d}x
  = \omega_{N - 1} \int_{\mathbb{R}}
    \bigl((v''(t) - v'(t))^2 + (N - 1) v'(t)^2\bigr)^{N / 2}\,\mathrm{d}t.$$ -/
theorem integral_hessianHSNorm_radialFromLog_at_dim {N : ℕ} (hN : 1 ≤ N)
    (v : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        hessianHSNorm (radialFromLog N v) x ^ N * ‖x‖ ^ (N : ℝ) =
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere).real Set.univ *
        ∫ t : ℝ,
          ((iteratedDeriv 2 v t - deriv v t) ^ 2 +
            ((N : ℝ) - 1) * deriv v t ^ 2) ^ ((N : ℝ) / 2) := by
  let Q : ℝ → ℝ := fun t ↦
    (iteratedDeriv 2 v t - deriv v t) ^ 2 + ((N : ℝ) - 1) * deriv v t ^ 2
  have hN1_nn : 0 ≤ (N : ℝ) - 1 := by
    linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
  have hQ_nn : ∀ t, 0 ≤ Q t := fun t ↦
    add_nonneg (sq_nonneg _) (mul_nonneg hN1_nn (sq_nonneg _))
  refine integral_polar_at_dim_eq hN
    (integrable_hessianHSNorm_pow_mul_rpow hN (N : ℝ) (radialFromLog N v))
    (fun t ↦ Q t ^ ((N : ℝ) / 2)) fun ω r hr ↦ ?_
  have hnorm : ‖r • ω.1‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
  have hsq : hessianHSNorm (radialFromLog N v) (r • ω.1) ^ 2 = Q (Real.log r) / r ^ 4 := by
    rw [logProfile_comp_norm_eq v,
      sq_hessianHSNorm_comp_norm hN (contDiffOn_two_logProfile v) ω hr,
      iteratedDeriv_two_logProfile v hr, (hasDerivAt_logProfile v hr).deriv]
    dsimp [Q]
    field_simp [hr.ne']
  have hpow : hessianHSNorm (radialFromLog N v) (r • ω.1) ^ N =
      Q (Real.log r) ^ ((N : ℝ) / 2) / r ^ (2 * N) := by
    rw [← sq_rpow_half_eq_pow N (hessianHSNorm_nonneg _ _), hsq,
      Real.div_rpow (hQ_nn _) (pow_nonneg hr.le 4)]
    congr 1
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, sq_rpow_half_eq_pow N (sq_nonneg r), ← pow_mul]
  rw [hpow, hnorm]

/-- **Equivalence between the radial Hardy–Rellich inequality at `a = N` and the Emden–Fowler
inequality on `𝓓(⊤, ℝ)`.** -/
theorem radial_hardy_rellich_at_dim_iff_emdenFowler {N : ℕ} (hN : 1 ≤ N) (C : ℝ) :
    (∀ u : 𝓓(puncturedEuclidean N, ℝ), IsRadial (u : EuclideanSpace ℝ (Fin N) → ℝ) →
      ∫ x, ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ (N : ℝ) ≤
        C * ∫ x, hessianHSNorm u x ^ N * ‖x‖ ^ (N : ℝ)) ↔
    (∀ v : 𝓓((⊤ : Opens ℝ), ℝ),
      ∫ t : ℝ, |deriv v t - v t| ^ N ≤
        C * ∫ t : ℝ,
          ((iteratedDeriv 2 v t - deriv v t) ^ 2 +
            ((N : ℝ) - 1) * deriv v t ^ 2) ^ ((N : ℝ) / 2)) := by
  have hω_pos := toSphere_real_univ_pos hN
  constructor
  · intro h v
    have hv := h (radialFromLog N v) (isRadial_radialFromLog N v)
    rw [integral_norm_gradient_radialFromLog_at_dim hN v,
      integral_hessianHSNorm_radialFromLog_at_dim hN v, ← mul_left_comm] at hv
    exact le_of_mul_le_mul_left hv hω_pos
  · intro h u hu
    obtain ⟨v, rfl⟩ := (isRadial_testFunction_iff_exists_radialFromLog hN u).mp hu
    rw [integral_norm_gradient_radialFromLog_at_dim hN v,
      integral_hessianHSNorm_radialFromLog_at_dim hN v, ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h v) hω_pos.le

/-! ### 2. Long-plateau bump family and failure at `a = N` -/

private noncomputable def unitBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

@[simp]
private theorem unitBump_rIn : unitBump.rIn = 1 := rfl

@[simp]
private theorem unitBump_rOut : unitBump.rOut = 2 := rfl

private noncomputable def scaledBumpTestFunction {M : ℝ} (hM : 0 < M) :
    𝓓((⊤ : Opens ℝ), ℝ) where
  toFun t := unitBump (t / M)
  contDiff' := unitBump.contDiff.comp (contDiff_id.div_const M)
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -2 * M) (b := 2 * M)) fun t ht ↦ ?_
    rw [Function.mem_support] at ht
    have hmem : t / M ∈ Function.support (unitBump : ℝ → ℝ) := ht
    rw [unitBump.support_eq, unitBump_rOut, mem_ball_zero_iff, Real.norm_eq_abs, abs_div,
      abs_of_pos hM, div_lt_iff₀ hM] at hmem
    rw [mem_Icc]
    exact ⟨by linarith [(abs_lt.mp hmem).1], by linarith [(abs_lt.mp hmem).2]⟩
  tsupport_subset' := subset_univ _

private theorem scaledBumpTestFunction_apply {M : ℝ} (hM : 0 < M) (t : ℝ) :
    scaledBumpTestFunction hM t = unitBump (t / M) := by
  rfl

private theorem scaledBumpTestFunction_eq_one_of_abs_lt {M : ℝ} (hM : 0 < M) {t : ℝ}
    (ht : |t| < M) :
    scaledBumpTestFunction hM t = 1 := by
  rw [scaledBumpTestFunction_apply]
  refine unitBump.one_of_mem_closedBall ?_
  rw [unitBump_rIn, mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hM,
    div_le_iff₀ hM, one_mul]
  exact ht.le

private theorem scaledBumpTestFunction_eventuallyEq_one_of_abs_lt {M : ℝ} (hM : 0 < M) {t : ℝ}
    (ht : |t| < M) :
    (scaledBumpTestFunction hM : ℝ → ℝ) =ᶠ[𝓝 t] 1 := by
  have hopen : IsOpen {s : ℝ | |s| < M} := isOpen_lt continuous_abs continuous_const
  filter_upwards [hopen.mem_nhds ht] with s (hs : |s| < M)
  exact scaledBumpTestFunction_eq_one_of_abs_lt hM hs

private theorem scaledBumpTestFunction_eventuallyEq_zero_of_lt_abs {M : ℝ} (hM : 0 < M) {t : ℝ}
    (ht : 2 * M < |t|) :
    (scaledBumpTestFunction hM : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
  have hopen : IsOpen {s : ℝ | 2 * M < |s|} := isOpen_lt continuous_const continuous_abs
  filter_upwards [hopen.mem_nhds ht] with s (hs : 2 * M < |s|)
  rw [scaledBumpTestFunction_apply, Pi.zero_apply]
  refine Function.notMem_support.mp ?_
  rw [unitBump.support_eq, unitBump_rOut, mem_ball_zero_iff, Real.norm_eq_abs, abs_div,
    abs_of_pos hM]
  change ¬ |s| / M < 2
  rw [not_lt, le_div_iff₀ hM]
  linarith

private theorem deriv_scaledBumpTestFunction {M : ℝ} (hM : 0 < M) (t : ℝ) :
    deriv (scaledBumpTestFunction hM) t = deriv (unitBump : ℝ → ℝ) (t / M) * M⁻¹ := by
  have hd_bump : DifferentiableAt ℝ (unitBump : ℝ → ℝ) (t / M) :=
    ((unitBump.contDiff (n := 1)).differentiable one_ne_zero) (t / M)
  have hd_div : HasDerivAt (fun s : ℝ ↦ s / M) M⁻¹ t := by
    simpa [one_div] using (hasDerivAt_id t).div_const M
  exact (hd_bump.hasDerivAt.comp t hd_div).deriv

private theorem iteratedDeriv_two_scaledBumpTestFunction {M : ℝ} (hM : 0 < M) (t : ℝ) :
    iteratedDeriv 2 (scaledBumpTestFunction hM) t =
      iteratedDeriv 2 (unitBump : ℝ → ℝ) (t / M) * (M⁻¹) ^ 2 := by
  have hd1_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv (unitBump : ℝ → ℝ)) :=
    (contDiff_infty_iff_deriv.mp (unitBump.contDiff : ContDiff ℝ (⊤ : ℕ∞) _)).2
  have hd1_diff : DifferentiableAt ℝ (deriv (unitBump : ℝ → ℝ)) (t / M) :=
    ((hd1_smooth.of_le (by simp) : ContDiff ℝ 1 _).differentiable one_ne_zero) (t / M)
  have hd_div : HasDerivAt (fun s : ℝ ↦ s / M) M⁻¹ t := by
    simpa [one_div] using (hasDerivAt_id t).div_const M
  have hd_eq : deriv (scaledBumpTestFunction hM) =
      fun s ↦ deriv (unitBump : ℝ → ℝ) (s / M) * M⁻¹ :=
    funext (deriv_scaledBumpTestFunction hM)
  have hd2 : HasDerivAt (fun s : ℝ ↦ deriv (unitBump : ℝ → ℝ) (s / M) * M⁻¹)
      ((deriv (deriv (unitBump : ℝ → ℝ)) (t / M) * M⁻¹) * M⁻¹) t :=
    ((hd1_diff.hasDerivAt.comp t hd_div).mul_const M⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one, hd_eq, hd2.deriv]
  ring

private theorem exists_unitBump_jet_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ,
      |deriv (unitBump : ℝ → ℝ) s| ≤ B ∧ |iteratedDeriv 2 (unitBump : ℝ → ℝ) s| ≤ B := by
  have hd1_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv (unitBump : ℝ → ℝ)) :=
    (contDiff_infty_iff_deriv.mp (unitBump.contDiff : ContDiff ℝ (⊤ : ℕ∞) _)).2
  have hd2_smooth : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv 2 (unitBump : ℝ → ℝ)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (contDiff_infty_iff_deriv.mp hd1_smooth).2
  let K : ℝ → ℝ := fun s ↦
    max |deriv (unitBump : ℝ → ℝ) s| |iteratedDeriv 2 (unitBump : ℝ → ℝ) s|
  have hK_cont : Continuous K :=
    (hd1_smooth.continuous.abs).max (hd2_smooth.continuous.abs)
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-2 : ℝ) 2) hK_cont.continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun s ↦ ?_⟩
  by_cases hs : s ∈ Set.Icc (-2 : ℝ) 2
  · have hle : K s ≤ max B₀ 0 := by
      have h1 := hB₀ s hs
      rw [Real.norm_of_nonneg (le_max_of_le_left (abs_nonneg _))] at h1
      exact h1.trans (le_max_left _ _)
    exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
  · have hs_not : s ∉ tsupport (unitBump : ℝ → ℝ) := by
      rw [unitBump.tsupport_eq, unitBump_rOut, Real.closedBall_eq_Icc, zero_sub, zero_add]
      exact hs
    have hev0 : (unitBump : ℝ → ℝ) =ᶠ[𝓝 s] 0 := notMem_tsupport_iff_eventuallyEq.mp hs_not
    have hd1_0 : deriv (unitBump : ℝ → ℝ) s = 0 := by rw [hev0.deriv_eq]; simp
    have hd2_0 : iteratedDeriv 2 (unitBump : ℝ → ℝ) s = 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      have hd1_ev : deriv (unitBump : ℝ → ℝ) =ᶠ[𝓝 s] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hs_not] with τ hτ
        rw [(notMem_tsupport_iff_eventuallyEq.mp hτ).deriv_eq]; simp
      rw [hd1_ev.deriv_eq]; simp
    rw [hd1_0, hd2_0, abs_zero]
    exact ⟨le_max_right _ _, le_max_right _ _⟩

private theorem deriv_and_iteratedDeriv_two_scaledBump_zero_of_notMem_Icc {M : ℝ} (hM : 0 < M)
    {t : ℝ} (ht : t ∉ Set.Icc (-2 * M) (2 * M)) :
    deriv (scaledBumpTestFunction hM) t = 0 ∧
      iteratedDeriv 2 (scaledBumpTestFunction hM) t = 0 := by
  have habs : 2 * M < |t| := by
    by_contra hle; push Not at hle
    exact ht ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
  have hev0 := scaledBumpTestFunction_eventuallyEq_zero_of_lt_abs hM habs
  have hd1 : deriv (scaledBumpTestFunction hM) t = 0 := by rw [hev0.deriv_eq]; simp
  have hd2 : iteratedDeriv 2 (scaledBumpTestFunction hM) t = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hopen : IsOpen {s : ℝ | 2 * M < |s|} := isOpen_lt continuous_const continuous_abs
    have hd1_ev : deriv (scaledBumpTestFunction hM) =ᶠ[𝓝 t] 0 := by
      filter_upwards [hopen.mem_nhds habs] with s (hs : 2 * M < |s|)
      rw [(scaledBumpTestFunction_eventuallyEq_zero_of_lt_abs hM hs).deriv_eq]; simp
    rw [hd1_ev.deriv_eq]; simp
  exact ⟨hd1, hd2⟩

private theorem emdenFowler_lhs_ge_two_mul {N : ℕ} (hN : 1 ≤ N) {M : ℝ} (hM : 0 < M) :
    2 * M ≤ ∫ t : ℝ, |deriv (scaledBumpTestFunction hM) t - scaledBumpTestFunction hM t| ^ N := by
  have hN0 : N ≠ 0 := by omega
  let v := scaledBumpTestFunction hM
  let f : ℝ → ℝ := fun t ↦ |deriv v t - v t| ^ N
  have hv_d1 : ContDiff ℝ (⊤ : ℕ∞) (deriv v) := (contDiff_infty_iff_deriv.mp v.contDiff).2
  have hf_cont : Continuous f := (hv_d1.continuous.sub v.continuous).abs.pow N
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact v.hasCompactSupport fun t ht ↦ ?_
    by_contra hnot
    have hev0 : (v : ℝ → ℝ) =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hd0 : deriv v t = 0 := by rw [hev0.deriv_eq]; simp
    have hv0 : v t = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact ht (by simp [f, hd0, hv0, zero_pow hN0])
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hf_nn : ∀ t, 0 ≤ f t := fun t ↦ pow_nonneg (abs_nonneg _) N
  have h_on_Ioo : ∫ t in Set.Ioo (-M) M, f t = 2 * M := by
    have hcongr : ∫ t in Set.Ioo (-M) M, f t = ∫ _ in Set.Ioo (-M) M, (1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have habs : |t| < M := abs_lt.mpr ht
      have hd0 : deriv v t = 0 := by
        rw [(scaledBumpTestFunction_eventuallyEq_one_of_abs_lt hM habs).deriv_eq]; simp
      have hv1 : v t = 1 := scaledBumpTestFunction_eq_one_of_abs_lt hM habs
      simp [f, hd0, hv1]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo,
      max_eq_left (by linarith)]
    ring
  exact h_on_Ioo.symm.trans_le (setIntegral_le_integral hf_int (Eventually.of_forall hf_nn))

private theorem mul_inv_pow_le_one {N : ℕ} (hN : 1 ≤ N) {M : ℝ} (hM1 : 1 ≤ M) :
    M * (M⁻¹) ^ N ≤ 1 := by
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hpow : (M⁻¹) ^ N = M⁻¹ * (M⁻¹) ^ (N - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ, mul_comm]
  rw [hpow, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
  exact pow_le_one₀ (inv_nonneg.mpr hM.le) (inv_le_one_of_one_le₀ hM1)

private theorem scaledBump_jet_bounds {N : ℕ} {M B : ℝ} (hM1 : 1 ≤ M) (hB_nn : 0 ≤ B)
    (hB : ∀ s : ℝ, |deriv (unitBump : ℝ → ℝ) s| ≤ B ∧ |iteratedDeriv 2 (unitBump : ℝ → ℝ) s| ≤ B)
    (hN1_nn : 0 ≤ (N : ℝ) - 1) (t : ℝ) :
    |deriv (scaledBumpTestFunction (lt_of_lt_of_le zero_lt_one hM1)) t| ≤ B * M⁻¹ ∧
      ((iteratedDeriv 2 (scaledBumpTestFunction (lt_of_lt_of_le zero_lt_one hM1)) t -
          deriv (scaledBumpTestFunction (lt_of_lt_of_le zero_lt_one hM1)) t) ^ 2 +
        ((N : ℝ) - 1) *
          deriv (scaledBumpTestFunction (lt_of_lt_of_le zero_lt_one hM1)) t ^ 2) ≤
        ((2 * B) ^ 2 + ((N : ℝ) - 1) * B ^ 2) * (M⁻¹) ^ 2 := by
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let v := scaledBumpTestFunction hM
  have hM_inv_nn : 0 ≤ M⁻¹ := inv_nonneg.mpr hM.le
  have hM_inv_le : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
  have hd1_le : |deriv v t| ≤ B * M⁻¹ := by
    dsimp [v]; rw [deriv_scaledBumpTestFunction hM, abs_mul, abs_of_nonneg hM_inv_nn]
    exact mul_le_mul_of_nonneg_right (hB (t / M)).1 hM_inv_nn
  have hd2_le : |iteratedDeriv 2 v t| ≤ B * M⁻¹ := by
    dsimp [v]; rw [iteratedDeriv_two_scaledBumpTestFunction hM, abs_mul,
      abs_of_nonneg (sq_nonneg M⁻¹), sq]
    calc |iteratedDeriv 2 (unitBump : ℝ → ℝ) (t / M)| * (M⁻¹ * M⁻¹)
        ≤ B * (M⁻¹ * 1) := mul_le_mul (hB (t / M)).2
            (mul_le_mul_of_nonneg_left hM_inv_le hM_inv_nn) (by positivity) hB_nn
      _ = B * M⁻¹ := by ring
  have hdiff_le : |iteratedDeriv 2 v t - deriv v t| ≤ 2 * B * M⁻¹ :=
    (abs_sub _ _).trans ((add_le_add hd2_le hd1_le).trans_eq (by ring))
  have h1 : (iteratedDeriv 2 v t - deriv v t) ^ 2 ≤ (2 * B * M⁻¹) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
  have h2 : deriv v t ^ 2 ≤ (B * M⁻¹) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd1_le 2
  exact ⟨hd1_le, (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hN1_nn)).trans_eq (by ring)⟩

private theorem integral_le_four_mul_of_vanish_off_Icc {N : ℕ} (hN : 1 ≤ N) {M C : ℝ}
    (hM1 : 1 ≤ M) (hC_nn : 0 ≤ C) {g : ℝ → ℝ} (hg_int : Integrable g volume)
    (hg_off : ∀ t, t ∉ Set.Icc (-2 * M) (2 * M) → g t = 0)
    (hg_pt : ∀ t, g t ≤ C ^ N * (M⁻¹) ^ N) :
    ∫ t : ℝ, g t ≤ 4 * C ^ N := by
  rw [(setIntegral_eq_integral_of_forall_compl_eq_zero hg_off).symm]
  calc ∫ t in Set.Icc (-2 * M) (2 * M), g t
      ≤ ∫ _ in Set.Icc (-2 * M) (2 * M), (C ^ N * (M⁻¹) ^ N) :=
          setIntegral_mono_on hg_int.integrableOn (integrableOn_const measure_Icc_lt_top.ne)
            measurableSet_Icc fun t _ ↦ hg_pt t
    _ = 4 * C ^ N * (M * (M⁻¹) ^ N) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith)]
          ring
    _ ≤ 4 * C ^ N * 1 := mul_le_mul_of_nonneg_left (mul_inv_pow_le_one hN hM1) (by positivity)
    _ = 4 * C ^ N := mul_one _

private theorem emdenFowler_rhs_uniform_bound {N : ℕ} (hN : 1 ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {M : ℝ} (hM1 : 1 ≤ M),
      ∫ t : ℝ,
          ((iteratedDeriv 2 (scaledBumpTestFunction (lt_of_lt_of_le zero_lt_one hM1)) t -
              deriv (scaledBumpTestFunction (lt_of_lt_of_le zero_lt_one hM1)) t) ^ 2 +
            ((N : ℝ) - 1) *
              deriv (scaledBumpTestFunction (lt_of_lt_of_le zero_lt_one hM1)) t ^ 2) ^
            ((N : ℝ) / 2) ≤ K := by
  obtain ⟨B, hB_nn, hB⟩ := exists_unitBump_jet_bound
  have hN1_nn : 0 ≤ (N : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
  have hN_half_pos : 0 < (N : ℝ) / 2 := by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  let C₁ : ℝ := √((2 * B) ^ 2 + ((N : ℝ) - 1) * B ^ 2)
  have hC₁_nn : 0 ≤ C₁ := Real.sqrt_nonneg _
  refine ⟨4 * C₁ ^ N, by positivity, fun {M} hM1 ↦ ?_⟩
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let v := scaledBumpTestFunction hM
  let g : ℝ → ℝ := fun t ↦
    ((iteratedDeriv 2 v t - deriv v t) ^ 2 + ((N : ℝ) - 1) * deriv v t ^ 2) ^ ((N : ℝ) / 2)
  have hv_d1 : ContDiff ℝ (⊤ : ℕ∞) (deriv v) := (contDiff_infty_iff_deriv.mp v.contDiff).2
  have hv_d2 : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv 2 v) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (contDiff_infty_iff_deriv.mp hv_d1).2
  have hg_cont : Continuous g := by
    refine Continuous.rpow_const ?_ fun _ ↦ Or.inr hN_half_pos.le
    exact ((hv_d2.continuous.sub hv_d1.continuous).pow 2).add
      (continuous_const.mul (hv_d1.continuous.pow 2))
  have hg_off : ∀ t, t ∉ Set.Icc (-2 * M) (2 * M) → g t = 0 := by
    intro t ht
    obtain ⟨hd1, hd2⟩ := deriv_and_iteratedDeriv_two_scaledBump_zero_of_notMem_Icc hM ht
    dsimp [g, v]; rw [hd1, hd2]; simp [Real.zero_rpow hN_half_pos.ne']
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht ↦ by
      by_contra hnot; exact ht (hg_off t hnot)
  refine integral_le_four_mul_of_vanish_off_Icc hN hM1 hC₁_nn
    (hg_cont.integrable_of_hasCompactSupport hg_supp) hg_off fun t ↦ ?_
  have hquad_le : (iteratedDeriv 2 v t - deriv v t) ^ 2 + ((N : ℝ) - 1) * deriv v t ^ 2 ≤
      (C₁ * M⁻¹) ^ 2 := by
    refine (scaledBump_jet_bounds hM1 hB_nn hB hN1_nn t).2.trans_eq ?_
    rw [mul_pow C₁ M⁻¹]; dsimp [C₁]; rw [Real.sq_sqrt (by positivity)]
  calc g t
      ≤ ((C₁ * M⁻¹) ^ 2) ^ ((N : ℝ) / 2) :=
          Real.rpow_le_rpow (add_nonneg (sq_nonneg _) (mul_nonneg hN1_nn (sq_nonneg _)))
            hquad_le hN_half_pos.le
    _ = C₁ ^ N * (M⁻¹) ^ N := by
          rw [sq_rpow_half_eq_pow N (mul_nonneg hC₁_nn (inv_nonneg.mpr hM.le)), mul_pow]

/-- **Violation of the Emden–Fowler critical inequality for every `N ≥ 1`.**
No real constant `C` satisfies
$$\int_{\mathbb{R}} |v'(t) - v(t)|^N\,\mathrm{d}t
  \le C \int_{\mathbb{R}}
    \bigl((v''(t) - v'(t))^2 + (N - 1) v'(t)^2\bigr)^{N / 2}\,\mathrm{d}t$$
for all test functions `v ∈ 𝓓(⊤, ℝ)`. -/
theorem not_exists_emdenFowler_critical_bound {N : ℕ} (hN : 1 ≤ N) :
    ¬ ∃ C : ℝ, ∀ v : 𝓓((⊤ : Opens ℝ), ℝ),
      ∫ t : ℝ, |deriv v t - v t| ^ N ≤
        C * ∫ t : ℝ,
          ((iteratedDeriv 2 v t - deriv v t) ^ 2 +
            ((N : ℝ) - 1) * deriv v t ^ 2) ^ ((N : ℝ) / 2) := by
  rintro ⟨C, hC⟩
  obtain ⟨K, hK_nn, hK⟩ := emdenFowler_rhs_uniform_bound hN
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right _ _
  let M : ℝ := max 1 (C' * K + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_gt : C' * K + 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let v := scaledBumpTestFunction hM_pos
  have hN1_nn : 0 ≤ (N : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
  have hrhs_nn : 0 ≤ ∫ t : ℝ,
      ((iteratedDeriv 2 v t - deriv v t) ^ 2 + ((N : ℝ) - 1) * deriv v t ^ 2) ^
        ((N : ℝ) / 2) :=
    integral_nonneg fun t ↦ Real.rpow_nonneg
      (add_nonneg (sq_nonneg _) (mul_nonneg hN1_nn (sq_nonneg _))) _
  have hlhs := emdenFowler_lhs_ge_two_mul hN hM_pos
  have hineq : ∫ t : ℝ, |deriv v t - v t| ^ N ≤ C' * K :=
    (hC v).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) hrhs_nn).trans
      (mul_le_mul_of_nonneg_left (hK hM1) hC'_nn))
  linarith

/-- **Failure of the radial Hardy–Rellich Hessian inequality at `a = N` (`N ≥ 1`).** -/
theorem not_exists_radial_hardy_rellich_at_dim {N : ℕ} (hN : 1 ≤ N) :
    ¬ ∃ C : ℝ, ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      IsRadial (u : EuclideanSpace ℝ (Fin N) → ℝ) →
        ∫ x, ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ (N : ℝ) ≤
          C * ∫ x, hessianHSNorm u x ^ N * ‖x‖ ^ (N : ℝ) := by
  rintro ⟨C, hC⟩
  exact not_exists_emdenFowler_critical_bound hN
    ⟨C, (radial_hardy_rellich_at_dim_iff_emdenFowler hN C).mp hC⟩

/-- **Failure of the weighted Hardy–Rellich Hessian inequality at `a = N` (`N ≥ 1`).** -/
theorem not_exists_hardy_rellich_hessian_at_dim {N : ℕ} (hN : 1 ≤ N) :
    ¬ ∃ C : ℝ, ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      ∫ x, ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ (N : ℝ) ≤
        C * ∫ x, hessianHSNorm u x ^ N * ‖x‖ ^ (N : ℝ) := by
  rintro ⟨C, hC⟩
  exact not_exists_radial_hardy_rellich_at_dim hN ⟨C, fun u _ ↦ hC u⟩

/-- **Failure of the radial Hardy–Rellich Laplacian inequality at `a = N` (`N ≥ 1`).** -/
theorem not_exists_radial_hardy_rellich_laplacian_at_dim {N : ℕ} (hN : 1 ≤ N) :
    ¬ ∃ C : ℝ, ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      IsRadial (u : EuclideanSpace ℝ (Fin N) → ℝ) →
        ∫ x, ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ (N : ℝ) ≤
          C * ∫ x, |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ (N : ℝ) := by
  rintro ⟨C, hC⟩
  let C' : ℝ := max C 0
  refine not_exists_radial_hardy_rellich_at_dim hN ⟨C' * (N : ℝ) ^ ((N : ℝ) / 2), fun u hu ↦ ?_⟩
  have hlap_nn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin N),
      |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ (N : ℝ) :=
    integral_nonneg fun x ↦
      mul_nonneg (pow_nonneg (abs_nonneg _) N) (Real.rpow_nonneg (norm_nonneg x) _)
  calc ∫ x, ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ (N : ℝ)
      ≤ C * ∫ x, |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ (N : ℝ) := hC u hu
    _ ≤ C' * ∫ x, |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ (N : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) hlap_nn
    _ ≤ C' * ((N : ℝ) ^ ((N : ℝ) / 2) * ∫ x, hessianHSNorm u x ^ N * ‖x‖ ^ (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (integral_abs_laplacian_pow_mul_rpow_le hN (N : ℝ) u)
            (le_max_right C 0)
    _ = (C' * (N : ℝ) ^ ((N : ℝ) / 2)) * ∫ x, hessianHSNorm u x ^ N * ‖x‖ ^ (N : ℝ) := by ring

/-- **Failure of the weighted Hardy–Rellich Laplacian inequality at `a = N` (`N ≥ 1`).** -/
theorem not_exists_hardy_rellich_laplacian_at_dim {N : ℕ} (hN : 1 ≤ N) :
    ¬ ∃ C : ℝ, ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      ∫ x, ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ (N : ℝ) ≤
        C * ∫ x, |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ (N : ℝ) := by
  rintro ⟨C, hC⟩
  exact not_exists_radial_hardy_rellich_laplacian_at_dim hN ⟨C, fun u _ ↦ hC u⟩

/-! ### 3. Non-radial dipole counterexample and failure at `a = 0` for `N ≥ 2` -/

private noncomputable def dipoleTestFunction {N : ℕ} (hN : 2 ≤ N) {M : ℝ} (hM : 0 < M) :
    𝓓(puncturedEuclidean N, ℝ) :=
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let F := radialFromLog N (scaledBumpTestFunction hM)
  have hsupp : Function.support (fun x ↦ ⟪e₀, x⟫_ℝ * F x) ⊆
      tsupport (F : EuclideanSpace ℝ (Fin N) → ℝ) := fun x hx ↦ by
    rw [Function.mem_support] at hx
    exact subset_tsupport _ fun h0 ↦ hx (by simp [h0])
  { toFun := fun x ↦ ⟪e₀, x⟫_ℝ * F x
    contDiff' := by
      change ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (innerSL ℝ e₀) x * F x
      exact ((innerSL ℝ e₀).contDiff).mul F.contDiff
    hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact F.hasCompactSupport hsupp
    tsupport_subset' := (closure_minimal hsupp (isClosed_tsupport _)).trans F.tsupport_subset }

private theorem dipoleTestFunction_apply {N : ℕ} (hN : 2 ≤ N) {M : ℝ} (hM : 0 < M)
    (x : EuclideanSpace ℝ (Fin N)) :
    dipoleTestFunction hN hM x =
      ⟪EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), x⟫_ℝ *
        radialFromLog N (scaledBumpTestFunction hM) x := by
  rfl

private noncomputable def dipoleAngularIntegrand {N : ℕ} (hN : 2 ≤ N)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) : ℝ :=
  ‖EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) -
    ⟪EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), ω.1⟫_ℝ • ω.1‖ ^ N

private theorem dipoleAngularIntegrand_apply {N : ℕ} (hN : 2 ≤ N)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    dipoleAngularIntegrand hN ω =
      ‖EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) -
        ⟪EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), ω.1⟫_ℝ • ω.1‖ ^ N := by
  rfl

private theorem dipoleAngularIntegrand_nonneg {N : ℕ} (hN : 2 ≤ N)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    0 ≤ dipoleAngularIntegrand hN ω := by
  rw [dipoleAngularIntegrand_apply]
  exact pow_nonneg (norm_nonneg _) N

private theorem integrable_and_pos_dipoleAngularIntegrand {N : ℕ} (hN : 2 ≤ N) :
    Integrable (dipoleAngularIntegrand hN)
        (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere ∧
      0 < ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, dipoleAngularIntegrand hN ω
        ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace (by omega)
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp [e₀, e₁]
    · simp [e₀, hi]
  let ω₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := ⟨e₁, by simp [he₁_norm]⟩
  have hΨ_eq : dipoleAngularIntegrand hN = fun ω ↦ ‖e₀ - ⟪e₀, ω.1⟫_ℝ • ω.1‖ ^ N :=
    funext (dipoleAngularIntegrand_apply hN)
  have hΨ_cont : Continuous (dipoleAngularIntegrand hN) := by
    rw [hΨ_eq]; fun_prop
  have hΨ_int : Integrable (dipoleAngularIntegrand hN)
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
    refine Integrable.of_bound hΨ_cont.aestronglyMeasurable ((2 : ℝ) ^ N)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (dipoleAngularIntegrand_nonneg hN ω), dipoleAngularIntegrand_apply]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ N
    calc ‖e₀ - ⟪e₀, ω.1⟫_ℝ • ω.1‖
        ≤ ‖e₀‖ + ‖⟪e₀, ω.1⟫_ℝ • ω.1‖ := norm_sub_le _ _
      _ = 1 + |⟪e₀, ω.1⟫_ℝ| * 1 := by
            rw [he₀_norm, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere ω]
      _ ≤ 1 + (‖e₀‖ * ‖ω.1‖) * 1 := by
            gcongr; exact abs_real_inner_le_norm e₀ ω.1
      _ = 2 := by rw [he₀_norm, norm_eq_of_mem_sphere ω]; norm_num
  have hΨ_ω₁ : dipoleAngularIntegrand hN ω₁ = 1 := by
    rw [dipoleAngularIntegrand_apply]
    change ‖e₀ - ⟪e₀, e₁⟫_ℝ • e₁‖ ^ N = 1
    rw [horth, zero_smul, sub_zero, he₀_norm, one_pow]
  refine ⟨hΨ_int, ?_⟩
  rw [integral_pos_iff_support_of_nonneg (dipoleAngularIntegrand_nonneg hN) hΨ_int]
  exact hΨ_cont.isOpen_support.measure_pos _ ⟨ω₁, by rw [Function.mem_support, hΨ_ω₁]; norm_num⟩

private theorem norm_gradient_dipoleTestFunction_div_norm_on_plateau {N : ℕ} (hN : 2 ≤ N)
    {M : ℝ} (hM : 0 < M) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    {r : ℝ} (hr1 : 1 < r) (hrM : r < Real.exp M) :
    ‖gradient (fun y ↦ dipoleTestFunction hN hM y / ‖y‖) (r • ω.1)‖ ^ N =
      (r⁻¹) ^ N * dipoleAngularIntegrand hN ω := by
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have hr : 0 < r := zero_lt_one.trans hr1
  set x : EuclideanSpace ℝ (Fin N) := r • ω.1
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (hx_norm.symm ▸ hr)
  let U : Set (EuclideanSpace ℝ (Fin N)) := {y | 1 < ‖y‖ ∧ ‖y‖ < Real.exp M}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hxU : x ∈ U := ⟨hx_norm.symm ▸ hr1, hx_norm.symm ▸ hrM⟩
  have hev : (fun y : EuclideanSpace ℝ (Fin N) ↦ dipoleTestFunction hN hM y / ‖y‖) =ᶠ[𝓝 x]
      fun y ↦ ⟪e₀, y⟫_ℝ * ‖y‖ ^ (-1 : ℝ) := by
    filter_upwards [hU_open.mem_nhds hxU] with y ⟨hy1, hyM⟩
    have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy1
    have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
    have hlog_pos : 0 < Real.log ‖y‖ := Real.log_pos hy1
    have hlog_lt : Real.log ‖y‖ < M := (Real.log_lt_iff_lt_exp hy_pos).mpr hyM
    have hlog_abs : |Real.log ‖y‖| < M := by rwa [abs_of_pos hlog_pos]
    rw [dipoleTestFunction_apply, radialFromLog_apply_of_ne_zero _ hy_ne,
      scaledBumpTestFunction_eq_one_of_abs_lt hM hlog_abs, mul_one, Real.rpow_neg_one,
      div_eq_mul_inv]
  have hgd : HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ dipoleTestFunction hN hM y / ‖y‖)
      (r⁻¹ • (e₀ - ⟪e₀, ω.1⟫_ℝ • ω.1)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hmul := (innerSL ℝ e₀).hasFDerivAt.mul (TauCeti.hasFDerivAt_norm_rpow_of_ne (-1) hx_ne)
    refine (hmul.congr_of_eventuallyEq hev).congr_fderiv ?_
    ext w
    have hr3 : r ^ (-1 - 2 : ℝ) = (r ^ 3)⁻¹ := by
      rw [show (-1 - 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
    simp only [toDual_apply_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, smul_eq_mul, hx_norm, Real.rpow_neg_one, hr3, inner_sub_left,
      real_inner_smul_left]
    simp only [x, real_inner_smul_left, real_inner_smul_right]
    field_simp [hr.ne']
    ring
  rw [hgd.gradient, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow,
    dipoleAngularIntegrand_apply]

private theorem integrableOn_ray_of_continuous_of_hasCompactSupport {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    IntegrableOn (fun r : ℝ ↦ r ^ (N - 1) * f (r • ω.1)) (Set.Ioi 0) volume := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall
    (c := (0 : EuclideanSpace ℝ (Fin N))) |>.mp hf_supp.isBounded
  let g : ℝ → ℝ := fun r ↦ r ^ (N - 1) * f (r • ω.1)
  have hg_cont : Continuous g :=
    (continuous_id.pow (N - 1)).mul (hf_cont.comp (continuous_id.smul continuous_const))
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      fun r hr ↦ ?_
    have hmem : r • ω.1 ∈ tsupport f := by
      by_contra hnot
      exact hr (by simp [g, image_eq_zero_of_notMem_tsupport hnot])
    have hn : |r| ≤ R := by
      have h1 := mem_closedBall_zero_iff.mp (hR hmem)
      rwa [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs] at h1
    exact abs_le.mp hn
  exact (hg_cont.integrable_of_hasCompactSupport hg_supp).integrableOn

private theorem integrable_ray_integral_toSphere {N : ℕ} (hN : 1 ≤ N)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_int : Integrable f volume) :
    Integrable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      ∫ r in Set.Ioi (0 : ℝ), r ^ (N - 1) • f (r • ω.1))
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  obtain ⟨hprod, -⟩ := TauCeti.integrable_and_integral_eq_integral_prod_toSphere f hf_int
  have hleft := hprod.integral_prod_left
  rw [finrank_euclideanSpace_fin] at hleft
  refine hleft.congr (ae_of_all _ fun ω ↦ ?_)
  exact TauCeti.integral_volumeIoiPow (N - 1) fun r ↦ f (r • ω.1)

private theorem dipole_lhs_ge_mul {N : ℕ} (hN : 2 ≤ N) {M : ℝ} (hM : 0 < M) :
    (∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, dipoleAngularIntegrand hN ω
        ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere) * M ≤
      ∫ x : EuclideanSpace ℝ (Fin N),
        ‖gradient (fun y ↦ dipoleTestFunction hN hM y / ‖y‖) x‖ ^ N := by
  have hN1 : 1 ≤ N := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN1
  let u := dipoleTestFunction hN hM
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N
  have hf_int : Integrable f volume := by
    simpa [f] using integrable_norm_gradient_div_norm_pow_mul_rpow hN1 0 u
  have hw_cont : Continuous (gradient (fun y : EuclideanSpace ℝ (Fin N) ↦ u y / ‖y‖)) :=
    ((contDiff_div_norm_of_testFunction u).of_le (by simp) :
      ContDiff ℝ 1 _).continuous_gradient one_ne_zero
  have hf_cont : Continuous f := (continuous_norm.comp hw_cont).pow N
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_div_norm u)
      fun x hx ↦ ?_
    by_contra hnot
    exact hx (by simp [f, TauCeti.gradient_of_notMem_tsupport hnot, zero_pow (by omega : N ≠ 0)])
  obtain ⟨hΨ_int, -⟩ := integrable_and_pos_dipoleAngularIntegrand hN
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi f hf_int, finrank_euclideanSpace_fin,
    ← integral_mul_const]
  refine integral_mono (hΨ_int.mul_const M) (integrable_ray_integral_toSphere hN1 hf_int)
    fun ω ↦ ?_
  dsimp only
  let g_ω : ℝ → ℝ := (Set.Ioo (0 : ℝ) M).indicator fun _ ↦ dipoleAngularIntegrand hN ω
  have hg_ω_int : Integrable g_ω volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const measure_Ioo_lt_top.ne)
  have hlog_int : IntegrableOn (fun r : ℝ ↦ r⁻¹ • g_ω (Real.log r)) (Set.Ioi 0) volume :=
    (integrableOn_comp_log_Ioi_zero g_ω).mpr hg_ω_int
  have hIoo_val : ∫ t : ℝ, g_ω t = dipoleAngularIntegrand hN ω * M := by
    dsimp [g_ω]
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo, sub_zero, max_eq_left hM.le, mul_comm]
  rw [← hIoo_val, ← integral_comp_log_Ioi_zero g_ω]
  refine setIntegral_mono_on hlog_int
    (integrableOn_ray_of_continuous_of_hasCompactSupport hf_cont hf_supp ω)
    measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  by_cases hmem : Real.log r ∈ Set.Ioo (0 : ℝ) M
  · have hr1 : 1 < r := by
      rw [← Real.exp_log hr]; exact Real.one_lt_exp_iff.mpr hmem.1
    have hrM : r < Real.exp M := by
      rw [← Real.exp_log hr]; exact Real.exp_lt_exp.mpr hmem.2
    have hpow : r ^ (N - 1) * (r⁻¹) ^ N = r⁻¹ := by
      have h1 : r ^ (N - 1) * r = r ^ N := by
        rw [← pow_succ, Nat.sub_add_cancel hN1]
      rw [inv_pow]
      field_simp [hr.ne', pow_ne_zero N hr.ne']
      exact h1
    simp only [g_ω, indicator_of_mem hmem, smul_eq_mul, f, u]
    rw [norm_gradient_dipoleTestFunction_div_norm_on_plateau hN hM ω hr1 hrM, ← mul_assoc, hpow]
  · simp only [g_ω, indicator_of_notMem hmem, smul_eq_mul, mul_zero]
    exact mul_nonneg (pow_nonneg hr.le _) (pow_nonneg (norm_nonneg _) N)

private theorem hessianHSNorm_le_sqrt_dim_mul_opNorm {N : ℕ}
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    hessianHSNorm u x ≤ √(N : ℝ) * ‖fderiv ℝ (gradient u) x‖ := by
  let T := fderiv ℝ (gradient u) x
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hsq : hessianHSNorm u x ^ 2 ≤ (√(N : ℝ) * ‖T‖) ^ 2 := by
    rw [sq_hessianHSNorm_eq_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    have hcol : ∀ i : Fin N,
        (∑ j : Fin N, ⟪EuclideanSpace.single j (1 : ℝ), T (EuclideanSpace.single i (1 : ℝ))⟫_ℝ ^ 2)
          ≤ ‖T‖ ^ 2 := by
      intro i
      have hsum_norm :
          (∑ j : Fin N,
              ⟪EuclideanSpace.single j (1 : ℝ), T (EuclideanSpace.single i (1 : ℝ))⟫_ℝ ^ 2) =
            ‖T (b i)‖ ^ 2 := by
        have hparseval := b.sum_sq_inner_right (T (b i))
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hparseval
        simp [b, EuclideanSpace.basisFun_apply]
      rw [hsum_norm]
      have hbi : ‖T (b i)‖ ≤ ‖T‖ := by
        calc ‖T (b i)‖ ≤ ‖T‖ * ‖b i‖ := T.le_opNorm _
          _ = ‖T‖ := by rw [b.orthonormal.1 i, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) hbi 2
    calc (∑ i : Fin N, ∑ j : Fin N,
            ⟪EuclideanSpace.single j (1 : ℝ), T (EuclideanSpace.single i (1 : ℝ))⟫_ℝ ^ 2)
        ≤ ∑ _i : Fin N, ‖T‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcol i
      _ = (N : ℝ) * ‖T‖ ^ 2 := by simp
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (hessianHSNorm_nonneg u x),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg T))] at hsqrt

private theorem opNorm_fderiv_gradient_le_hessianHSNorm {N : ℕ}
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ‖fderiv ℝ (gradient u) x‖ ≤ hessianHSNorm u x := by
  let T := fderiv ℝ (gradient u) x
  let b := (EuclideanSpace.basisFun (Fin N) ℝ).toHilbertBasis
  rw [hessianHSNorm_def]
  refine T.norm_le_hilbertSchmidtNorm b ?_
  rw [T.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius b]
  exact ENNReal.ofReal_ne_top

private theorem opNorm_fderiv_gradient_inner_mul_le {N : ℕ}
    {e : EuclideanSpace ℝ (Fin N)} (he : ‖e‖ = 1)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖fderiv ℝ (gradient (fun y ↦ ⟪e, y⟫_ℝ * F y)) x‖ ≤
      2 * ‖gradient F x‖ + ‖x‖ * hessianHSNorm F x := by
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := innerSL ℝ e
  have hF_diff : Differentiable ℝ F :=
    (hF.of_le (by simp) : ContDiff ℝ 1 F).differentiable one_ne_zero
  have hgradF_smooth : ContDiff ℝ (⊤ : ℕ∞) (gradient F) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.contDiff.comp
      (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hgradF_diff : Differentiable ℝ (gradient F) :=
    (hgradF_smooth.of_le (by simp) : ContDiff ℝ 1 (gradient F)).differentiable one_ne_zero
  have hgrad_eq : gradient (fun y ↦ ⟪e, y⟫_ℝ * F y) =
      fun y ↦ F y • e + L y • gradient F y := by
    ext y
    have hgd : HasGradientAt (fun z ↦ L z * F z) (F y • e + L y • gradient F y) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (L.hasFDerivAt.mul (hF_diff y).hasFDerivAt).congr_fderiv ?_
      ext w
      have hgrad_w : fderiv ℝ F y w = ⟪gradient F y, w⟫_ℝ := by
        rw [← toDual_apply_apply, toDual_gradient]
      simp only [L, toDual_apply_apply, add_apply, FunLike.coe_smul,
        Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, hgrad_w, inner_add_left,
        real_inner_smul_left]
      ring
    exact congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v _) hgd.gradient
  have hF_fd : HasFDerivAt F (innerSL ℝ (gradient F x)) x := by
    refine (hF_diff x).hasFDerivAt.congr_fderiv ?_
    ext w
    rw [innerSL_apply_apply, ← toDual_apply_apply, toDual_gradient]
  have hterm1 : HasFDerivAt (fun y ↦ F y • e)
      ((0 : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) +
        (innerSL ℝ (gradient F x)).smulRight e) x := by
    refine (hF_fd.smul (hasFDerivAt_const e x)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_fderiv ?_
    ext w; simp
  have hterm2 : HasFDerivAt (fun y ↦ L y • gradient F y)
      (L x • fderiv ℝ (gradient F) x + L.smulRight (gradient F x)) x :=
    L.hasFDerivAt.smul (hgradF_diff x).hasFDerivAt
  have hsum_fd := hterm1.add hterm2
  rw [hgrad_eq, (show (fun y ↦ F y • e + L y • gradient F y) =
      (fun y ↦ F y • e) + (fun y ↦ L y • gradient F y) from rfl), hsum_fd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
      (mul_nonneg (norm_nonneg x) (hessianHSNorm_nonneg F x))) fun w ↦ ?_
  simp only [add_apply, zero_add, ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply, L]
  have h1 : ‖⟪gradient F x, w⟫_ℝ • e‖ ≤ ‖gradient F x‖ * ‖w‖ := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
  have h2 : ‖⟪e, x⟫_ℝ • fderiv ℝ (gradient F) x w‖ ≤ ‖x‖ * hessianHSNorm F x * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hex : |⟪e, x⟫_ℝ| ≤ ‖x‖ := by
      calc |⟪e, x⟫_ℝ| ≤ ‖e‖ * ‖x‖ := abs_real_inner_le_norm e x
        _ = ‖x‖ := by rw [he, one_mul]
    have hTw : ‖fderiv ℝ (gradient F) x w‖ ≤ hessianHSNorm F x * ‖w‖ :=
      ((fderiv ℝ (gradient F) x).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (opNorm_fderiv_gradient_le_hessianHSNorm F x) (norm_nonneg w))
    calc |⟪e, x⟫_ℝ| * ‖fderiv ℝ (gradient F) x w‖
        ≤ ‖x‖ * (hessianHSNorm F x * ‖w‖) :=
            mul_le_mul hex hTw (norm_nonneg _) (norm_nonneg x)
      _ = ‖x‖ * hessianHSNorm F x * ‖w‖ := by ring
  have h3 : ‖⟪e, w⟫_ℝ • gradient F x‖ ≤ ‖gradient F x‖ * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪e, w⟫_ℝ| * ‖gradient F x‖
        ≤ (‖e‖ * ‖w‖) * ‖gradient F x‖ :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm e w) (norm_nonneg _)
      _ = ‖gradient F x‖ * ‖w‖ := by rw [he, one_mul, mul_comm]
  calc ‖⟪gradient F x, w⟫_ℝ • e + (⟪e, x⟫_ℝ • fderiv ℝ (gradient F) x w + ⟪e, w⟫_ℝ • gradient F x)‖
      ≤ ‖⟪gradient F x, w⟫_ℝ • e‖ +
          (‖⟪e, x⟫_ℝ • fderiv ℝ (gradient F) x w‖ + ‖⟪e, w⟫_ℝ • gradient F x‖) :=
          (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ ‖gradient F x‖ * ‖w‖ + (‖x‖ * hessianHSNorm F x * ‖w‖ + ‖gradient F x‖ * ‖w‖) :=
          add_le_add h1 (add_le_add h2 h3)
    _ = (2 * ‖gradient F x‖ + ‖x‖ * hessianHSNorm F x) * ‖w‖ := by ring

private theorem norm_gradient_radialFromLog_smul_unit {N : ℕ} (v : 𝓓((⊤ : Opens ℝ), ℝ))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) {r : ℝ} (hr : 0 < r) :
    ‖gradient (radialFromLog N v : EuclideanSpace ℝ (Fin N) → ℝ) (r • ω.1)‖ =
      |deriv v (Real.log r)| / r := by
  let ψ : ℝ → ℝ := fun s ↦ if s = 0 then 0 else v (Real.log s)
  have hlog_eq : (fun y : EuclideanSpace ℝ (Fin N) ↦ if ‖y‖ = 0 then 0 else v (Real.log ‖y‖)) =
      fun y ↦ ψ ‖y‖ := rfl
  have hu_diff : DifferentiableAt ℝ (radialFromLog N v : EuclideanSpace ℝ (Fin N) → ℝ) (r • ω.1) :=
    ((radialFromLog N v).contDiff.of_le (by simp) :
      ContDiff ℝ 1 _).differentiable one_ne_zero (r • ω.1)
  have hdecomp := gradient_eq_radialDeriv_add_sphericalGrad hr hu_diff
  rw [logProfile_comp_norm_eq v, hlog_eq] at hdecomp ⊢
  rw [sphericalGrad_comp_norm, smul_zero, add_zero, radialDeriv_comp_norm ψ ω hr,
    (hasDerivAt_logProfile v hr).deriv] at hdecomp
  rw [hdecomp, norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs, abs_mul,
    abs_inv, abs_of_pos hr, div_eq_mul_inv]

private theorem dipole_rhs_uniform_bound {N : ℕ} (hN : 2 ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {M : ℝ} (hM1 : 1 ≤ M),
      ∫ x : EuclideanSpace ℝ (Fin N),
        hessianHSNorm (dipoleTestFunction hN (lt_of_lt_of_le zero_lt_one hM1)) x ^ N ≤ K := by
  have hN1 : 1 ≤ N := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN1
  obtain ⟨B, hB_nn, hB⟩ := exists_unitBump_jet_bound
  have hN1_nn : 0 ≤ (N : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN1]
  let C₂ : ℝ := √(N : ℝ) * (2 * B + √((2 * B) ^ 2 + ((N : ℝ) - 1) * B ^ 2))
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let ω_vol : ℝ := ((volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere).real Set.univ
  have hω_pos : 0 < ω_vol := toSphere_real_univ_pos hN1
  refine ⟨ω_vol * (4 * C₂ ^ N), by positivity, fun {M} hM1 ↦ ?_⟩
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let v := scaledBumpTestFunction hM
  let F := radialFromLog N v
  let u := dipoleTestFunction hN hM
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let H : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ hessianHSNorm u x ^ N
  have hH_int : Integrable H volume := by
    simpa [H] using integrable_hessianHSNorm_pow_mul_rpow hN1 0 u
  have hgrad_u_smooth : ContDiff ℝ (⊤ : ℕ∞) (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.contDiff.comp
      (u.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hfderiv_u_cont : Continuous (fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ))) :=
    (hgrad_u_smooth.of_le (by simp) : ContDiff ℝ 1 _).continuous_fderiv one_ne_zero
  have hhs_cont : Continuous (hessianHSNorm (u : EuclideanSpace ℝ (Fin N) → ℝ)) := by
    have heq : hessianHSNorm (u : EuclideanSpace ℝ (Fin N) → ℝ) = fun x ↦
        √(∑ i : Fin N, ∑ j : Fin N,
          ⟪EuclideanSpace.single j (1 : ℝ),
            fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) x
              (EuclideanSpace.single i (1 : ℝ))⟫_ℝ ^ 2) :=
      funext fun x ↦ by rw [← sq_hessianHSNorm_eq_sum, Real.sqrt_sq (hessianHSNorm_nonneg u x)]
    rw [heq]; fun_prop
  have hH_cont : Continuous H := hhs_cont.pow N
  have hH_supp : HasCompactSupport H := by
    refine HasCompactSupport.of_support_subset_isCompact u.hasCompactSupport fun x hx ↦ ?_
    by_contra hnot
    have hx_grad : x ∉ tsupport (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
      exact TauCeti.gradient_of_notMem_tsupport hy
    exact hx (by
      simp [H, hessianHSNorm_def, fderiv_of_notMem_tsupport ℝ hx_grad, zero_pow (by omega : N ≠ 0)])
  let Φ : ℝ → ℝ := fun t ↦
    (√(N : ℝ) * (2 * |deriv v t| +
      √((iteratedDeriv 2 v t - deriv v t) ^ 2 + ((N : ℝ) - 1) * deriv v t ^ 2))) ^ N
  have hv_d1 : ContDiff ℝ (⊤ : ℕ∞) (deriv v) := (contDiff_infty_iff_deriv.mp v.contDiff).2
  have hv_d2 : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv 2 v) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (contDiff_infty_iff_deriv.mp hv_d1).2
  have hΦ_cont : Continuous Φ := by
    dsimp [Φ]; fun_prop
  have hΦ_off : ∀ t, t ∉ Set.Icc (-2 * M) (2 * M) → Φ t = 0 := by
    intro t ht
    obtain ⟨hd1, hd2⟩ := deriv_and_iteratedDeriv_two_scaledBump_zero_of_notMem_Icc hM ht
    dsimp [Φ, v]; rw [hd1, hd2]; simp [zero_pow (by omega : N ≠ 0)]
  have hΦ_supp : HasCompactSupport Φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht ↦ by
      by_contra hnot; exact ht (hΦ_off t hnot)
  have hΦ_int : Integrable Φ volume := hΦ_cont.integrable_of_hasCompactSupport hΦ_supp
  have hΦ_integral_le : ∫ t : ℝ, Φ t ≤ 4 * C₂ ^ N := by
    refine integral_le_four_mul_of_vanish_off_Icc hN1 hM1 hC₂_nn hΦ_int hΦ_off fun t ↦ ?_
    obtain ⟨hd1_le, hq_le⟩ := scaledBump_jet_bounds hM1 hB_nn hB hN1_nn t
    have hsqrt_le : √((iteratedDeriv 2 v t - deriv v t) ^ 2 + ((N : ℝ) - 1) * deriv v t ^ 2) ≤
        √((2 * B) ^ 2 + ((N : ℝ) - 1) * B ^ 2) * M⁻¹ := by
      refine (Real.sqrt_le_sqrt hq_le).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hM.le)]
    have hbase_le : √(N : ℝ) * (2 * |deriv v t| +
        √((iteratedDeriv 2 v t - deriv v t) ^ 2 + ((N : ℝ) - 1) * deriv v t ^ 2)) ≤ C₂ * M⁻¹ := by
      refine (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hd1_le zero_le_two) hsqrt_le)
        (Real.sqrt_nonneg _)).trans_eq ?_
      dsimp [C₂]; ring
    dsimp [Φ]
    exact (pow_le_pow_left₀ (by positivity) hbase_le N).trans_eq (mul_pow C₂ M⁻¹ N)
  have hray_bound : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      (∫ r in Set.Ioi (0 : ℝ), r ^ (N - 1) • H (r • ω.1)) ≤ ∫ t : ℝ, Φ t := by
    intro ω
    rw [← integral_comp_log_Ioi_zero Φ]
    refine setIntegral_mono_on
      (integrableOn_ray_of_continuous_of_hasCompactSupport hH_cont hH_supp ω)
      ((integrableOn_comp_log_Ioi_zero Φ).mpr hΦ_int) measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hnorm : ‖r • ω.1‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
    have hF_hs_sq : hessianHSNorm F (r • ω.1) ^ 2 =
        ((iteratedDeriv 2 v (Real.log r) - deriv v (Real.log r)) ^ 2 +
          ((N : ℝ) - 1) * deriv v (Real.log r) ^ 2) / r ^ 4 := by
      dsimp [F]
      rw [logProfile_comp_norm_eq v,
        sq_hessianHSNorm_comp_norm hN1 (contDiffOn_two_logProfile v) ω hr,
        iteratedDeriv_two_logProfile v hr, (hasDerivAt_logProfile v hr).deriv]
      field_simp [hr.ne']
    have hF_hs : hessianHSNorm F (r • ω.1) =
        √((iteratedDeriv 2 v (Real.log r) - deriv v (Real.log r)) ^ 2 +
          ((N : ℝ) - 1) * deriv v (Real.log r) ^ 2) / r ^ 2 := by
      have hsqrt := congrArg Real.sqrt hF_hs_sq
      rwa [Real.sqrt_sq (hessianHSNorm_nonneg F _),
        Real.sqrt_div (add_nonneg (sq_nonneg _) (mul_nonneg hN1_nn (sq_nonneg _))),
        show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg r)] at hsqrt
    have hu_hs_le : hessianHSNorm u (r • ω.1) ≤
        (√(N : ℝ) * (2 * |deriv v (Real.log r)| +
          √((iteratedDeriv 2 v (Real.log r) - deriv v (Real.log r)) ^ 2 +
            ((N : ℝ) - 1) * deriv v (Real.log r) ^ 2))) / r := by
      have hop := opNorm_fderiv_gradient_inner_mul_le he₀ F.contDiff (r • ω.1)
      have h1 := (hessianHSNorm_le_sqrt_dim_mul_opNorm u (r • ω.1)).trans
        (mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _))
      refine h1.trans_eq ?_
      dsimp [F]
      rw [norm_gradient_radialFromLog_smul_unit v ω hr, hnorm, hF_hs]
      field_simp [hr.ne']
    have hpow_r : r ^ (N - 1) * (1 / r ^ N) = r⁻¹ := by
      have h1 : r ^ (N - 1) * r = r ^ N := by
        rw [← pow_succ, Nat.sub_add_cancel hN1]
      field_simp [hr.ne', pow_ne_zero N hr.ne']
      exact h1
    rw [smul_eq_mul, smul_eq_mul]
    calc r ^ (N - 1) * H (r • ω.1)
        ≤ r ^ (N - 1) * (Φ (Real.log r) / r ^ N) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr.le _)
            dsimp [H, Φ]
            exact (pow_le_pow_left₀ (hessianHSNorm_nonneg u _) hu_hs_le N).trans_eq
              (div_pow _ r N)
      _ = (r ^ (N - 1) * (1 / r ^ N)) * Φ (Real.log r) := by ring
      _ = r⁻¹ * Φ (Real.log r) := by rw [hpow_r]
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi H hH_int, finrank_euclideanSpace_fin]
  calc (∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          (∫ r in Set.Ioi (0 : ℝ), r ^ (N - 1) • H (r • ω.1))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere)
      ≤ ∫ _ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, (∫ t : ℝ, Φ t)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere :=
          integral_mono (integrable_ray_integral_toSphere hN1 hH_int) (integrable_const _)
            hray_bound
    _ = ω_vol * ∫ t : ℝ, Φ t := by rw [integral_const, smul_eq_mul]
    _ ≤ ω_vol * (4 * C₂ ^ N) := mul_le_mul_of_nonneg_left hΦ_integral_le hω_pos.le

/-- **Failure of the unweighted (`a = 0`) critical Hardy–Rellich Hessian inequality for `N ≥ 2`.**
On `𝓓(puncturedEuclidean N, ℝ)` with `2 ≤ N`, no real constant `C` satisfies
$$\int_{\mathbb{R}^N} \left\|\nabla\left(\frac{u(x)}{\|x\|}\right)\right\|^N\,\mathrm{d}x
  \le C \int_{\mathbb{R}^N} |D^2 u(x)|^N\,\mathrm{d}x$$
for every smooth compactly supported test function `u` on `ℝ^N \ {0}`. -/
theorem not_exists_unweighted_hardy_rellich_hessian {N : ℕ} (hN : 2 ≤ N) :
    ¬ ∃ C : ℝ, ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      ∫ x : EuclideanSpace ℝ (Fin N), ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N ≤
        C * ∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N := by
  rintro ⟨C, hC⟩
  obtain ⟨_, hκ_pos⟩ := integrable_and_pos_dipoleAngularIntegrand hN
  let κ : ℝ := ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, dipoleAngularIntegrand hN ω
    ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere
  change 0 < κ at hκ_pos
  obtain ⟨K, hK_nn, hK⟩ := dipole_rhs_uniform_bound hN
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right _ _
  let M : ℝ := max 1 ((C' * K + 1) / κ)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hκM : C' * K + 1 ≤ κ * M := by
    have hle : (C' * K + 1) / κ ≤ M := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle hκ_pos.le
    rwa [mul_div_cancel₀ _ hκ_pos.ne'] at hmul
  let u := dipoleTestFunction hN hM_pos
  have hrhs_nn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N :=
    integral_nonneg fun x ↦ pow_nonneg (hessianHSNorm_nonneg u x) N
  have hlhs : κ * M ≤ ∫ x : EuclideanSpace ℝ (Fin N), ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N :=
    dipole_lhs_ge_mul hN hM_pos
  have hupper : ∫ x : EuclideanSpace ℝ (Fin N), ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N ≤ C' * K :=
    (hC u).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) hrhs_nn).trans
      (mul_le_mul_of_nonneg_left (hK hM1) hC'_nn))
  linarith

/-- **Failure of the unweighted (`a = 0`) critical Hardy–Rellich Hessian inequality with positive
constant for `N ≥ 2`.** -/
theorem not_exists_pos_unweighted_hardy_rellich_hessian {N : ℕ} (hN : 2 ≤ N) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      ∫ x : EuclideanSpace ℝ (Fin N), ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N ≤
        C * ∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N := by
  rintro ⟨C, -, hC⟩
  exact not_exists_unweighted_hardy_rellich_hessian hN ⟨C, hC⟩

/-- **Failure of the unweighted (`a = 0`) critical Hardy–Rellich Laplacian inequality for
`N ≥ 2`.** -/
theorem not_exists_unweighted_hardy_rellich_laplacian {N : ℕ} (hN : 2 ≤ N) :
    ¬ ∃ C : ℝ, ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      ∫ x : EuclideanSpace ℝ (Fin N), ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N ≤
        C * ∫ x : EuclideanSpace ℝ (Fin N),
          |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N := by
  rintro ⟨C, hC⟩
  have hN1 : 1 ≤ N := by omega
  let C' : ℝ := max C 0
  refine not_exists_unweighted_hardy_rellich_hessian hN
    ⟨C' * (N : ℝ) ^ ((N : ℝ) / 2), fun u ↦ ?_⟩
  have hlap_nn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin N),
      |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N :=
    integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) N
  have hcomp : ∫ x : EuclideanSpace ℝ (Fin N), |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N ≤
      (N : ℝ) ^ ((N : ℝ) / 2) * ∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N := by
    simpa using integral_abs_laplacian_pow_mul_rpow_le hN1 0 u
  calc ∫ x, ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N
      ≤ C * ∫ x, |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N := hC u
    _ ≤ C' * ∫ x, |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) hlap_nn
    _ ≤ C' * ((N : ℝ) ^ ((N : ℝ) / 2) * ∫ x, hessianHSNorm u x ^ N) :=
          mul_le_mul_of_nonneg_left hcomp (le_max_right C 0)
    _ = (C' * (N : ℝ) ^ ((N : ℝ) / 2)) * ∫ x, hessianHSNorm u x ^ N := by ring

/-- **Failure of the unweighted (`a = 0`) critical Hardy–Rellich Laplacian inequality with positive
constant for `N ≥ 2`.** -/
theorem not_exists_pos_unweighted_hardy_rellich_laplacian {N : ℕ} (hN : 2 ≤ N) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      ∫ x : EuclideanSpace ℝ (Fin N), ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N ≤
        C * ∫ x : EuclideanSpace ℝ (Fin N),
          |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N := by
  rintro ⟨C, -, hC⟩
  exact not_exists_unweighted_hardy_rellich_laplacian hN ⟨C, hC⟩

/-! ### 4. Sharp weight-range characterizations (`iff` theorems) -/

/-- **Necessary and sufficient weight range on radial test functions (`N ≥ 1`).**
The weighted critical Hardy–Rellich Hessian inequality holds on radial elements of
`𝓓(puncturedEuclidean N, ℝ)` if and only if `a ≠ N` (including `a = 0`). -/
theorem exists_radial_hardy_rellich_hessian_iff {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    (∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      IsRadial (u : EuclideanSpace ℝ (Fin N) → ℝ) →
        ∫ x, ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a ≤
          C * ∫ x, hessianHSNorm u x ^ N * ‖x‖ ^ a) ↔
      a ≠ (N : ℝ) := by
  constructor
  · rintro ⟨C, -, hC⟩ rfl
    exact not_exists_radial_hardy_rellich_at_dim hN ⟨C, hC⟩
  · intro ha
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have ha_pos : 0 < |(N : ℝ) - a| := abs_pos.mpr (sub_ne_zero.mpr ha.symm)
    exact ⟨((N : ℝ) / |(N : ℝ) - a|) ^ N, by positivity,
      weighted_hardy_rellich_of_isRadial hN ha⟩

/-- **Necessary and sufficient weight range in dimension one (`N = 1`).**
The weighted critical Hardy–Rellich Hessian inequality holds on `𝓓(puncturedEuclidean 1, ℝ)` if and
only if `a ≠ 1`. -/
theorem exists_hardy_rellich_hessian_dim_one_iff (a : ℝ) :
    (∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓(puncturedEuclidean 1, ℝ),
      ∫ x, ‖gradient (fun y ↦ u y / ‖y‖) x‖ * ‖x‖ ^ a ≤
        C * ∫ x, hessianHSNorm u x * ‖x‖ ^ a) ↔
      a ≠ 1 := by
  constructor
  · rintro ⟨C, -, hC⟩ rfl
    refine not_exists_hardy_rellich_hessian_at_dim (le_refl 1) ⟨C, fun u ↦ ?_⟩
    simpa using hC u
  · intro ha
    exact ⟨1 / |1 - a|, div_pos zero_lt_one (abs_pos.mpr (sub_ne_zero.mpr ha.symm)),
      weighted_hardy_rellich_dim_one ha⟩

/-- **Necessary and sufficient weight range on `𝓓(puncturedEuclidean N, ℝ)` for `N ≥ 2`.**
The weighted critical Hardy–Rellich Hessian inequality holds for all test functions on
`ℝ^N \ {0}` (`2 ≤ N`) if and only if `a ≠ 0` and `a ≠ N`. -/
theorem exists_hardy_rellich_hessian_iff {N : ℕ} (hN : 2 ≤ N) (a : ℝ) :
    (∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      ∫ x, ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a ≤
        C * ∫ x, hessianHSNorm u x ^ N * ‖x‖ ^ a) ↔
      a ≠ 0 ∧ a ≠ (N : ℝ) := by
  constructor
  · rintro ⟨C, -, hC⟩
    refine ⟨?_, ?_⟩
    · rintro rfl
      refine not_exists_unweighted_hardy_rellich_hessian hN ⟨C, fun u ↦ ?_⟩
      simpa using hC u
    · rintro rfl
      exact not_exists_hardy_rellich_hessian_at_dim (by omega) ⟨C, hC⟩
  · rintro ⟨ha0, haN⟩
    exact ⟨hardyRellichConst N a, hardyRellichConst_pos (by omega) ha0 haN,
      weighted_hardy_rellich_hessian hN ha0 haN⟩

/-! ### 5. Muckenhoupt-range weighted and unweighted Laplacian Hardy–Rellich inequalities -/

/-- **Weighted critical Hardy–Rellich Laplacian inequality (`N ≥ 2`).**
For `2 ≤ N` and `-N < a < N(N - 1)` with `a ≠ 0` and `a ≠ N`, there exists `C > 0` such that
$$\int_{\mathbb{R}^N} \left\|\nabla\left(\frac{u(x)}{\|x\|}\right)\right\|^N \|x\|^a\,\mathrm{d}x
  \le C \int_{\mathbb{R}^N} |\Delta u(x)|^N \|x\|^a\,\mathrm{d}x$$
for every test function `u ∈ 𝓓(puncturedEuclidean N, ℝ)`. -/
theorem exists_weighted_hardy_rellich_laplacian {N : ℕ} {a : ℝ} (hN : 2 ≤ N)
    (ha_lo : -(N : ℝ) < a) (ha_hi : a < (N : ℝ) * ((N : ℝ) - 1))
    (ha0 : a ≠ 0) (haN : a ≠ (N : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      ∫ x, ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a ≤
        C * ∫ x, |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a := by
  have hC₁_pos : 0 < hardyRellichConst N a := hardyRellichConst_pos (by omega) ha0 haN
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_weighted_calderon_zygmund_hessian hN ha_lo ha_hi
  refine ⟨hardyRellichConst N a * C₂, mul_pos hC₁_pos hC₂_pos, fun u ↦ ?_⟩
  calc ∫ x, ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a
      ≤ hardyRellichConst N a * ∫ x, hessianHSNorm u x ^ N * ‖x‖ ^ a :=
          weighted_hardy_rellich_hessian hN ha0 haN u
    _ ≤ hardyRellichConst N a *
          (C₂ * ∫ x, |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a) :=
          mul_le_mul_of_nonneg_left (hC₂ u) hC₁_pos.le
    _ = (hardyRellichConst N a * C₂) *
          ∫ x, |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a := by ring

/-- **Planar weighted critical Hardy–Rellich Laplacian inequality (`N = 2`).**
In dimension two, `-2 < a < 2` automatically excludes `a = 2`, so the weighted Laplacian inequality
holds for every `a ∈ (-2, 2) \ {0}`. -/
theorem exists_weighted_hardy_rellich_laplacian_two {a : ℝ}
    (ha_lo : (-2 : ℝ) < a) (ha_hi : a < 2) (ha0 : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓(puncturedEuclidean 2, ℝ),
      ∫ x, ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ 2 * ‖x‖ ^ a ≤
        C * ∫ x, |Δ (u : EuclideanSpace ℝ (Fin 2) → ℝ) x| ^ 2 * ‖x‖ ^ a :=
  exists_weighted_hardy_rellich_laplacian le_rfl
    (by norm_num; linarith) (by norm_num; linarith) ha0 (by norm_num; linarith)

/-- **Weighted critical Hardy–Rellich Laplacian inequality on radial test functions (`N ≥ 2`).**
On radial test functions, no angular degeneracy occurs at `a = 0`, so the Laplacian inequality
holds throughout `-N < a < N(N - 1)` with `a ≠ N` (including `a = 0`). -/
theorem exists_radial_weighted_hardy_rellich_laplacian {N : ℕ} {a : ℝ} (hN : 2 ≤ N)
    (ha_lo : -(N : ℝ) < a) (ha_hi : a < (N : ℝ) * ((N : ℝ) - 1)) (haN : a ≠ (N : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      IsRadial (u : EuclideanSpace ℝ (Fin N) → ℝ) →
        ∫ x, ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a ≤
          C * ∫ x, |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have ha_pos : 0 < |(N : ℝ) - a| := abs_pos.mpr (sub_ne_zero.mpr haN.symm)
  let C₁ : ℝ := ((N : ℝ) / |(N : ℝ) - a|) ^ N
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_weighted_calderon_zygmund_hessian hN ha_lo ha_hi
  refine ⟨C₁ * C₂, mul_pos hC₁_pos hC₂_pos, fun u hu ↦ ?_⟩
  calc ∫ x, ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a
      ≤ C₁ * ∫ x, hessianHSNorm u x ^ N * ‖x‖ ^ a :=
          weighted_hardy_rellich_of_isRadial hN1 haN u hu
    _ ≤ C₁ * (C₂ * ∫ x, |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a) :=
          mul_le_mul_of_nonneg_left (hC₂ u) hC₁_pos.le
    _ = (C₁ * C₂) * ∫ x, |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a := by ring

/-- **One-dimensional weighted critical Hardy–Rellich Laplacian inequality (`N = 1`).**
For every `a ≠ 1` and `u ∈ 𝓓(puncturedEuclidean 1, ℝ)`,
$$\int_{\mathbb{R}} \left\|\nabla\left(\frac{u(x)}{\|x\|}\right)\right\| \|x\|^a\,\mathrm{d}x
  \le \frac{1}{|1 - a|} \int_{\mathbb{R}} |\Delta u(x)| \|x\|^a\,\mathrm{d}x.$$ -/
theorem weighted_hardy_rellich_laplacian_dim_one {a : ℝ} (ha : a ≠ 1)
    (u : 𝓓(puncturedEuclidean 1, ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin 1), ‖gradient (fun y ↦ u y / ‖y‖) x‖ * ‖x‖ ^ a ≤
      (1 / |1 - a|) *
        ∫ x : EuclideanSpace ℝ (Fin 1),
          |Δ (u : EuclideanSpace ℝ (Fin 1) → ℝ) x| * ‖x‖ ^ a := by
  rw [← weighted_calderon_zygmund_hessian_fin_one a u]
  exact weighted_hardy_rellich_dim_one ha u

/-- **Unweighted critical Hardy–Rellich Laplacian inequality in dimension one (`N = 1`) with sharp
constant `1`.** -/
theorem unweighted_hardy_rellich_laplacian_dim_one
    (u : 𝓓(puncturedEuclidean 1, ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin 1), ‖gradient (fun y ↦ u y / ‖y‖) x‖ ≤
      ∫ x : EuclideanSpace ℝ (Fin 1), |Δ (u : EuclideanSpace ℝ (Fin 1) → ℝ) x| := by
  simpa using weighted_hardy_rellich_laplacian_dim_one (a := 0) zero_ne_one u

/-- **Sharpness of constant `1` in the one-dimensional unweighted Laplacian inequality.**
For every `C < 1`, there exists `u ∈ 𝓓(puncturedEuclidean 1, ℝ)` with positive Laplacian integral
violating the unweighted inequality with constant `C`. -/
theorem exists_gt_mul_unweighted_hardy_rellich_laplacian_dim_one {C : ℝ} (hC : C < 1) :
    ∃ u : 𝓓(puncturedEuclidean 1, ℝ),
      0 < ∫ x : EuclideanSpace ℝ (Fin 1), |Δ (u : EuclideanSpace ℝ (Fin 1) → ℝ) x| ∧
      C * ∫ x : EuclideanSpace ℝ (Fin 1), |Δ (u : EuclideanSpace ℝ (Fin 1) → ℝ) x| <
        ∫ x : EuclideanSpace ℝ (Fin 1), ‖gradient (fun y ↦ u y / ‖y‖) x‖ := by
  have hC' : C < 1 / |1 - (0 : ℝ)| := by simpa using hC
  obtain ⟨u, hu_pos, hu_lt⟩ := exists_gt_mul_weighted_hardy_rellich_dim_one zero_ne_one hC'
  have hcz := weighted_calderon_zygmund_hessian_fin_one 0 u
  simp only [Real.rpow_zero, mul_one] at hu_pos hu_lt hcz
  rw [hcz] at hu_pos hu_lt
  exact ⟨u, hu_pos, hu_lt⟩

/-- **Unweighted (`a = 0`) critical Hardy–Rellich Laplacian inequality on radial test functions for
every dimension `N ≥ 1`.** -/
theorem exists_radial_unweighted_hardy_rellich_laplacian {N : ℕ} (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      IsRadial (u : EuclideanSpace ℝ (Fin N) → ℝ) →
        ∫ x : EuclideanSpace ℝ (Fin N), ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N ≤
          C * ∫ x : EuclideanSpace ℝ (Fin N),
            |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N := by
  rcases eq_or_lt_of_le hN with rfl | hN_gt
  · refine ⟨1, zero_lt_one, fun u _ ↦ ?_⟩
    simpa using unweighted_hardy_rellich_laplacian_dim_one u
  · have hN2 : 2 ≤ N := hN_gt
    have hN_real : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    obtain ⟨C, hC_pos, hC⟩ := exists_radial_weighted_hardy_rellich_laplacian (a := 0) hN2
      (by linarith) (by nlinarith) (by linarith)
    refine ⟨C, hC_pos, fun u hu ↦ ?_⟩
    simpa using hC u hu

/-- **Weighted critical Hardy–Rellich Laplacian inequality on the sub-threshold interval
`-N < a < 1`, `a ≠ 0` (`N ≥ 2`).** -/
theorem exists_weighted_hardy_rellich_laplacian_lt_one {N : ℕ} {a : ℝ} (hN : 2 ≤ N)
    (ha_lo : -(N : ℝ) < a) (ha_hi : a < 1) (ha0 : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      ∫ x, ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a ≤
        C * ∫ x, |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a := by
  have hN_real : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact exists_weighted_hardy_rellich_laplacian hN ha_lo (by nlinarith) ha0 (by linarith)

/-- **Exact characterization of the weighted Laplacian Hardy–Rellich inequality inside the
Muckenhoupt $A_N(\mathbb{R}^N)$ interval (`N ≥ 2`, `-N < a < N(N - 1)`).** -/
theorem exists_weighted_hardy_rellich_laplacian_iff_of_mem_muckenhoupt {N : ℕ} {a : ℝ}
    (hN : 2 ≤ N) (ha_lo : -(N : ℝ) < a) (ha_hi : a < (N : ℝ) * ((N : ℝ) - 1)) :
    (∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      ∫ x, ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a ≤
        C * ∫ x, |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a) ↔
      a ≠ 0 ∧ a ≠ (N : ℝ) := by
  constructor
  · rintro ⟨C, -, hC⟩
    refine ⟨?_, ?_⟩
    · rintro rfl
      refine not_exists_unweighted_hardy_rellich_laplacian hN ⟨C, fun u ↦ ?_⟩
      simpa using hC u
    · rintro rfl
      exact not_exists_hardy_rellich_laplacian_at_dim (by omega) ⟨C, hC⟩
  · rintro ⟨ha0, haN⟩
    exact exists_weighted_hardy_rellich_laplacian hN ha_lo ha_hi ha0 haN

/-- **Exact characterization of the radial weighted Laplacian Hardy–Rellich inequality inside the
Muckenhoupt $A_N(\mathbb{R}^N)$ interval (`N ≥ 2`, `-N < a < N(N - 1)`).** -/
theorem exists_radial_weighted_hardy_rellich_laplacian_iff_of_mem_muckenhoupt {N : ℕ} {a : ℝ}
    (hN : 2 ≤ N) (ha_lo : -(N : ℝ) < a) (ha_hi : a < (N : ℝ) * ((N : ℝ) - 1)) :
    (∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      IsRadial (u : EuclideanSpace ℝ (Fin N) → ℝ) →
        ∫ x, ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a ≤
          C * ∫ x, |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a) ↔
      a ≠ (N : ℝ) := by
  constructor
  · rintro ⟨C, -, hC⟩ rfl
    exact not_exists_radial_hardy_rellich_laplacian_at_dim (by omega) ⟨C, hC⟩
  · intro haN
    exact exists_radial_weighted_hardy_rellich_laplacian hN ha_lo ha_hi haN

end Papers.arxiv_2606_15668

end
