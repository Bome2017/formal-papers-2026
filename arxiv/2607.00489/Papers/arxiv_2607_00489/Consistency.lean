module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Matthias Ehrhardt, Moulay
   Rchid Sidi Ammi, "A Nonstandard Finite Difference Scheme for a Nonlinear Parabolic Equation
   with p-Laplacian-Type Diffusion", arXiv:2607.00489 (v1), https://arxiv.org/abs/2607.00489.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00489.Scheme
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Truncation Error and Consistency Analysis of the NSFD Scheme

Formalization of Proposition 4 (Section 3) of Zinihi, Ehrhardt, and Sidi Ammi
(`arXiv:2607.00489v1`):
- `sampleGrid2D`, `truncationError2D`, `truncationError2D_eq_sub_add`: grid sampling and exact
  three-part decomposition of $\tau_{ij}^m$ into temporal, spatial, and reaction residuals.
- `temporalDiff_sub_deriv_isBigO`: $\mathcal{O}(k)$ consistency for $C^2$ temporal profiles and
  any Mickens denominator function $\phi(k) = k + \mathcal{O}(k^2)$.
- `reactionLinearized_sub_isBigO`, `reactionEval_sub_isBigO`: $\mathcal{O}(k)$ consistency for
  both $f^+(u^m) - f^-(u^m)(u^{m+1}/u^m)$ and $f^+(u^m) - f^-(u^{m+1})$.
- `skewPLaplacian2D_interior`, `centeredSecondDiff_sub_secondDeriv_le`,
  `skewPLaplacian2D_p_eq_two_sub_pLaplacian2D`, `truncationError2D_p_eq_two`,
  `truncationError2D_p_eq_two_of_le_pow_four`, `truncationError2D_p_eq_two_stationary`,
  `skewPLaplacian2D_eq_nodalProd_secondDiff`, `skewPLaplacian2D_eq_nodalProd_continuum_secondDiff`:
  interior stencil reduction, sharp $\mathcal{O}(k + h^2 + k/h^2)$ bound for $p = 2$, and
  general-$p$ nodal-product decomposition. See `README.md#formalization-notes` for Proposition 4
  details.
-/

@[expose] public section

namespace Papers.arxiv_2607_00489

open Filter Asymptotics Set

/-! ### Discrete Sampling and Local Truncation Error Decomposition (`\label{P1}`) -/

/-- Sample $u(x, y, t)$ onto the uniform 2D grid $(x_i, y_j) = (x_0 + ih, y_0 + jh)$ at time $t$. -/
def sampleGrid2D (x₀ y₀ h t : ℝ) (u : ℝ × ℝ × ℝ → ℝ) {Nx Ny : ℕ} : Grid2D Nx Ny :=
  fun ⟨i, j⟩ ↦ u (x₀ + (i : ℝ) * h, y₀ + (j : ℝ) * h, t)

@[simp]
lemma sampleGrid2D_apply (x₀ y₀ h t : ℝ) (u : ℝ × ℝ × ℝ → ℝ) {Nx Ny : ℕ}
    (i : Fin (Nx + 1)) (j : Fin (Ny + 1)) :
    sampleGrid2D (Nx := Nx) (Ny := Ny) x₀ y₀ h t u (i, j) =
      u (x₀ + (i : ℝ) * h, y₀ + (j : ℝ) * h, t) := rfl

/-- Local truncation error $\tau_{ij}^m$ of the implicit NSFD scheme (`\eqref{E2.1}`)
relative to the continuous parabolic $p$-Laplacian PDE (`\eqref{E1.1}`). -/
noncomputable def truncationError2D {Nx Ny : ℕ} (p lam h k : ℝ) (φ f : ℝ → ℝ)
    (u : ℝ × ℝ × ℝ → ℝ) (x₀ y₀ t_m : ℝ) (i : Fin (Nx + 1)) (j : Fin (Ny + 1)) : ℝ :=
  nsfdImplicitResidual2D p lam h k φ f
    (sampleGrid2D x₀ y₀ h t_m u) (sampleGrid2D x₀ y₀ h (t_m + k) u) (i, j) -
    continuousPDEResidual2D p lam f u (x₀ + (i : ℝ) * h) (y₀ + (j : ℝ) * h) t_m

lemma truncationError2D_def {Nx Ny : ℕ} (p lam h k : ℝ) (φ f : ℝ → ℝ)
    (u : ℝ × ℝ × ℝ → ℝ) (x₀ y₀ t_m : ℝ) (i : Fin (Nx + 1)) (j : Fin (Ny + 1)) :
    truncationError2D (Nx := Nx) (Ny := Ny) p lam h k φ f u x₀ y₀ t_m i j =
      nsfdImplicitResidual2D p lam h k φ f
        (sampleGrid2D x₀ y₀ h t_m u) (sampleGrid2D x₀ y₀ h (t_m + k) u) (i, j) -
        continuousPDEResidual2D p lam f u (x₀ + (i : ℝ) * h) (y₀ + (j : ℝ) * h) t_m := rfl

/-- Exact three-part decomposition of $\tau_{ij}^m$ into temporal, spatial diffusion, and
nonlocal reaction splitting residuals (Steps 1–3 of Proposition 4). -/
theorem truncationError2D_eq_sub_add {Nx Ny : ℕ} (p lam h k : ℝ) (φ f : ℝ → ℝ)
    (u : ℝ × ℝ × ℝ → ℝ) (x₀ y₀ t_m : ℝ) (i : Fin (Nx + 1)) (j : Fin (Ny + 1)) :
    let xi := x₀ + (i : ℝ) * h
    let yj := y₀ + (j : ℝ) * h
    truncationError2D p lam h k φ f u x₀ y₀ t_m i j =
      ((u (xi, yj, t_m + k) - u (xi, yj, t_m)) / φ k - deriv (fun τ ↦ u (xi, yj, τ)) t_m) -
      lam * (skewPLaplacian2D p h (sampleGrid2D x₀ y₀ h t_m u)
        (sampleGrid2D x₀ y₀ h (t_m + k) u) (i, j) -
        pLaplacian2D p (fun q ↦ u (q.1, q.2, t_m)) xi yj) -
      ((posPart f (u (xi, yj, t_m)) -
        negPart f (u (xi, yj, t_m)) * (u (xi, yj, t_m + k) / u (xi, yj, t_m))) -
        f (u (xi, yj, t_m))) := by
  intro xi yj
  change ((u (xi, yj, t_m + k) - u (xi, yj, t_m)) / φ k -
      (lam * skewPLaplacian2D p h (sampleGrid2D x₀ y₀ h t_m u)
        (sampleGrid2D x₀ y₀ h (t_m + k) u) (i, j) + posPart f (u (xi, yj, t_m)) -
       negPart f (u (xi, yj, t_m)) * (u (xi, yj, t_m + k) / u (xi, yj, t_m)))) -
    (deriv (fun τ ↦ u (xi, yj, τ)) t_m -
      lam * pLaplacian2D p (fun q ↦ u (q.1, q.2, t_m)) xi yj - f (u (xi, yj, t_m))) = _
  ring

/-! ### Step 1: Temporal Derivative Consistency (`\label{P1}`) -/

private lemma taylor_first_order_bound_of_bound {g : ℝ → ℝ} {A B M₂ t₀ k : ℝ}
    (hg : ContDiff ℝ 2 g) (ht₀ : t₀ ∈ Icc A B) (htk : t₀ + k ∈ Icc A B) (hk : 0 ≤ k)
    (hM₂ : ∀ τ ∈ Icc A B, |iteratedDeriv 2 g τ| ≤ M₂) :
    |g (t₀ + k) - g t₀ - k * deriv g t₀| ≤ (M₂ / 2) * k ^ 2 := by
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · simp
  have hne : t₀ ≠ t₀ + k := by linarith
  have hsub : uIcc t₀ (t₀ + k) ⊆ Icc A B := by
    rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc ht₀.1 htk.2
  obtain ⟨t', ht', hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne hg.contDiffOn
  have hpoly : taylorWithinEval g 1 (uIcc t₀ (t₀ + k)) t₀ (t₀ + k) = g t₀ + k * deriv g t₀ := by
    have h1 : iteratedDerivWithin 1 g (uIcc t₀ (t₀ + k)) t₀ = deriv g t₀ := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
        (hg.contDiffAt.of_le (by norm_num)) left_mem_uIcc, iteratedDeriv_one]
    simp [taylorWithinEval_succ, taylor_within_zero_eval, h1, mul_comm]
  rw [hpoly, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num, add_sub_cancel_left] at hrem
  have heq : g (t₀ + k) - g t₀ - k * deriv g t₀ = iteratedDeriv 2 g t' * k ^ 2 / 2 := by linarith
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg k)]
  linarith [mul_le_mul_of_nonneg_right (hM₂ t' (hsub (Ioo_subset_Icc_self ht'))) (sq_nonneg k)]

private lemma isDenominatorFunction_small_bounds {φ : ℝ → ℝ} (hφ : IsDenominatorFunction φ) :
    ∃ C₂' > 0, ∃ k₀ > 0, ∀ k : ℝ, 0 < k → k ≤ k₀ →
      |φ k - k| ≤ C₂' * k ^ 2 ∧ k / 2 ≤ φ k := by
  obtain ⟨C₂, hC₂⟩ := isBigO_iff.mp hφ.2
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC₂)
  have hC₂'_pos : 0 < max C₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨max C₂ 1, hC₂'_pos, min 1 (min (1 / (2 * max C₂ 1)) (r₀ / 2)),
    lt_min zero_lt_one (lt_min (div_pos zero_lt_one (mul_pos zero_lt_two hC₂'_pos))
      (half_pos hr₀_pos)), fun k hk0 hkk₀ ↦ ?_⟩
  have hkC : k ≤ 1 / (2 * max C₂ 1) := hkk₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hkr : k < r₀ := lt_of_le_of_lt (hkk₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (half_lt_self hr₀_pos)
  have hφ_sub : |φ k - k| ≤ max C₂ 1 * k ^ 2 := by
    have hk_norm := hr₀ (by simpa [Real.dist_eq, abs_of_pos hk0] using hkr) hk0
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg k)] at hk_norm
    exact hk_norm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg k))
  have hmul : max C₂ 1 * k ≤ 1 / 2 := by
    have := (le_div_iff₀ (mul_pos zero_lt_two hC₂'_pos)).mp hkC; linarith
  have h1 : max C₂ 1 * k ^ 2 ≤ k / 2 := by nlinarith
  exact ⟨hφ_sub, by linarith [neg_le_abs (φ k - k)]⟩

private lemma nonstandard_quotient_bound {g φ : ℝ → ℝ} {t₀ k M₁ M₂ C₂ : ℝ}
    (hk : 0 ≤ k) (hM₁ : |deriv g t₀| ≤ M₁) (hM₂ : 0 ≤ M₂) (hC₂ : 0 ≤ C₂)
    (hφ_pos : 0 < φ k) (hφ_lower : k / 2 ≤ φ k) (hφ_sub : |φ k - k| ≤ C₂ * k ^ 2)
    (htay : |g (t₀ + k) - g t₀ - k * deriv g t₀| ≤ (M₂ / 2) * k ^ 2) :
    |(g (t₀ + k) - g t₀) / φ k - deriv g t₀| ≤ 2 * (M₂ / 2 + M₁ * C₂) * k := by
  have hid : (g (t₀ + k) - g t₀) / φ k - deriv g t₀ =
      ((g (t₀ + k) - g t₀ - k * deriv g t₀) - deriv g t₀ * (φ k - k)) / φ k := by
    field_simp [hφ_pos.ne']; ring
  rw [hid, abs_div, abs_of_pos hφ_pos, div_le_iff₀ hφ_pos]
  have htri := abs_sub (g (t₀ + k) - g t₀ - k * deriv g t₀) (deriv g t₀ * (φ k - k))
  rw [abs_mul] at htri
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans hM₁
  calc |(g (t₀ + k) - g t₀ - k * deriv g t₀) - deriv g t₀ * (φ k - k)|
      ≤ |g (t₀ + k) - g t₀ - k * deriv g t₀| + |deriv g t₀| * |φ k - k| := htri
    _ ≤ (M₂ / 2) * k ^ 2 + M₁ * (C₂ * k ^ 2) := by gcongr
    _ = 2 * (M₂ / 2 + M₁ * C₂) * k * (k / 2) := by ring
    _ ≤ 2 * (M₂ / 2 + M₁ * C₂) * k * φ k := mul_le_mul_of_nonneg_left hφ_lower (by positivity)

/-- **Step 1 of Proposition 4**: For $g \in C^2(\mathbb{R})$ and any Mickens
denominator function $\phi(k) = k + \mathcal{O}(k^2)$,
$(g(t_0 + k) - g(t_0)) / \phi(k) - g'(t_0) = \mathcal{O}(k)$ as $k \to 0^+$. -/
theorem temporalDiff_sub_deriv_isBigO {g φ : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hφ : IsDenominatorFunction φ) (t₀ : ℝ) :
    (fun k ↦ (g (t₀ + k) - g t₀) / φ k - deriv g t₀) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun k ↦ k) := by
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hg.continuous_iteratedDeriv 2 (by norm_num)).continuousOn (s := Icc t₀ (t₀ + 1)))
  have hM₂' : ∀ τ ∈ Icc t₀ (t₀ + 1), |iteratedDeriv 2 g τ| ≤ max M₂ 0 := fun τ hτ ↦ by
    have hb := hM₂ τ hτ; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ _)
  obtain ⟨C₂', hC₂', k₀, hk₀, hφb⟩ := isDenominatorFunction_small_bounds hφ
  have hmin : (0 : ℝ) < min 1 k₀ := lt_min zero_lt_one hk₀
  rw [isBigO_iff]
  refine ⟨2 * (max M₂ 0 / 2 + |deriv g t₀| * C₂'), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (a := min 1 k₀) hmin] with k ⟨hk0, hk_lt⟩
  have hk1 : k ≤ 1 := (hk_lt.trans_le (min_le_left _ _)).le
  obtain ⟨hφ_sub, hφ_lo⟩ := hφb k hk0 (hk_lt.trans_le (min_le_right _ _)).le
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hk0.le]
  exact nonstandard_quotient_bound hk0.le le_rfl (le_max_right _ _) hC₂'.le (hφ.1 k hk0)
    hφ_lo hφ_sub (taylor_first_order_bound_of_bound hg ⟨le_rfl, by linarith⟩
      ⟨by linarith, by linarith⟩ hk0.le hM₂')

/-! ### Step 3: Nonlocal Reaction Splitting Consistency (`\label{P1}`) -/

private lemma shift_sub_isBigO_nhdsWithin {g : ℝ → ℝ} {t₀ : ℝ}
    (hg : DifferentiableAt ℝ g t₀) :
    (fun k ↦ g (t₀ + k) - g t₀) =O[nhdsWithin 0 (Set.Ioi 0)] (fun k ↦ k) := by
  have htend : Tendsto (fun k : ℝ ↦ t₀ + k) (nhdsWithin 0 (Set.Ioi 0)) (nhds t₀) := by
    have h0 : Tendsto (fun k : ℝ ↦ t₀ + k) (nhds 0) (nhds (t₀ + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  simpa [Function.comp_def] using hg.hasDerivAt.isBigO_sub.comp_tendsto htend

/-- **Step 3a of Proposition 4**: For $u(x, y, t_0) \neq 0$ and $t \mapsto u(x,y,t)$
differentiable at $t_0$, $f^+(u^m) - f^-(u^m)(u^{m+1}/u^m) - f(u^m) = \mathcal{O}(k)$. -/
theorem reactionLinearized_sub_isBigO {f : ℝ → ℝ} {u : ℝ × ℝ × ℝ → ℝ} {x y t₀ : ℝ}
    (hu0 : u (x, y, t₀) ≠ 0) (huDiff : DifferentiableAt ℝ (fun τ ↦ u (x, y, τ)) t₀) :
    (fun k ↦ (posPart f (u (x, y, t₀)) -
      negPart f (u (x, y, t₀)) * (u (x, y, t₀ + k) / u (x, y, t₀))) -
      f (u (x, y, t₀))) =O[nhdsWithin 0 (Set.Ioi 0)] (fun k ↦ k) := by
  have hmul := (shift_sub_isBigO_nhdsWithin huDiff).const_mul_left
    (-(negPart f (u (x, y, t₀)) / u (x, y, t₀)))
  refine hmul.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
  dsimp only
  symm
  have hsplit := posPart_sub_negPart f (u (x, y, t₀))
  calc (posPart f (u (x, y, t₀)) -
        negPart f (u (x, y, t₀)) * (u (x, y, t₀ + k) / u (x, y, t₀))) -
        f (u (x, y, t₀))
      = (posPart f (u (x, y, t₀)) - f (u (x, y, t₀))) -
          (negPart f (u (x, y, t₀)) / u (x, y, t₀)) * u (x, y, t₀ + k) := by ring
    _ = negPart f (u (x, y, t₀)) * (u (x, y, t₀) / u (x, y, t₀)) -
          (negPart f (u (x, y, t₀)) / u (x, y, t₀)) * u (x, y, t₀ + k) := by
          rw [div_self hu0, mul_one]; linarith
    _ = -(negPart f (u (x, y, t₀)) / u (x, y, t₀)) * (u (x, y, t₀ + k) - u (x, y, t₀)) := by ring

/-- **Step 3b of Proposition 4**: For Lipschitz $f$ and $t \mapsto u(x, y, t)$
differentiable at $t_0$, $f^+(u(x,y,t_0)) - f^-(u(x,y,t_0+k)) - f(u(x,y,t_0)) = \mathcal{O}(k)$. -/
theorem reactionEval_sub_isBigO {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    {u : ℝ × ℝ × ℝ → ℝ} {x y t₀ : ℝ}
    (huDiff : DifferentiableAt ℝ (fun τ ↦ u (x, y, τ)) t₀) :
    (fun k ↦ (posPart f (u (x, y, t₀)) - negPart f (u (x, y, t₀ + k))) -
      f (u (x, y, t₀))) =O[nhdsWithin 0 (Set.Ioi 0)] (fun k ↦ k) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (shift_sub_isBigO_nhdsWithin huDiff)
  rw [isBigO_iff]
  refine ⟨(K : ℝ) * max C 0, ?_⟩
  filter_upwards [hC] with k hk
  rw [Real.norm_eq_abs] at hk ⊢
  rw [show (posPart f (u (x, y, t₀)) - negPart f (u (x, y, t₀ + k))) - f (u (x, y, t₀)) =
      negPart f (u (x, y, t₀)) - negPart f (u (x, y, t₀ + k)) by
    linarith [posPart_sub_negPart f (u (x, y, t₀))]]
  have h2 : |f (u (x, y, t₀)) - f (u (x, y, t₀ + k))| ≤
      (K : ℝ) * |u (x, y, t₀ + k) - u (x, y, t₀)| := by
    simpa [Real.dist_eq, abs_sub_comm] using hf.dist_le_mul (u (x, y, t₀)) (u (x, y, t₀ + k))
  calc |negPart f (u (x, y, t₀)) - negPart f (u (x, y, t₀ + k))|
      ≤ (K : ℝ) * |u (x, y, t₀ + k) - u (x, y, t₀)| :=
        (abs_negPart_sub_le f (u (x, y, t₀)) (u (x, y, t₀ + k))).trans h2
    _ ≤ (K : ℝ) * (max C 0 * |k|) := by
        gcongr; exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    _ = (K : ℝ) * max C 0 * |k| := by ring

/-! ### Step 2: Interior Stencil, Centered Second Differences, and Spatial Consistency -/

private lemma skewPLaplacian2D_formula {Nx Ny : ℕ} (p h : ℝ) (u uNext : Grid2D Nx Ny)
    (i : Fin (Nx + 1)) (j : Fin (Ny + 1)) :
    skewPLaplacian2D p h u uNext (i, j) =
      (evalGhost2D u ((i : ℤ) + 1) (j : ℤ) * phiPNode p h u ((i : ℤ) + 1) (j : ℤ) +
       evalGhost2D u (i : ℤ) ((j : ℤ) + 1) * phiPNode p h u (i : ℤ) ((j : ℤ) + 1) -
       4 * uNext (i, j) * phiPNode p h u (i : ℤ) (j : ℤ) +
       evalGhost2D u ((i : ℤ) - 1) (j : ℤ) * phiPNode p h u ((i : ℤ) - 1) (j : ℤ) +
       evalGhost2D u (i : ℤ) ((j : ℤ) - 1) * phiPNode p h u (i : ℤ) ((j : ℤ) - 1)) / h ^ 2 := rfl

private lemma phiPNode_two {Nx Ny : ℕ} (h : ℝ) (u : Grid2D Nx Ny) (mx my : ℤ) :
    phiPNode 2 h u mx my = 1 := phiP_two _

private lemma pLaplacian2D_two (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    pLaplacian2D 2 u x y =
      partialX (fun q ↦ partialX u q.1 q.2) x y + partialY (fun q ↦ partialY u q.1 q.2) x y := by
  change partialX (fun q ↦ phiP 2 (spatialGradNorm u q.1 q.2) * partialX u q.1 q.2) x y +
    partialY (fun q ↦ phiP 2 (spatialGradNorm u q.1 q.2) * partialY u q.1 q.2) x y = _
  simp only [phiP_two, one_mul]

private lemma phiPNode_formula {Nx Ny : ℕ} (p h : ℝ) (u : Grid2D Nx Ny) (mx my : ℤ) :
    phiPNode p h u mx my = phiP p (Real.sqrt
      (((evalGhost2D u (mx + 1) my - evalGhost2D u (mx - 1) my) / (2 * h)) ^ 2 +
       ((evalGhost2D u mx (my + 1) - evalGhost2D u mx (my - 1)) / (2 * h)) ^ 2)) := rfl

/-- At any interior node $(i, j)$ ($1 \le i \le N_x - 1$, $1 \le j \le N_y - 1$), Neumann ghost
reflection in $\mathcal{D}_h^{NS}$ (`skewPLaplacian2D`) reduces to direct neighbor evaluation. -/
lemma skewPLaplacian2D_interior {Nx Ny : ℕ} (p h : ℝ) (u uNext : Grid2D Nx Ny)
    (i : Fin (Nx + 1)) (j : Fin (Ny + 1))
    (hi1 : 1 ≤ (i : ℕ)) (hi2 : (i : ℕ) + 1 ≤ Nx) (hj1 : 1 ≤ (j : ℕ)) (hj2 : (j : ℕ) + 1 ≤ Ny) :
    let ip : Fin (Nx + 1) := ⟨(i : ℕ) + 1, by omega⟩
    let im : Fin (Nx + 1) := ⟨(i : ℕ) - 1, by omega⟩
    let jp : Fin (Ny + 1) := ⟨(j : ℕ) + 1, by omega⟩
    let jm : Fin (Ny + 1) := ⟨(j : ℕ) - 1, by omega⟩
    skewPLaplacian2D p h u uNext (i, j) =
      (u (ip, j) * phiPNode p h u ((i : ℤ) + 1) (j : ℤ) +
       u (i, jp) * phiPNode p h u (i : ℤ) ((j : ℤ) + 1) -
       4 * uNext (i, j) * phiPNode p h u (i : ℤ) (j : ℤ) +
       u (im, j) * phiPNode p h u ((i : ℤ) - 1) (j : ℤ) +
       u (i, jm) * phiPNode p h u (i : ℤ) ((j : ℤ) - 1)) / h ^ 2 := by
  intro ip im jp jm
  rw [skewPLaplacian2D_formula, show ((i : ℤ) + 1) = (ip : ℤ) by simp [ip],
    show ((i : ℤ) - 1) = (im : ℤ) by simp [im]; omega,
    show ((j : ℤ) + 1) = (jp : ℤ) by simp [jp],
    show ((j : ℤ) - 1) = (jm : ℤ) by simp [jm]; omega,
    evalGhost2D_interior, evalGhost2D_interior, evalGhost2D_interior, evalGhost2D_interior]

private lemma skewPLaplacian2D_sampleGrid2D_interior {Nx Ny : ℕ} (p h k : ℝ)
    (u : ℝ × ℝ × ℝ → ℝ) (x₀ y₀ t_m : ℝ) (i : Fin (Nx + 1)) (j : Fin (Ny + 1))
    (hi1 : 1 ≤ (i : ℕ)) (hi2 : (i : ℕ) + 1 ≤ Nx) (hj1 : 1 ≤ (j : ℕ)) (hj2 : (j : ℕ) + 1 ≤ Ny) :
    let xi := x₀ + (i : ℝ) * h; let yj := y₀ + (j : ℝ) * h
    let um := sampleGrid2D x₀ y₀ h t_m u
    skewPLaplacian2D p h um (sampleGrid2D x₀ y₀ h (t_m + k) u) (i, j) =
      (u (xi + h, yj, t_m) * phiPNode p h um ((i : ℤ) + 1) (j : ℤ) +
       u (xi, yj + h, t_m) * phiPNode p h um (i : ℤ) ((j : ℤ) + 1) -
       4 * u (xi, yj, t_m + k) * phiPNode p h um (i : ℤ) (j : ℤ) +
       u (xi - h, yj, t_m) * phiPNode p h um ((i : ℤ) - 1) (j : ℤ) +
       u (xi, yj - h, t_m) * phiPNode p h um (i : ℤ) ((j : ℤ) - 1)) / h ^ 2 := by
  intro xi yj um
  rw [skewPLaplacian2D_interior p h _ _ i j hi1 hi2 hj1 hj2]; dsimp only [sampleGrid2D, xi, yj, um]
  rw [show x₀ + (((i : ℕ) + 1 : ℕ) : ℝ) * h = (x₀ + (i : ℝ) * h) + h by push_cast; ring,
    show x₀ + (((i : ℕ) - 1 : ℕ) : ℝ) * h = (x₀ + (i : ℝ) * h) - h by
      rw [Nat.cast_sub hi1]; push_cast; ring,
    show y₀ + (((j : ℕ) + 1 : ℕ) : ℝ) * h = (y₀ + (j : ℝ) * h) + h by push_cast; ring,
    show y₀ + (((j : ℕ) - 1 : ℕ) : ℝ) * h = (y₀ + (j : ℝ) * h) - h by
      rw [Nat.cast_sub hj1]; push_cast; ring]

private lemma taylor_third_order_rem {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) (x δ : ℝ) :
    ∃ ξ ∈ uIcc x (x + δ),
      g (x + δ) - (g x + δ * iteratedDeriv 1 g x + (δ ^ 2 / 2) * iteratedDeriv 2 g x +
        (δ ^ 3 / 6) * iteratedDeriv 3 g x) = iteratedDeriv 4 g ξ * δ ^ 4 / 24 := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · exact ⟨x, left_mem_uIcc, by simp⟩
  have hne : x ≠ x + δ := fun h ↦ hδ (by linarith)
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne hg.contDiffOn
  refine ⟨ξ, Ioo_subset_Icc_self hξ, ?_⟩
  have hd : ∀ m ≤ 3, iteratedDerivWithin m g (uIcc x (x + δ)) x = iteratedDeriv m g x :=
    fun m hm ↦ iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      (hg.contDiffAt.of_le (by exact_mod_cast (hm.trans (by omega : 3 ≤ 4)))) left_mem_uIcc
  have hpoly : taylorWithinEval g 3 (uIcc x (x + δ)) x (x + δ) =
      g x + δ * iteratedDeriv 1 g x + (δ ^ 2 / 2) * iteratedDeriv 2 g x +
        (δ ^ 3 / 6) * iteratedDeriv 3 g x := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, hd 1 (by omega), hd 2 (by omega),
      hd 3 (by omega), Nat.factorial_zero, Nat.factorial_one, Nat.cast_zero, Nat.cast_one,
      zero_add, smul_eq_mul, add_sub_cancel_left]
    norm_num; ring
  rw [hpoly, show ((4 : ℕ).factorial : ℝ) = 24 by norm_num, add_sub_cancel_left] at hrem
  exact hrem

private lemma centeredSecondDiff_sub_secondDeriv_le_of_bound {g : ℝ → ℝ}
    (hg : ContDiff ℝ 4 g) {A B M₄ x h : ℝ}
    (hxm : x - h ∈ Icc A B) (hxp : x + h ∈ Icc A B) (hh : h ≠ 0)
    (hM₄ : ∀ ξ ∈ Icc A B, |iteratedDeriv 4 g ξ| ≤ M₄) :
    |(g (x + h) - 2 * g x + g (x - h)) / h ^ 2 - iteratedDeriv 2 g x| ≤ (M₄ / 12) * h ^ 2 := by
  have hsub_p : uIcc x (x + h) ⊆ Icc A B :=
    uIcc_subset_Icc ⟨by linarith [hxm.1, hxp.1], by linarith [hxm.2, hxp.2]⟩ hxp
  have hsub_m : uIcc x (x + -h) ⊆ Icc A B := by
    rw [← sub_eq_add_neg]
    exact uIcc_subset_Icc ⟨by linarith [hxm.1, hxp.1], by linarith [hxm.2, hxp.2]⟩ hxm
  obtain ⟨ξ₁, hξ₁, hrem₁⟩ := taylor_third_order_rem hg x h
  obtain ⟨ξ₂, hξ₂, hrem₂⟩ := taylor_third_order_rem hg x (-h)
  rw [← sub_eq_add_neg] at hrem₂
  have hid : (g (x + h) - 2 * g x + g (x - h)) - h ^ 2 * iteratedDeriv 2 g x =
      iteratedDeriv 4 g ξ₁ * h ^ 4 / 24 + iteratedDeriv 4 g ξ₂ * h ^ 4 / 24 := by
    have hsum := congr_arg₂ (· + ·) hrem₁ hrem₂
    linarith [show (-h) ^ 2 = h ^ 2 by ring, show (-h) ^ 3 = -(h ^ 3) by ring,
      show (-h) ^ 4 = h ^ 4 by ring]
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  rw [show (g (x + h) - 2 * g x + g (x - h)) / h ^ 2 - iteratedDeriv 2 g x =
    ((g (x + h) - 2 * g x + g (x - h)) - h ^ 2 * iteratedDeriv 2 g x) / h ^ 2 by field_simp [hh],
    hid, abs_div, abs_of_pos hh2, div_le_iff₀ hh2]
  have hb : ∀ ξ ∈ Icc A B, |iteratedDeriv 4 g ξ * h ^ 4 / 24| ≤ M₄ * h ^ 4 / 24 := fun ξ hξ ↦ by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24),
      abs_of_nonneg (by positivity : 0 ≤ h ^ 4)]
    linarith [mul_le_mul_of_nonneg_right (hM₄ ξ hξ) (by positivity : 0 ≤ h ^ 4)]
  calc |iteratedDeriv 4 g ξ₁ * h ^ 4 / 24 + iteratedDeriv 4 g ξ₂ * h ^ 4 / 24|
      ≤ |iteratedDeriv 4 g ξ₁ * h ^ 4 / 24| + |iteratedDeriv 4 g ξ₂ * h ^ 4 / 24| := abs_add_le _ _
    _ ≤ M₄ * h ^ 4 / 24 + M₄ * h ^ 4 / 24 := add_le_add (hb ξ₁ (hsub_p hξ₁)) (hb ξ₂ (hsub_m hξ₂))
    _ = (M₄ / 12) * h ^ 2 * h ^ 2 := by ring

/-- Centered second-difference truncation bound: for $g \in C^4(\mathbb{R})$ and $H > 0$, there
exists $M_4 \ge 0$ such that
$|(g(x + h) - 2g(x) + g(x - h)) / h^2 - g''(x)| \le M_4 h^2$ for all $0 < h \le H$. -/
theorem centeredSecondDiff_sub_secondDeriv_le {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g)
    (x : ℝ) {H : ℝ} (hH : 0 < H) :
    ∃ M₄ ≥ 0, ∀ h : ℝ, 0 < h → h ≤ H →
      |(g (x + h) - 2 * g x + g (x - h)) / h ^ 2 - iteratedDeriv 2 g x| ≤ M₄ * h ^ 2 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hg.continuous_iteratedDeriv 4 (by norm_num)).continuousOn (s := Icc (x - H) (x + H)))
  refine ⟨max M 0 / 12, by positivity, fun h hh0 hhH ↦ ?_⟩
  refine centeredSecondDiff_sub_secondDeriv_le_of_bound hg (A := x - H) (B := x + H)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hh0.ne' fun ξ hξ ↦ ?_
  have hb := hM ξ hξ; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ _)

/-- Exact spatial operator identity in the linear case $p = 2$: at any interior node $(i, j)$,
$\mathcal{D}_h^{NS} u_{ij}^m - \Delta u(x_i, y_j, t_m)$ equals the sum of the centered
second-difference errors in $x$ and $y$ minus $4(u(x_i,y_j,t_m+k) - u(x_i,y_j,t_m)) / h^2$. -/
theorem skewPLaplacian2D_p_eq_two_sub_pLaplacian2D {Nx Ny : ℕ} (h k : ℝ)
    (u : ℝ × ℝ × ℝ → ℝ) (x₀ y₀ t_m : ℝ) (i : Fin (Nx + 1)) (j : Fin (Ny + 1))
    (hi1 : 1 ≤ (i : ℕ)) (hi2 : (i : ℕ) + 1 ≤ Nx) (hj1 : 1 ≤ (j : ℕ)) (hj2 : (j : ℕ) + 1 ≤ Ny) :
    let xi := x₀ + (i : ℝ) * h; let yj := y₀ + (j : ℝ) * h
    let w : ℝ × ℝ → ℝ := fun q ↦ u (q.1, q.2, t_m)
    skewPLaplacian2D 2 h (sampleGrid2D x₀ y₀ h t_m u)
        (sampleGrid2D x₀ y₀ h (t_m + k) u) (i, j) - pLaplacian2D 2 w xi yj =
      ((w (xi + h, yj) - 2 * w (xi, yj) + w (xi - h, yj)) / h ^ 2 -
        partialX (fun q ↦ partialX w q.1 q.2) xi yj) +
      ((w (xi, yj + h) - 2 * w (xi, yj) + w (xi, yj - h)) / h ^ 2 -
        partialY (fun q ↦ partialY w q.1 q.2) xi yj) -
      4 * ((u (xi, yj, t_m + k) - u (xi, yj, t_m)) / h ^ 2) := by
  intro xi yj w
  rw [skewPLaplacian2D_sampleGrid2D_interior 2 h k u x₀ y₀ t_m i j hi1 hi2 hj1 hj2,
    phiPNode_two, phiPNode_two, phiPNode_two, phiPNode_two, phiPNode_two, pLaplacian2D_two]
  dsimp only [w, xi, yj]; ring

private lemma contDiff_slice_t {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u) (x y : ℝ) :
    ContDiff ℝ 4 (fun τ ↦ u (x, y, τ)) :=
  hu.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

private lemma contDiff_slice_x {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u) (y t : ℝ) :
    ContDiff ℝ 4 (fun ξ ↦ u (ξ, y, t)) :=
  hu.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))

private lemma contDiff_slice_y {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u) (x t : ℝ) :
    ContDiff ℝ 4 (fun η ↦ u (x, η, t)) :=
  hu.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))

private lemma continuous_iteratedDeriv_dir {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    (n : ℕ) (hn : (n : WithTop ℕ∞) ≤ 4) (v : ℝ × ℝ × ℝ) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ |iteratedDeriv n (fun s : ℝ ↦ u (q + s • v)) 0|) := by
  let L : ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hcont : Continuous (fun q : ℝ × ℝ × ℝ ↦ iteratedDeriv n (fun s : ℝ ↦ u (q + s • v)) 0) := by
    have heq : (fun q : ℝ × ℝ × ℝ ↦ iteratedDeriv n (fun s : ℝ ↦ u (q + s • v)) 0) =
        fun q ↦ iteratedFDeriv ℝ n u q (fun _ ↦ v) := by
      ext q
      have huq : ContDiff ℝ 4 (fun z : ℝ × ℝ × ℝ ↦ u (z + q)) :=
        hu.comp (contDiff_id.add contDiff_const)
      have hcomp_fn : (fun s : ℝ ↦ u (q + s • v)) = (fun z : ℝ × ℝ × ℝ ↦ u (z + q)) ∘ L := by
        ext s; simp [L, add_comm]
      rw [hcomp_fn, iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right (𝕜 := ℝ) huq 0 hn]
      simp [L, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        iteratedFDeriv_comp_add_right]
    rw [heq]
    exact (hu.continuous_iteratedFDeriv hn).eval
      (continuous_const : Continuous fun _ : ℝ × ℝ × ℝ ↦ fun _ : Fin n ↦ v)
  exact hcont.abs

private lemma exists_box_bounds {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    (x₀ y₀ t_m h₁ : ℝ) (i j : ℕ) :
    ∃ M₁' M₂' Mx₄' My₄' : ℝ, 0 ≤ M₁' ∧ 0 ≤ M₂' ∧ 0 ≤ Mx₄' ∧ 0 ≤ My₄' ∧
      (∀ (h τ : ℝ), 0 ≤ h → h ≤ h₁ → τ ∈ Icc t_m (t_m + 1) →
        |deriv (fun s ↦ u (x₀ + (i : ℝ) * h, y₀ + (j : ℝ) * h, s)) τ| ≤ M₁') ∧
      (∀ (h τ : ℝ), 0 ≤ h → h ≤ h₁ → τ ∈ Icc t_m (t_m + 1) →
        |iteratedDeriv 2 (fun s ↦ u (x₀ + (i : ℝ) * h, y₀ + (j : ℝ) * h, s)) τ| ≤ M₂') ∧
      (∀ (h ξ : ℝ), 0 ≤ h → h ≤ h₁ → ξ ∈ Icc (x₀ - h₁) (x₀ + ((i : ℝ) + 1) * h₁) →
        |iteratedDeriv 4 (fun s ↦ u (s, y₀ + (j : ℝ) * h, t_m)) ξ| ≤ Mx₄') ∧
      (∀ (h η : ℝ), 0 ≤ h → h ≤ h₁ → η ∈ Icc (y₀ - h₁) (y₀ + ((j : ℝ) + 1) * h₁) →
        |iteratedDeriv 4 (fun s ↦ u (x₀ + (i : ℝ) * h, s, t_m)) η| ≤ My₄') := by
  let B_box := (Icc (x₀ - h₁) (x₀ + ((i : ℝ) + 1) * h₁)) ×ˢ
    ((Icc (y₀ - h₁) (y₀ + ((j : ℝ) + 1) * h₁)) ×ˢ (Icc t_m (t_m + 1)))
  have hcomp_box : IsCompact B_box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M₁, hM₁⟩ := hcomp_box.exists_bound_of_continuousOn
    (continuous_iteratedDeriv_dir hu 1 (by norm_num) (0, 0, 1)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hcomp_box.exists_bound_of_continuousOn
    (continuous_iteratedDeriv_dir hu 2 (by norm_num) (0, 0, 1)).continuousOn
  obtain ⟨Mx₄, hMx₄⟩ := hcomp_box.exists_bound_of_continuousOn
    (continuous_iteratedDeriv_dir hu 4 le_rfl (1, 0, 0)).continuousOn
  obtain ⟨My₄, hMy₄⟩ := hcomp_box.exists_bound_of_continuousOn
    (continuous_iteratedDeriv_dir hu 4 le_rfl (0, 1, 0)).continuousOn
  have hline : ∀ {n : ℕ} {M : ℝ} (v q : ℝ × ℝ × ℝ) (c : ℝ),
      (∀ z ∈ B_box, ‖|iteratedDeriv n (fun s : ℝ ↦ u (z + s • v)) 0|‖ ≤ M) → q ∈ B_box →
      |iteratedDeriv n (fun s : ℝ ↦ u (q + (s - c) • v)) c| ≤ max M 0 := by
    intro n M v q c hM hq
    rw [iteratedDeriv_comp_sub_const n (fun t : ℝ ↦ u (q + t • v)) c]; dsimp only; rw [sub_self]
    have hb := hM q hq; rw [Real.norm_of_nonneg (abs_nonneg _)] at hb
    exact hb.trans (le_max_left _ _)
  refine ⟨max M₁ 0, max M₂ 0, max Mx₄ 0, max My₄ 0,
    le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _, ?_, ?_, ?_, ?_⟩
  · intro h τ hh0 hhh₁ hτ; rw [← iteratedDeriv_one]
    rw [show (fun s ↦ u (x₀ + (i : ℝ) * h, y₀ + (j : ℝ) * h, s)) =
      fun s : ℝ ↦ u ((x₀ + (i : ℝ) * h, y₀ + (j : ℝ) * h, τ) + (s - τ) • (0, 0, 1)) by ext; simp]
    exact hline (0, 0, 1) _ τ hM₁
      ⟨⟨by dsimp; nlinarith, by dsimp; nlinarith⟩, ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩, hτ⟩
  · intro h τ hh0 hhh₁ hτ
    rw [show (fun s ↦ u (x₀ + (i : ℝ) * h, y₀ + (j : ℝ) * h, s)) =
      fun s : ℝ ↦ u ((x₀ + (i : ℝ) * h, y₀ + (j : ℝ) * h, τ) + (s - τ) • (0, 0, 1)) by ext; simp]
    exact hline (0, 0, 1) _ τ hM₂
      ⟨⟨by dsimp; nlinarith, by dsimp; nlinarith⟩, ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩, hτ⟩
  · intro h ξ hh0 hhh₁ hξ
    rw [show (fun s ↦ u (s, y₀ + (j : ℝ) * h, t_m)) =
      fun s : ℝ ↦ u ((ξ, y₀ + (j : ℝ) * h, t_m) + (s - ξ) • (1, 0, 0)) by ext; simp]
    exact hline (1, 0, 0) _ ξ hMx₄
      ⟨hξ, ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩, ⟨le_rfl, by linarith⟩⟩
  · intro h η hh0 hhh₁ hη
    rw [show (fun s ↦ u (x₀ + (i : ℝ) * h, s, t_m)) =
      fun s : ℝ ↦ u ((x₀ + (i : ℝ) * h, η, t_m) + (s - η) • (0, 1, 0)) by ext; simp]
    exact hline (0, 1, 0) _ η hMy₄
      ⟨⟨by dsimp; nlinarith, by dsimp; nlinarith⟩, hη, ⟨le_rfl, by linarith⟩⟩

private lemma exists_nonzero_box_radius {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    {x₀ y₀ t_m : ℝ} (hu0 : u (x₀, y₀, t_m) ≠ 0) (i j : ℕ) :
    ∃ h₁ > 0, ∀ h : ℝ, 0 < h → h ≤ h₁ →
      |u (x₀, y₀, t_m)| / 2 ≤ |u (x₀ + (i : ℝ) * h, y₀ + (j : ℝ) * h, t_m)| := by
  have hcont_xy : Continuous (fun q : ℝ × ℝ ↦ u (q.1, q.2, t_m)) :=
    hu.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_xy.continuousAt
    (|u (x₀, y₀, t_m)| / 2) (half_pos (abs_pos.mpr hu0))
  let R : ℝ := ((i : ℝ) + 1) + ((j : ℝ) + 1) + 1
  have hR_pos : 0 < R := by positivity
  refine ⟨min 1 (δ / (2 * R)), lt_min zero_lt_one (by positivity), fun h hh0 hhh₁ ↦ ?_⟩
  have hbound : ∀ m : ℕ, (m : ℝ) ≤ R → (m : ℝ) * h < δ := fun m hm ↦ by
    have h_le : h ≤ δ / (2 * R) := hhh₁.trans (min_le_right _ _)
    calc (m : ℝ) * h ≤ R * (δ / (2 * R)) := by nlinarith
      _ = δ / 2 := by field_simp [hR_pos.ne']
      _ < δ := half_lt_self hδ_pos
  have hdist : dist (x₀ + (i : ℝ) * h, y₀ + (j : ℝ) * h) (x₀, y₀) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, add_sub_cancel_left, abs_mul, Nat.abs_cast, abs_of_pos hh0]
    exact ⟨hbound i (by simp [R]; linarith), hbound j (by simp [R]; linarith)⟩
  have hd := hδ hdist; rw [Real.dist_eq, abs_sub_comm] at hd; dsimp only [] at hd
  linarith [abs_sub_abs_le_abs_sub (u (x₀, y₀, t_m)) (u (x₀ + (i : ℝ) * h, y₀ + (j : ℝ) * h, t_m))]

private lemma spatial_second_diff_sum_bound {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    {x₀ y₀ t_m h₁ Mx₄' My₄' h : ℝ} (i j : ℕ) (hh0 : 0 < h) (hhh₁ : h ≤ h₁)
    (hMx₄' : ∀ (h ξ : ℝ), 0 ≤ h → h ≤ h₁ → ξ ∈ Icc (x₀ - h₁) (x₀ + ((i : ℝ) + 1) * h₁) →
      |iteratedDeriv 4 (fun s ↦ u (s, y₀ + (j : ℝ) * h, t_m)) ξ| ≤ Mx₄')
    (hMy₄' : ∀ (h η : ℝ), 0 ≤ h → h ≤ h₁ → η ∈ Icc (y₀ - h₁) (y₀ + ((j : ℝ) + 1) * h₁) →
      |iteratedDeriv 4 (fun s ↦ u (x₀ + (i : ℝ) * h, s, t_m)) η| ≤ My₄') :
    let xi := x₀ + (i : ℝ) * h; let yj := y₀ + (j : ℝ) * h
    let w : ℝ × ℝ → ℝ := fun q ↦ u (q.1, q.2, t_m)
    |((w (xi + h, yj) - 2 * w (xi, yj) + w (xi - h, yj)) / h ^ 2 -
        partialX (fun q ↦ partialX w q.1 q.2) xi yj) +
      ((w (xi, yj + h) - 2 * w (xi, yj) + w (xi, yj - h)) / h ^ 2 -
        partialY (fun q ↦ partialY w q.1 q.2) xi yj)| ≤ (Mx₄' / 12 + My₄' / 12) * h ^ 2 := by
  intro xi yj w
  have hx : |(w (xi + h, yj) - 2 * w (xi, yj) + w (xi - h, yj)) / h ^ 2 -
      partialX (fun q ↦ partialX w q.1 q.2) xi yj| ≤ (Mx₄' / 12) * h ^ 2 := by
    rw [← show iteratedDeriv 2 (fun ξ ↦ u (ξ, yj, t_m)) xi =
        partialX (fun q ↦ partialX w q.1 q.2) xi yj by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl]
    exact centeredSecondDiff_sub_secondDeriv_le_of_bound (contDiff_slice_x hu yj t_m)
      ⟨by dsimp [xi]; nlinarith, by dsimp [xi]; nlinarith⟩
      ⟨by dsimp [xi]; nlinarith, by dsimp [xi]; nlinarith⟩ hh0.ne'
      (fun ξ hξ ↦ hMx₄' h ξ hh0.le hhh₁ hξ)
  have hy : |(w (xi, yj + h) - 2 * w (xi, yj) + w (xi, yj - h)) / h ^ 2 -
      partialY (fun q ↦ partialY w q.1 q.2) xi yj| ≤ (My₄' / 12) * h ^ 2 := by
    rw [← show iteratedDeriv 2 (fun η ↦ u (xi, η, t_m)) yj =
        partialY (fun q ↦ partialY w q.1 q.2) xi yj by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl]
    exact centeredSecondDiff_sub_secondDeriv_le_of_bound (contDiff_slice_y hu xi t_m)
      ⟨by dsimp [yj]; nlinarith, by dsimp [yj]; nlinarith⟩
      ⟨by dsimp [yj]; nlinarith, by dsimp [yj]; nlinarith⟩ hh0.ne'
      (fun η hη ↦ hMy₄' h η hh0.le hhh₁ hη)
  calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ (Mx₄' / 12) * h ^ 2 + (My₄' / 12) * h ^ 2 := add_le_add hx hy
    _ = (Mx₄' / 12 + My₄' / 12) * h ^ 2 := by ring

/-- **Linear Case ($p = 2$) Consistency Theorem (`\label{P1}`)**: For $p = 2$, $u \in C^4$,
continuous $f$, a Mickens denominator function $\phi$, and $u(x_0, y_0, t_m) \neq 0$, the local
truncation error at any interior node $(i, j)$ satisfies
$|\tau_{ij}^m| \le C (k + h^2 + k / h^2)$ for all sufficiently small $h, k > 0$. -/
theorem truncationError2D_p_eq_two {Nx Ny : ℕ} (lam : ℝ) {φ f : ℝ → ℝ}
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u) (hf : Continuous f) (hφ : IsDenominatorFunction φ)
    {x₀ y₀ t_m : ℝ} (hu0 : u (x₀, y₀, t_m) ≠ 0) (i : Fin (Nx + 1)) (j : Fin (Ny + 1))
    (hi1 : 1 ≤ (i : ℕ)) (hi2 : (i : ℕ) + 1 ≤ Nx) (hj1 : 1 ≤ (j : ℕ)) (hj2 : (j : ℕ) + 1 ≤ Ny) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∃ k₀ > 0, ∀ h k : ℝ,
      0 < h → h ≤ h₀ → 0 < k → k ≤ k₀ →
      |truncationError2D 2 lam h k φ f u x₀ y₀ t_m i j| ≤ C * (k + h ^ 2 + k / h ^ 2) := by
  obtain ⟨h₁, hh₁_pos, hbox_u⟩ := exists_nonzero_box_radius hu hu0 i j
  obtain ⟨M₁', M₂', Mx₄', My₄', hM₁'_nn, hM₂'_nn, hMx₄'_nn, hMy₄'_nn,
    hM₁', hM₂', hMx₄', hMy₄'⟩ := exists_box_bounds hu x₀ y₀ t_m h₁ i j
  have hcont_xy : Continuous (fun q : ℝ × ℝ ↦ u (q.1, q.2, t_m)) :=
    hu.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  let B_xy := (Icc x₀ (x₀ + ((i : ℝ) + 1) * h₁)) ×ˢ (Icc y₀ (y₀ + ((j : ℝ) + 1) * h₁))
  have hcont_negf : Continuous (fun q : ℝ × ℝ ↦ negPart f (u (q.1, q.2, t_m))) :=
    (hf.comp hcont_xy).neg.max continuous_const
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hcont_negf.continuousOn (s := B_xy))
  let Mf' := max Mf 0
  obtain ⟨C₂', hC₂', k₀, hk₀, hφb⟩ := isDenominatorFunction_small_bounds hφ
  let u₀_abs := |u (x₀, y₀, t_m)|
  have hu₀_pos : 0 < u₀_abs := abs_pos.mpr hu0
  let Ct := 2 * (M₂' / 2 + M₁' * C₂')
  let Cs := |lam| * (Mx₄' / 12 + My₄' / 12)
  let Cskew := 4 * |lam| * M₁'
  let Cr := (Mf' / (u₀_abs / 2)) * M₁'
  refine ⟨Ct + Cs + Cskew + Cr, by positivity, h₁, hh₁_pos, min 1 k₀,
    lt_min zero_lt_one hk₀, fun h k hh0 hhh₁ hk0 hkk₀ ↦ ?_⟩
  let xi := x₀ + (i : ℝ) * h
  let yj := y₀ + (j : ℝ) * h
  have hk1 : k ≤ 1 := hkk₀.trans (min_le_left _ _)
  obtain ⟨hφ_sub, hφ_lo⟩ := hφb k hk0 (hkk₀.trans (min_le_right _ _))
  have hu_diff_le : |u (xi, yj, t_m + k) - u (xi, yj, t_m)| ≤ M₁' * k := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ ↦ u (xi, yj, τ)) (f' := fun τ ↦ deriv (fun s ↦ u (xi, yj, s)) τ)
      (C := M₁') (s := Icc t_m (t_m + 1))
      (fun τ _ ↦
        ((contDiff_slice_t hu xi yj).differentiable (by norm_num) τ).hasDerivAt.hasDerivWithinAt)
      (fun τ hτ ↦ by rw [Real.norm_eq_abs]; exact hM₁' h τ hh0.le hhh₁ hτ)
      (convex_Icc _ _) (x := t_m) (y := t_m + k) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
    rwa [Real.norm_eq_abs, add_sub_cancel_left, Real.norm_of_nonneg hk0.le] at hmvt
  have hterm1 : |(u (xi, yj, t_m + k) - u (xi, yj, t_m)) / φ k -
      deriv (fun τ ↦ u (xi, yj, τ)) t_m| ≤ Ct * k :=
    nonstandard_quotient_bound hk0.le (hM₁' h t_m hh0.le hhh₁ ⟨le_rfl, by linarith⟩)
      hM₂'_nn hC₂'.le (hφ.1 k hk0) hφ_lo hφ_sub
      (taylor_first_order_bound_of_bound ((contDiff_slice_t hu xi yj).of_le (by norm_num))
        ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ hk0.le
        (fun τ hτ ↦ hM₂' h τ hh0.le hhh₁ hτ))
  have hterm2 : |lam * (skewPLaplacian2D 2 h (sampleGrid2D x₀ y₀ h t_m u)
      (sampleGrid2D x₀ y₀ h (t_m + k) u) (i, j) -
      pLaplacian2D 2 (fun q ↦ u (q.1, q.2, t_m)) xi yj)| ≤ Cs * h ^ 2 + Cskew * (k / h ^ 2) := by
    rw [skewPLaplacian2D_p_eq_two_sub_pLaplacian2D h k u x₀ y₀ t_m i j hi1 hi2 hj1 hj2, abs_mul]
    have h2 := spatial_second_diff_sum_bound hu i j hh0 hhh₁ hMx₄' hMy₄'
    have hsk : |4 * ((u (xi, yj, t_m + k) - u (xi, yj, t_m)) / h ^ 2)| ≤ 4 * M₁' * (k / h ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (sq_pos_of_pos hh0)]
      calc 4 * (|u (xi, yj, t_m + k) - u (xi, yj, t_m)| / h ^ 2)
          ≤ 4 * ((M₁' * k) / h ^ 2) := by gcongr
        _ = 4 * M₁' * (k / h ^ 2) := by ring
    have htri := abs_sub
      (((u (xi + h, yj, t_m) - 2 * u (xi, yj, t_m) + u (xi - h, yj, t_m)) / h ^ 2 -
        partialX (fun q ↦ partialX (fun r ↦ u (r.1, r.2, t_m)) q.1 q.2) xi yj) +
       ((u (xi, yj + h, t_m) - 2 * u (xi, yj, t_m) + u (xi, yj - h, t_m)) / h ^ 2 -
        partialY (fun q ↦ partialY (fun r ↦ u (r.1, r.2, t_m)) q.1 q.2) xi yj))
      (4 * ((u (xi, yj, t_m + k) - u (xi, yj, t_m)) / h ^ 2))
    calc |lam| * |_| ≤ |lam| * (((Mx₄' / 12 + My₄' / 12) * h ^ 2) + 4 * M₁' * (k / h ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = Cs * h ^ 2 + Cskew * (k / h ^ 2) := by simp [Cs, Cskew]; ring
  have hu_abs_lower : u₀_abs / 2 ≤ |u (xi, yj, t_m)| := hbox_u h hh0 hhh₁
  have hu_ne : u (xi, yj, t_m) ≠ 0 := abs_pos.mp (lt_of_lt_of_le (half_pos hu₀_pos) hu_abs_lower)
  have hneg_le : negPart f (u (xi, yj, t_m)) ≤ Mf' := by
    have hb := hMf (xi, yj) ⟨⟨by dsimp [xi]; nlinarith, by dsimp [xi]; nlinarith⟩,
      ⟨by dsimp [yj]; nlinarith, by dsimp [yj]; nlinarith⟩⟩
    dsimp only [hcont_negf] at hb; rw [Real.norm_of_nonneg (negPart_nonneg f _)] at hb
    exact hb.trans (le_max_left _ _)
  have hterm3 : |(posPart f (u (xi, yj, t_m)) -
      negPart f (u (xi, yj, t_m)) * (u (xi, yj, t_m + k) / u (xi, yj, t_m))) -
      f (u (xi, yj, t_m))| ≤ Cr * k := by
    have hid : (posPart f (u (xi, yj, t_m)) -
        negPart f (u (xi, yj, t_m)) * (u (xi, yj, t_m + k) / u (xi, yj, t_m))) -
        f (u (xi, yj, t_m)) =
        -(negPart f (u (xi, yj, t_m)) / u (xi, yj, t_m)) *
          (u (xi, yj, t_m + k) - u (xi, yj, t_m)) := by
      have hsplit := posPart_sub_negPart f (u (xi, yj, t_m))
      calc (posPart f (u (xi, yj, t_m)) -
            negPart f (u (xi, yj, t_m)) * (u (xi, yj, t_m + k) / u (xi, yj, t_m))) -
            f (u (xi, yj, t_m))
          = (posPart f (u (xi, yj, t_m)) - f (u (xi, yj, t_m))) -
              (negPart f (u (xi, yj, t_m)) / u (xi, yj, t_m)) * u (xi, yj, t_m + k) := by ring
        _ = negPart f (u (xi, yj, t_m)) * (u (xi, yj, t_m) / u (xi, yj, t_m)) -
              (negPart f (u (xi, yj, t_m)) / u (xi, yj, t_m)) * u (xi, yj, t_m + k) := by
              rw [div_self hu_ne, mul_one]; linarith
        _ = -(negPart f (u (xi, yj, t_m)) / u (xi, yj, t_m)) *
              (u (xi, yj, t_m + k) - u (xi, yj, t_m)) := by ring
    rw [hid, abs_mul, abs_neg, abs_div, abs_of_nonneg (negPart_nonneg f _)]
    calc negPart f (u (xi, yj, t_m)) / |u (xi, yj, t_m)| * |u (xi, yj, t_m + k) - u (xi, yj, t_m)|
        ≤ (Mf' / (u₀_abs / 2)) * (M₁' * k) := by gcongr
      _ = Cr * k := by simp [Cr]; ring
  rw [truncationError2D_eq_sub_add 2 lam h k φ f u x₀ y₀ t_m i j]
  set e1 := (u (xi, yj, t_m + k) - u (xi, yj, t_m)) / φ k - deriv (fun τ ↦ u (xi, yj, τ)) t_m
  set e2 := lam * (skewPLaplacian2D 2 h (sampleGrid2D x₀ y₀ h t_m u)
    (sampleGrid2D x₀ y₀ h (t_m + k) u) (i, j) -
    pLaplacian2D 2 (fun q ↦ u (q.1, q.2, t_m)) xi yj)
  set e3 := (posPart f (u (xi, yj, t_m)) -
    negPart f (u (xi, yj, t_m)) * (u (xi, yj, t_m + k) / u (xi, yj, t_m))) - f (u (xi, yj, t_m))
  have hk_nonneg : 0 ≤ k := hk0.le
  have hh2_nonneg : 0 ≤ h ^ 2 := sq_nonneg h
  have hkh2_nonneg : 0 ≤ k / h ^ 2 := div_nonneg hk0.le hh2_nonneg
  calc |e1 - e2 - e3|
      ≤ Ct * k + (Cs * h ^ 2 + Cskew * (k / h ^ 2)) + Cr * k := by
        linarith [abs_sub (e1 - e2) e3, abs_sub e1 e2]
    _ ≤ (Ct + Cs + Cskew + Cr) * (k + h ^ 2 + k / h ^ 2) := by
        nlinarith [show 0 ≤ Ct by positivity, show 0 ≤ Cs by positivity,
          show 0 ≤ Cskew by positivity, show 0 ≤ Cr by positivity]

/-- Corollary of `truncationError2D_p_eq_two`: under $k \le C_0 h^4$,
$|\tau_{ij}^m| \le C'(k + h^2)$ for $p = 2$. -/
theorem truncationError2D_p_eq_two_of_le_pow_four {Nx Ny : ℕ} (lam : ℝ) {φ f : ℝ → ℝ}
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u) (hf : Continuous f) (hφ : IsDenominatorFunction φ)
    {x₀ y₀ t_m C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hu0 : u (x₀, y₀, t_m) ≠ 0)
    (i : Fin (Nx + 1)) (j : Fin (Ny + 1))
    (hi1 : 1 ≤ (i : ℕ)) (hi2 : (i : ℕ) + 1 ≤ Nx) (hj1 : 1 ≤ (j : ℕ)) (hj2 : (j : ℕ) + 1 ≤ Ny) :
    ∃ C' ≥ 0, ∃ h₀ > 0, ∃ k₀ > 0, ∀ h k : ℝ,
      0 < h → h ≤ h₀ → 0 < k → k ≤ k₀ → k ≤ C₀ * h ^ 4 →
      |truncationError2D 2 lam h k φ f u x₀ y₀ t_m i j| ≤ C' * (k + h ^ 2) := by
  obtain ⟨C, hC, h₀, hh₀, k₀, hk₀, hbound⟩ :=
    truncationError2D_p_eq_two lam hu hf hφ hu0 i j hi1 hi2 hj1 hj2
  refine ⟨C * (1 + C₀), by positivity, h₀, hh₀, k₀, hk₀, fun h k hh0 hhh₀ hk0 hkk₀ hk_pow ↦ ?_⟩
  have hkh2 : k / h ^ 2 ≤ C₀ * h ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hh0)]; linarith [show C₀ * h ^ 2 * h ^ 2 = C₀ * h ^ 4 by ring]
  calc |truncationError2D 2 lam h k φ f u x₀ y₀ t_m i j|
      ≤ C * (k + h ^ 2 + k / h ^ 2) := hbound h k hh0 hhh₀ hk0 hkk₀
    _ ≤ C * (k + h ^ 2 + C₀ * h ^ 2) := by gcongr
    _ ≤ C * (k + h ^ 2 + C₀ * (k + h ^ 2)) := by gcongr; linarith
    _ = C * (1 + C₀) * (k + h ^ 2) := by ring

/-- Corollary of `truncationError2D_p_eq_two`: for stationary $u(x, y, \tau) = u(x, y, t_m)$ with
$u(x_0, y_0, t_m) \neq 0$ at $p = 2$, $|\tau_{ij}^m| \le C' h^2 \le C'(k + h^2)$ unconditionally
in $k > 0$. -/
theorem truncationError2D_p_eq_two_stationary {Nx Ny : ℕ} (lam : ℝ) {φ f : ℝ → ℝ}
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u) {x₀ y₀ t_m : ℝ} (hu0 : u (x₀, y₀, t_m) ≠ 0)
    (hstat : ∀ x y τ, u (x, y, τ) = u (x, y, t_m)) (i : Fin (Nx + 1)) (j : Fin (Ny + 1))
    (hi1 : 1 ≤ (i : ℕ)) (hi2 : (i : ℕ) + 1 ≤ Nx) (hj1 : 1 ≤ (j : ℕ)) (hj2 : (j : ℕ) + 1 ≤ Ny) :
    ∃ C' ≥ 0, ∃ h₀ > 0, ∀ h k : ℝ,
      0 < h → h ≤ h₀ → 0 < k →
      |truncationError2D 2 lam h k φ f u x₀ y₀ t_m i j| ≤ C' * (k + h ^ 2) := by
  obtain ⟨h₁, hh₁_pos, hbox_u⟩ := exists_nonzero_box_radius hu hu0 i j
  obtain ⟨_, _, Mx₄', My₄', _, _, hMx₄'_nn, hMy₄'_nn, _, _, hMx₄', hMy₄'⟩ :=
    exists_box_bounds hu x₀ y₀ t_m h₁ i j
  let Cs := |lam| * (Mx₄' / 12 + My₄' / 12)
  refine ⟨Cs, by positivity, h₁, hh₁_pos, fun h k hh0 hhh₁ hk0 ↦ ?_⟩
  let xi := x₀ + (i : ℝ) * h
  let yj := y₀ + (j : ℝ) * h
  have hu_ne : u (xi, yj, t_m) ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (half_pos (abs_pos.mpr hu0)) (hbox_u h hh0 hhh₁))
  have hderiv0 : deriv (fun τ ↦ u (xi, yj, τ)) t_m = 0 := by
    rw [show (fun τ ↦ u (xi, yj, τ)) = fun _ ↦ u (xi, yj, t_m) from funext (hstat xi yj),
      deriv_const]
  have hstep_eq : u (xi, yj, t_m + k) = u (xi, yj, t_m) := hstat xi yj (t_m + k)
  have h2 := spatial_second_diff_sum_bound hu i j hh0 hhh₁ hMx₄' hMy₄'
  rw [truncationError2D_eq_sub_add 2 lam h k φ f u x₀ y₀ t_m i j,
    skewPLaplacian2D_p_eq_two_sub_pLaplacian2D h k u x₀ y₀ t_m i j hi1 hi2 hj1 hj2]
  dsimp only [xi, yj] at hstep_eq hderiv0 hu_ne h2 ⊢
  rw [hstep_eq, hderiv0, div_self hu_ne, mul_one, posPart_sub_negPart]
  simp only [sub_self, zero_div, zero_sub, sub_zero, mul_zero]
  rw [abs_neg, abs_mul]
  calc |lam| * |_| ≤ |lam| * ((Mx₄' / 12 + My₄' / 12) * h ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = Cs * h ^ 2 := by simp [Cs]; ring
    _ ≤ Cs * (k + h ^ 2) := by nlinarith [show 0 ≤ Cs by positivity]

/-- **General-$p$ Spatial Operator Decomposition (`\label{P1}`)**: At any interior node $(i, j)$,
$\mathcal{D}_h^{NS}$ decomposes into the discrete Laplacian of $u_{rs}^m \Phi_{p,rs}^m$ minus
$4 \Phi_{p,ij}^m (u(x_i, y_j, t_m + k) - u(x_i, y_j, t_m)) / h^2$, approximating
$\Delta(u\,\Phi_p(|\nabla u|))$ rather than $\mathrm{div}(\Phi_p(|\nabla u|)\nabla u)$ for
$p \neq 2$. -/
theorem skewPLaplacian2D_eq_nodalProd_secondDiff {Nx Ny : ℕ} (p h k : ℝ)
    (u : ℝ × ℝ × ℝ → ℝ) (x₀ y₀ t_m : ℝ) (i : Fin (Nx + 1)) (j : Fin (Ny + 1))
    (hi1 : 1 ≤ (i : ℕ)) (hi2 : (i : ℕ) + 1 ≤ Nx) (hj1 : 1 ≤ (j : ℕ)) (hj2 : (j : ℕ) + 1 ≤ Ny) :
    let xi := x₀ + (i : ℝ) * h
    let yj := y₀ + (j : ℝ) * h
    let um := sampleGrid2D x₀ y₀ h t_m u
    let c0 := phiPNode p h um (i : ℤ) (j : ℤ)
    let cxp := phiPNode p h um ((i : ℤ) + 1) (j : ℤ)
    let cxm := phiPNode p h um ((i : ℤ) - 1) (j : ℤ)
    let cyp := phiPNode p h um (i : ℤ) ((j : ℤ) + 1)
    let cym := phiPNode p h um (i : ℤ) ((j : ℤ) - 1)
    skewPLaplacian2D p h um (sampleGrid2D x₀ y₀ h (t_m + k) u) (i, j) =
      ((u (xi + h, yj, t_m) * cxp - 2 * u (xi, yj, t_m) * c0 +
        u (xi - h, yj, t_m) * cxm) / h ^ 2) +
      ((u (xi, yj + h, t_m) * cyp - 2 * u (xi, yj, t_m) * c0 +
        u (xi, yj - h, t_m) * cym) / h ^ 2) -
      4 * c0 * ((u (xi, yj, t_m + k) - u (xi, yj, t_m)) / h ^ 2) := by
  intro xi yj um c0 cxp cxm cyp cym
  rw [skewPLaplacian2D_sampleGrid2D_interior p h k u x₀ y₀ t_m i j hi1 hi2 hj1 hj2]
  dsimp only [xi, yj, um, c0, cxp, cxm, cyp, cym]; ring

/-- At doubly-interior nodes ($2 \le i \le N_x - 2$, $2 \le j \le N_y - 2$), $\mathcal{D}_h^{NS}$
is expressed directly via centered second differences of the continuous nodal-product field
$W(x, y) = u(x, y, t_m)\,\Phi_p(|\nabla_h^0 u(x, y, t_m)|)$. -/
theorem skewPLaplacian2D_eq_nodalProd_continuum_secondDiff {Nx Ny : ℕ} (p h k : ℝ)
    (u : ℝ × ℝ × ℝ → ℝ) (x₀ y₀ t_m : ℝ) (i : Fin (Nx + 1)) (j : Fin (Ny + 1))
    (hi1 : 2 ≤ (i : ℕ)) (hi2 : (i : ℕ) + 2 ≤ Nx) (hj1 : 2 ≤ (j : ℕ)) (hj2 : (j : ℕ) + 2 ≤ Ny) :
    let xi := x₀ + (i : ℝ) * h
    let yj := y₀ + (j : ℝ) * h
    let um := sampleGrid2D (Nx := Nx) (Ny := Ny) x₀ y₀ h t_m u
    let W : ℝ × ℝ → ℝ := fun q ↦
      u (q.1, q.2, t_m) * phiP p (Real.sqrt
        (((u (q.1 + h, q.2, t_m) - u (q.1 - h, q.2, t_m)) / (2 * h)) ^ 2 +
         ((u (q.1, q.2 + h, t_m) - u (q.1, q.2 - h, t_m)) / (2 * h)) ^ 2))
    skewPLaplacian2D p h um (sampleGrid2D x₀ y₀ h (t_m + k) u) (i, j) =
      ((W (xi + h, yj) - 2 * W (xi, yj) + W (xi - h, yj)) / h ^ 2) +
      ((W (xi, yj + h) - 2 * W (xi, yj) + W (xi, yj - h)) / h ^ 2) -
      4 * phiPNode p h um (i : ℤ) (j : ℤ) *
        ((u (xi, yj, t_m + k) - u (xi, yj, t_m)) / h ^ 2) := by
  intro xi yj um W
  let wgt : ℝ × ℝ → ℝ := fun q ↦ phiP p (Real.sqrt
    (((u (q.1 + h, q.2, t_m) - u (q.1 - h, q.2, t_m)) / (2 * h)) ^ 2 +
     ((u (q.1, q.2 + h, t_m) - u (q.1, q.2 - h, t_m)) / (2 * h)) ^ 2))
  have hphi : ∀ (a : Fin (Nx + 1)) (b : Fin (Ny + 1)),
      1 ≤ (a : ℕ) → (a : ℕ) + 1 ≤ Nx → 1 ≤ (b : ℕ) → (b : ℕ) + 1 ≤ Ny →
      phiPNode p h um (a : ℤ) (b : ℤ) = wgt (x₀ + (a : ℝ) * h, y₀ + (b : ℝ) * h) := by
    intro a b ha1 ha2 hb1 hb2
    let ap : Fin (Nx + 1) := ⟨(a : ℕ) + 1, by omega⟩
    let am : Fin (Nx + 1) := ⟨(a : ℕ) - 1, by omega⟩
    let bp : Fin (Ny + 1) := ⟨(b : ℕ) + 1, by omega⟩
    let bm : Fin (Ny + 1) := ⟨(b : ℕ) - 1, by omega⟩
    rw [phiPNode_formula, show ((a : ℤ) + 1) = (ap : ℤ) by simp [ap],
      show ((a : ℤ) - 1) = (am : ℤ) by simp [am]; omega,
      show ((b : ℤ) + 1) = (bp : ℤ) by simp [bp],
      show ((b : ℤ) - 1) = (bm : ℤ) by simp [bm]; omega,
      evalGhost2D_interior, evalGhost2D_interior, evalGhost2D_interior, evalGhost2D_interior]
    dsimp only [um, sampleGrid2D, ap, am, bp, bm, wgt]
    rw [show x₀ + (((a : ℕ) + 1 : ℕ) : ℝ) * h = (x₀ + (a : ℝ) * h) + h by push_cast; ring,
      show x₀ + (((a : ℕ) - 1 : ℕ) : ℝ) * h = (x₀ + (a : ℝ) * h) - h by
        rw [Nat.cast_sub ha1]; push_cast; ring,
      show y₀ + (((b : ℕ) + 1 : ℕ) : ℝ) * h = (y₀ + (b : ℝ) * h) + h by push_cast; ring,
      show y₀ + (((b : ℕ) - 1 : ℕ) : ℝ) * h = (y₀ + (b : ℝ) * h) - h by
        rw [Nat.cast_sub hb1]; push_cast; ring]
  let ip : Fin (Nx + 1) := ⟨(i : ℕ) + 1, by omega⟩
  let im : Fin (Nx + 1) := ⟨(i : ℕ) - 1, by omega⟩
  let jp : Fin (Ny + 1) := ⟨(j : ℕ) + 1, by omega⟩
  let jm : Fin (Ny + 1) := ⟨(j : ℕ) - 1, by omega⟩
  have hc0 : phiPNode p h um (i : ℤ) (j : ℤ) = wgt (xi, yj) :=
    hphi i j (by omega) (by omega) (by omega) (by omega)
  have hcxp : phiPNode p h um ((i : ℤ) + 1) (j : ℤ) = wgt (xi + h, yj) := by
    rw [show ((i : ℤ) + 1) = (ip : ℤ) by simp [ip],
      hphi ip j (by simp [ip]) (by simp [ip]; omega) (by omega) (by omega)]
    congr 1; ext; · dsimp [ip, xi]; push_cast; ring
    · dsimp [yj]
  have hcxm : phiPNode p h um ((i : ℤ) - 1) (j : ℤ) = wgt (xi - h, yj) := by
    rw [show ((i : ℤ) - 1) = (im : ℤ) by simp [im]; omega,
      hphi im j (by simp [im]; omega) (by simp [im]; omega) (by omega) (by omega)]
    congr 1; ext; · dsimp [im, xi]; rw [Nat.cast_sub (by omega : 1 ≤ (i : ℕ))]; push_cast; ring
    · dsimp [yj]
  have hcyp : phiPNode p h um (i : ℤ) ((j : ℤ) + 1) = wgt (xi, yj + h) := by
    rw [show ((j : ℤ) + 1) = (jp : ℤ) by simp [jp],
      hphi i jp (by omega) (by omega) (by simp [jp]) (by simp [jp]; omega)]
    congr 1; ext; · dsimp [xi]
    · dsimp [jp, yj]; push_cast; ring
  have hcym : phiPNode p h um (i : ℤ) ((j : ℤ) - 1) = wgt (xi, yj - h) := by
    rw [show ((j : ℤ) - 1) = (jm : ℤ) by simp [jm]; omega,
      hphi i jm (by omega) (by omega) (by simp [jm]; omega) (by simp [jm]; omega)]
    congr 1; ext; · dsimp [xi]
    · dsimp [jm, yj]; rw [Nat.cast_sub (by omega : 1 ≤ (j : ℕ))]; push_cast; ring
  rw [skewPLaplacian2D_eq_nodalProd_secondDiff p h k u x₀ y₀ t_m i j
    (by omega) (by omega) (by omega) (by omega), hc0, hcxp, hcxm, hcyp, hcym]
  dsimp only [W, wgt, xi, yj]; ring

end Papers.arxiv_2607_00489
