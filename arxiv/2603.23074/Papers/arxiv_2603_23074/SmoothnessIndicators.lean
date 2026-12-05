module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Kuruc, David Levin, Pep Mulet, Juan
   Ruiz-Álvarez, Dionisio F. Yáñez, "Data-dependent approximation through RBF",
   arXiv:2603.23074, https://arxiv.org/abs/2603.23074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23074.Defs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Smoothness Indicators and Scattered Polynomial-Reproducing Weights

Formalization of Section 5 of Kuruc, Levin, Mulet, Ruiz-Álvarez, and Yáñez (`arXiv:2603.23074`),
establishing the asymptotic order `O(h^4)` in smooth regions (Property P1) and `O(1)` jump
detection at discontinuities (Property P2) for uniform 1D and 2D smoothness indicators, the
positive definiteness and unique solvability of the normal and Tikhonov-regularized equations for
scattered polynomial-reproducing Laplacian weights, and the exact reduction of the scattered
indicator to the uniform 3-point 1D and 5-point 2D indicators.

## Main declarations

- `unifIndicator1D_smooth_order_four`, `unifIndicator1D_jump_tendsto`,
  `unifIndicator1D_jump_lower_bound`: Properties P1 and P2 for `unifIndicator1D` (`main.tex`,
  Eq. `\eqref{ud1}`).
- `unifIndicator2D_smooth_order_four`, `unifIndicator2D_jump_tendsto`,
  `unifIndicator2D_jump_lower_bound`: Properties P1 and P2 for `unifIndicator2D` (`main.tex`,
  Eq. `\eqref{ud2}`).
- `gramMatrix_posDef_of_injective`, `tikhonovMatrix_posDef`,
  `polynomial_reproduction_of_moment_eq`: positive definiteness, invertibility, and polynomial
  Laplacian exactness of scattered moment systems (`main.tex`, Section 5).
- `uniformStencil1D`, `uniformLaplacianWeights1D`, `vandermonde1D`,
  `localFillScale_uniformStencil1D`, `vandermonde1D_mulVec_uniformLaplacianWeights1D`,
  `gram1D_mulVec_uniformLaplacianWeights1D`, `scatteredIndicator_uniformStencil1D`: 3-point 1D
  uniform reduction (`main.tex`, Section 5).
- `uniformStencil2D`, `uniformLaplacianWeights2D`, `vandermonde2D`,
  `localFillScale_uniformStencil2D`, `vandermonde2D_mulVec_uniformLaplacianWeights2D`,
  `gram2D_mulVec_uniformLaplacianWeights2D`, `scatteredIndicator_uniformStencil2D`: 5-point 2D
  uniform reduction (`main.tex`, Section 5).

## Verification

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2603_23074

open scoped Topology Matrix

public section

/-! ### Uniform 1D Smoothness Indicator (Properties P1 and P2) -/

private theorem taylorWithinEval_three_eq {f : ℝ → ℝ} {s : Set ℝ} {x z : ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffAt ℝ 3 f x) (hx : x ∈ s) :
    taylorWithinEval f 3 s x z =
      f x + (z - x) * iteratedDeriv 1 f x +
        ((z - x) ^ 2 / 2) * iteratedDeriv 2 f x +
        ((z - x) ^ 3 / 6) * iteratedDeriv 3 f x := by
  have h0 : iteratedDerivWithin 0 f s x = f x := by simp
  have h1 : iteratedDerivWithin 1 f s x = iteratedDeriv 1 f x :=
    iteratedDerivWithin_eq_iteratedDeriv hs (hf.of_le (by norm_num)) hx
  have h2 : iteratedDerivWithin 2 f s x = iteratedDeriv 2 f x :=
    iteratedDerivWithin_eq_iteratedDeriv hs (hf.of_le (by norm_num)) hx
  have h3 : iteratedDerivWithin 3 f s x = iteratedDeriv 3 f x :=
    iteratedDerivWithin_eq_iteratedDeriv hs hf hx
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, smul_eq_mul, h0,
    Nat.factorial_one, pow_one, h1, Nat.factorial_two, Nat.cast_ofNat, h2, h3]
  have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [hfac3]
  ring

private theorem secondDiff1D_taylor_bound {f : ℝ → ℝ} {x M₄ h : ℝ}
    (hf : ContDiffOn ℝ 4 f (Set.Icc (x - 1) (x + 1)))
    (hM₄ : ∀ t ∈ Set.Icc (x - 1) (x + 1), ‖iteratedDeriv 4 f t‖ ≤ M₄)
    (hh₀ : h ≠ 0) (hh : |h| ≤ 1) :
    ∃ r, f (x + h) - 2 * f x + f (x - h) = h ^ 2 * deriv (deriv f) x + r ∧
      |r| ≤ (M₄ / 12) * h ^ 2 := by
  have hx_mem : x ∈ Set.Icc (x - 1) (x + 1) := by constructor <;> linarith
  have hM₄_nonneg : 0 ≤ M₄ := le_trans (norm_nonneg _) (hM₄ x hx_mem)
  have hh_bounds : -1 ≤ h ∧ h ≤ 1 := abs_le.mp hh
  have hx_plus : x ≠ x + h := by grind
  have hx_minus : x ≠ x - h := by grind
  have hsub_plus : Set.uIcc x (x + h) ⊆ Set.Icc (x - 1) (x + 1) := by
    intro t ⟨ht1, ht2⟩
    have ht_lo : x - 1 ≤ t := by
      rcases le_total x (x + h) with hle | hle
      · have : min x (x + h) = x := min_eq_left hle
        linarith
      · have : min x (x + h) = x + h := min_eq_right hle
        linarith
    have ht_hi : t ≤ x + 1 := by
      rcases le_total x (x + h) with hle | hle
      · have : max x (x + h) = x + h := max_eq_right hle
        linarith
      · have : max x (x + h) = x := max_eq_left hle
        linarith
    exact ⟨ht_lo, ht_hi⟩
  have hsub_minus : Set.uIcc x (x - h) ⊆ Set.Icc (x - 1) (x + 1) := by
    intro t ⟨ht1, ht2⟩
    have ht_lo : x - 1 ≤ t := by
      rcases le_total x (x - h) with hle | hle
      · have : min x (x - h) = x := min_eq_left hle
        linarith
      · have : min x (x - h) = x - h := min_eq_right hle
        linarith
    have ht_hi : t ≤ x + 1 := by
      rcases le_total x (x - h) with hle | hle
      · have : max x (x - h) = x - h := max_eq_right hle
        linarith
      · have : max x (x - h) = x := max_eq_left hle
        linarith
    exact ⟨ht_lo, ht_hi⟩
  obtain ⟨ξ₁, hξ₁_mem, hrem₁⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hx_plus (hf.mono hsub_plus)
  obtain ⟨ξ₂, hξ₂_mem, hrem₂⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hx_minus (hf.mono hsub_minus)
  have hf_at : ContDiffAt ℝ 3 f x :=
    (hf.contDiffAt (Icc_mem_nhds (sub_one_lt x) (lt_add_one x))).of_le (by norm_num)
  have hx_uplus : x ∈ Set.uIcc x (x + h) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hx_uminus : x ∈ Set.uIcc x (x - h) := ⟨min_le_left _ _, le_max_left _ _⟩
  rw [taylorWithinEval_three_eq (uniqueDiffOn_uIcc hx_plus) hf_at hx_uplus] at hrem₁
  rw [taylorWithinEval_three_eq (uniqueDiffOn_uIcc hx_minus) hf_at hx_uminus] at hrem₂
  have hfac4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
  have hd2 : iteratedDeriv 2 f x = deriv (deriv f) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  simp only [add_sub_cancel_left, sub_sub_cancel_left, Nat.reduceAdd, hfac4, hd2] at hrem₁ hrem₂
  refine ⟨(iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂) * h ^ 4 / 24, ?_, ?_⟩
  · have h1 : f (x + h) =
        f x + h * iteratedDeriv 1 f x + h ^ 2 / 2 * deriv (deriv f) x +
          h ^ 3 / 6 * iteratedDeriv 3 f x + iteratedDeriv 4 f ξ₁ * h ^ 4 / 24 := by
      linarith
    have h2 : f (x - h) =
        f x + -h * iteratedDeriv 1 f x + (-h) ^ 2 / 2 * deriv (deriv f) x +
          (-h) ^ 3 / 6 * iteratedDeriv 3 f x + iteratedDeriv 4 f ξ₂ * (-h) ^ 4 / 24 := by
      linarith
    rw [h1, h2]
    ring
  · have hξ₁_icc : ξ₁ ∈ Set.Icc (x - 1) (x + 1) := hsub_plus (Set.Ioo_subset_Icc_self hξ₁_mem)
    have hξ₂_icc : ξ₂ ∈ Set.Icc (x - 1) (x + 1) := hsub_minus (Set.Ioo_subset_Icc_self hξ₂_mem)
    have hb₁ : |iteratedDeriv 4 f ξ₁| ≤ M₄ := by simpa [Real.norm_eq_abs] using hM₄ ξ₁ hξ₁_icc
    have hb₂ : |iteratedDeriv 4 f ξ₂| ≤ M₄ := by simpa [Real.norm_eq_abs] using hM₄ ξ₂ hξ₂_icc
    have hh_sq : h ^ 2 ≤ 1 := by nlinarith
    have hh_four : h ^ 4 ≤ h ^ 2 := by nlinarith [sq_nonneg h]
    have hh_four_nonneg : 0 ≤ h ^ 4 := by nlinarith [sq_nonneg h]
    calc
      |(iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂) * h ^ 4 / 24|
          = |iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂| * (h ^ 4 / 24) := by
              rw [abs_div, abs_mul, abs_of_nonneg hh_four_nonneg,
                abs_of_pos (by norm_num : (0 : ℝ) < 24)]
              ring
      _ ≤ (|iteratedDeriv 4 f ξ₁| + |iteratedDeriv 4 f ξ₂|) * (h ^ 4 / 24) := by
            gcongr
            exact abs_add_le _ _
      _ ≤ (M₄ + M₄) * (h ^ 4 / 24) := by gcongr
      _ = (M₄ / 12) * h ^ 4 := by ring
      _ ≤ (M₄ / 12) * h ^ 2 := by gcongr

/-- **Property P1 in 1D** (`main.tex`, Section 2 & Eq. `\eqref{ud1}`): for a `C^4` function `f`
on `[x - 1, x + 1]` with `|f''(x)| ≤ M₂` and `‖f⁽⁴⁾(t)‖ ≤ M₄`, the uniform 1D smoothness
indicator satisfies `unifIndicator1D f x h ≤ (M₂ + M₄ / 12)^2 * h^4 = O(h^4)` for `|h| ≤ 1`. -/
theorem unifIndicator1D_smooth_order_four {f : ℝ → ℝ} {x M₂ M₄ h : ℝ}
    (hf : ContDiffOn ℝ 4 f (Set.Icc (x - 1) (x + 1)))
    (hM₄ : ∀ t ∈ Set.Icc (x - 1) (x + 1), ‖iteratedDeriv 4 f t‖ ≤ M₄)
    (hM₂ : |deriv (deriv f) x| ≤ M₂) (hh : |h| ≤ 1) :
    unifIndicator1D f x h ≤ (M₂ + M₄ / 12) ^ 2 * h ^ 4 := by
  by_cases hh₀ : h = 0
  · subst hh₀
    simp only [unifIndicator1D_def, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
    ring_nf
    exact le_rfl
  · obtain ⟨r, heq, hr⟩ := secondDiff1D_taylor_bound hf hM₄ hh₀ hh
    have hM₂_nonneg : 0 ≤ M₂ := le_trans (abs_nonneg _) hM₂
    have hx_mem : x ∈ Set.Icc (x - 1) (x + 1) := by constructor <;> linarith
    have hM₄_nonneg : 0 ≤ M₄ := le_trans (norm_nonneg _) (hM₄ x hx_mem)
    have habs : |f (x + h) - 2 * f x + f (x - h)| ≤ (M₂ + M₄ / 12) * h ^ 2 := by
      rw [heq]
      calc
        |h ^ 2 * deriv (deriv f) x + r|
            ≤ |h ^ 2 * deriv (deriv f) x| + |r| := abs_add_le _ _
        _ = h ^ 2 * |deriv (deriv f) x| + |r| := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
        _ ≤ h ^ 2 * M₂ + (M₄ / 12) * h ^ 2 := add_le_add (by gcongr) hr
        _ = (M₂ + M₄ / 12) * h ^ 2 := by ring
    have hsq : |f (x + h) - 2 * f x + f (x - h)| ^ 2 ≤ ((M₂ + M₄ / 12) * h ^ 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [unifIndicator1D_def, ← sq_abs]
    calc
      |f (x + h) - 2 * f x + f (x - h)| ^ 2
          ≤ ((M₂ + M₄ / 12) * h ^ 2) ^ 2 := hsq
      _ = (M₂ + M₄ / 12) ^ 2 * h ^ 4 := by ring

/-- **Property P2 limit in 1D** (`main.tex`, Section 2 & Eq. `\eqref{ud1}`): across a jump
discontinuity at `x₀` with left limit `fNeg(x₀)` and right limit `fPos(x₀)`, the uniform 1D
indicator converges as `h → 0⁺` to `(fPos(x₀) - fNeg(x₀))^2`. -/
theorem unifIndicator1D_jump_tendsto {f fNeg fPos : ℝ → ℝ} {x₀ : ℝ}
    (hf : ∀ t, f t = if t ≤ x₀ then fNeg t else fPos t)
    (hfNeg : ContinuousWithinAt fNeg (Set.Iic x₀) x₀)
    (hfPos : ContinuousWithinAt fPos (Set.Ioi x₀) x₀) :
    Filter.Tendsto (fun h ↦ unifIndicator1D f x₀ h) (𝓝[>] 0) (𝓝 ((fPos x₀ - fNeg x₀) ^ 2)) := by
  have hplus_tendsto :
      Filter.Tendsto (fun h ↦ fPos (x₀ + h)) (𝓝[>] 0) (𝓝 (fPos x₀)) := by
    refine hfPos.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hx : Filter.Tendsto (fun h ↦ x₀ + h) (𝓝[>] 0) (𝓝 (x₀ + 0)) :=
        tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id)
      rwa [add_zero] at hx
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      change x₀ < x₀ + h
      linarith
  have hminus_tendsto :
      Filter.Tendsto (fun h ↦ fNeg (x₀ - h)) (𝓝[>] 0) (𝓝 (fNeg x₀)) := by
    refine hfNeg.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hx : Filter.Tendsto (fun h ↦ x₀ - h) (𝓝[>] 0) (𝓝 (x₀ - 0)) :=
        tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id)
      rwa [sub_zero] at hx
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      change x₀ - h ≤ x₀
      linarith
  have hdiff_tendsto :
      Filter.Tendsto (fun h ↦ fPos (x₀ + h) - 2 * fNeg x₀ + fNeg (x₀ - h))
        (𝓝[>] 0) (𝓝 (fPos x₀ - fNeg x₀)) := by
    have hlim : fPos x₀ - 2 * fNeg x₀ + fNeg x₀ = fPos x₀ - fNeg x₀ := by ring
    rw [← hlim]
    exact (hplus_tendsto.sub tendsto_const_nhds).add hminus_tendsto
  have hcongr :
      (fun h ↦ unifIndicator1D f x₀ h) =ᶠ[𝓝[>] 0]
        fun h ↦ (fPos (x₀ + h) - 2 * fNeg x₀ + fNeg (x₀ - h)) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have h1 : ¬ x₀ + h ≤ x₀ := by linarith
    have h3 : x₀ - h ≤ x₀ := by linarith
    simp [unifIndicator1D_def, hf, h1, h3]
  exact Filter.Tendsto.congr' hcongr.symm (hdiff_tendsto.pow 2)

/-- **Property P2 lower bound in 1D** (`main.tex`, Section 2 & Eq. `\eqref{ud1}`): when the jump
`J = fPos(x₀) - fNeg(x₀)` is nonzero, `unifIndicator1D f x₀ h` is uniformly bounded below by a
strictly positive constant `c₀ > 0` for all sufficiently small `h > 0`. -/
theorem unifIndicator1D_jump_lower_bound {f fNeg fPos : ℝ → ℝ} {x₀ : ℝ}
    (hf : ∀ t, f t = if t ≤ x₀ then fNeg t else fPos t)
    (hfNeg : ContinuousWithinAt fNeg (Set.Iic x₀) x₀)
    (hfPos : ContinuousWithinAt fPos (Set.Ioi x₀) x₀)
    (hJ : fPos x₀ - fNeg x₀ ≠ 0) :
    ∃ c₀ δ, 0 < c₀ ∧ 0 < δ ∧ ∀ h, 0 < h → h < δ → c₀ ≤ unifIndicator1D f x₀ h := by
  have hlim := unifIndicator1D_jump_tendsto hf hfNeg hfPos
  have hJ_pos : 0 < (fPos x₀ - fNeg x₀) ^ 2 := sq_pos_of_ne_zero hJ
  have hev : ∀ᶠ h in 𝓝[>] 0, (fPos x₀ - fNeg x₀) ^ 2 / 2 < unifIndicator1D f x₀ h :=
    hlim.eventually (Ioi_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨(fPos x₀ - fNeg x₀) ^ 2 / 2, δ, by positivity, hδ_pos, fun h hh₀ hhδ ↦ ?_⟩
  have hdist : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh₀]
    exact hhδ
  exact le_of_lt (hδ hdist hh₀)

/-! ### Uniform 2D Smoothness Indicator (Properties P1 and P2) -/

/-- **Property P1 in 2D** (`main.tex`, Section 2 & Eq. `\eqref{ud2}`): for a function `f` whose
coordinate slices at `(x, y)` are `C^4` on `[x - 1, x + 1]` and `[y - 1, y + 1]` with fourth
derivatives bounded by `M₄` and `|∂_x^2 f(x, y) + ∂_y^2 f(x, y)| ≤ M_Δ`, the 5-point stencil
indicator satisfies `unifIndicator2D f (x, y) h ≤ (M_Δ + M₄ / 6)^2 * h^4 = O(h^4)` for `|h| ≤ 1`. -/
theorem unifIndicator2D_smooth_order_four {f : ℝ × ℝ → ℝ} {x y M_Δ M₄ h : ℝ}
    (hfx : ContDiffOn ℝ 4 (fun t ↦ f (t, y)) (Set.Icc (x - 1) (x + 1)))
    (hfy : ContDiffOn ℝ 4 (fun s ↦ f (x, s)) (Set.Icc (y - 1) (y + 1)))
    (hM₄x : ∀ t ∈ Set.Icc (x - 1) (x + 1), ‖iteratedDeriv 4 (fun t ↦ f (t, y)) t‖ ≤ M₄)
    (hM₄y : ∀ s ∈ Set.Icc (y - 1) (y + 1), ‖iteratedDeriv 4 (fun s ↦ f (x, s)) s‖ ≤ M₄)
    (hΔ : |deriv (deriv (fun t ↦ f (t, y))) x + deriv (deriv (fun s ↦ f (x, s))) y| ≤ M_Δ)
    (hh : |h| ≤ 1) :
    unifIndicator2D f (x, y) h ≤ (M_Δ + M₄ / 6) ^ 2 * h ^ 4 := by
  by_cases hh₀ : h = 0
  · subst hh₀
    simp only [unifIndicator2D_def, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
    ring_nf
    exact le_rfl
  · obtain ⟨rx, heqx, hrx⟩ := secondDiff1D_taylor_bound hfx hM₄x hh₀ hh
    obtain ⟨ry, heqy, hry⟩ := secondDiff1D_taylor_bound hfy hM₄y hh₀ hh
    have hsplit :
        f (x + h, y) + f (x - h, y) + f (x, y + h) + f (x, y - h) - 4 * f (x, y) =
          h ^ 2 * (deriv (deriv (fun t ↦ f (t, y))) x +
            deriv (deriv (fun s ↦ f (x, s))) y) + (rx + ry) := by
      linarith
    have habs :
        |f (x + h, y) + f (x - h, y) + f (x, y + h) + f (x, y - h) - 4 * f (x, y)| ≤
          (M_Δ + M₄ / 6) * h ^ 2 := by
      rw [hsplit]
      calc
        |h ^ 2 * (deriv (deriv (fun t ↦ f (t, y))) x +
              deriv (deriv (fun s ↦ f (x, s))) y) + (rx + ry)|
            ≤ |h ^ 2 * (deriv (deriv (fun t ↦ f (t, y))) x +
                deriv (deriv (fun s ↦ f (x, s))) y)| + |rx + ry| := abs_add_le _ _
        _ ≤ h ^ 2 * |deriv (deriv (fun t ↦ f (t, y))) x +
              deriv (deriv (fun s ↦ f (x, s))) y| + (|rx| + |ry|) := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
              exact add_le_add le_rfl (abs_add_le rx ry)
        _ ≤ h ^ 2 * M_Δ + ((M₄ / 12) * h ^ 2 + (M₄ / 12) * h ^ 2) :=
              add_le_add (by gcongr) (add_le_add hrx hry)
        _ = (M_Δ + M₄ / 6) * h ^ 2 := by ring
    have hsq :
        |f (x + h, y) + f (x - h, y) + f (x, y + h) + f (x, y - h) - 4 * f (x, y)| ^ 2 ≤
          ((M_Δ + M₄ / 6) * h ^ 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [unifIndicator2D_def, ← sq_abs]
    calc
      |f (x + h, y) + f (x - h, y) + f (x, y + h) + f (x, y - h) - 4 * f (x, y)| ^ 2
          ≤ ((M_Δ + M₄ / 6) * h ^ 2) ^ 2 := hsq
      _ = (M_Δ + M₄ / 6) ^ 2 * h ^ 4 := by ring

/-- **Property P2 limit in 2D** (`main.tex`, Section 2 & Eq. `\eqref{ud2}`): across a jump
discontinuity along the line `p.1 = x₀` with jump `J = fPos(x₀, y) - fNeg(x₀, y)`, the uniform 2D
5-point indicator at `(x₀, y)` converges as `h → 0⁺` to `J^2`. -/
theorem unifIndicator2D_jump_tendsto {f fNeg fPos : ℝ × ℝ → ℝ} {x₀ y : ℝ}
    (hf : ∀ p : ℝ × ℝ, f p = if p.1 ≤ x₀ then fNeg p else fPos p)
    (hfNeg : ContinuousWithinAt fNeg {p : ℝ × ℝ | p.1 ≤ x₀} (x₀, y))
    (hfPos : ContinuousWithinAt fPos {p : ℝ × ℝ | x₀ < p.1} (x₀, y)) :
    Filter.Tendsto (fun h ↦ unifIndicator2D f (x₀, y) h) (𝓝[>] 0)
      (𝓝 ((fPos (x₀, y) - fNeg (x₀, y)) ^ 2)) := by
  have h1_tendsto :
      Filter.Tendsto (fun h ↦ fPos (x₀ + h, y)) (𝓝[>] 0) (𝓝 (fPos (x₀, y))) := by
    refine hfPos.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hx : Filter.Tendsto (fun h ↦ x₀ + h) (𝓝[>] 0) (𝓝 (x₀ + 0)) :=
        tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id)
      rw [add_zero] at hx
      exact hx.prodMk_nhds tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      linarith
  have h2_tendsto :
      Filter.Tendsto (fun h ↦ fNeg (x₀ - h, y)) (𝓝[>] 0) (𝓝 (fNeg (x₀, y))) := by
    refine hfNeg.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hx : Filter.Tendsto (fun h ↦ x₀ - h) (𝓝[>] 0) (𝓝 (x₀ - 0)) :=
        tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id)
      rw [sub_zero] at hx
      exact hx.prodMk_nhds tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      linarith
  have h3_tendsto :
      Filter.Tendsto (fun h ↦ fNeg (x₀, y + h)) (𝓝[>] 0) (𝓝 (fNeg (x₀, y))) := by
    refine hfNeg.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hy : Filter.Tendsto (fun h ↦ y + h) (𝓝[>] 0) (𝓝 (y + 0)) :=
        tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id)
      rw [add_zero] at hy
      exact tendsto_const_nhds.prodMk_nhds hy
    · filter_upwards [self_mem_nhdsWithin] with h _
      exact le_rfl
  have h4_tendsto :
      Filter.Tendsto (fun h ↦ fNeg (x₀, y - h)) (𝓝[>] 0) (𝓝 (fNeg (x₀, y))) := by
    refine hfNeg.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hy : Filter.Tendsto (fun h ↦ y - h) (𝓝[>] 0) (𝓝 (y - 0)) :=
        tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id)
      rw [sub_zero] at hy
      exact tendsto_const_nhds.prodMk_nhds hy
    · filter_upwards [self_mem_nhdsWithin] with h _
      exact le_rfl
  have hdiff_tendsto :
      Filter.Tendsto
        (fun h ↦ fPos (x₀ + h, y) + fNeg (x₀ - h, y) + fNeg (x₀, y + h) + fNeg (x₀, y - h) -
          4 * fNeg (x₀, y))
        (𝓝[>] 0) (𝓝 (fPos (x₀, y) - fNeg (x₀, y))) := by
    have hlim :
        fPos (x₀, y) + fNeg (x₀, y) + fNeg (x₀, y) + fNeg (x₀, y) - 4 * fNeg (x₀, y) =
          fPos (x₀, y) - fNeg (x₀, y) := by ring
    rw [← hlim]
    exact (((h1_tendsto.add h2_tendsto).add h3_tendsto).add h4_tendsto).sub tendsto_const_nhds
  have hcongr :
      (fun h ↦ unifIndicator2D f (x₀, y) h) =ᶠ[𝓝[>] 0]
        fun h ↦ (fPos (x₀ + h, y) + fNeg (x₀ - h, y) + fNeg (x₀, y + h) + fNeg (x₀, y - h) -
          4 * fNeg (x₀, y)) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have h1 : ¬ x₀ + h ≤ x₀ := by linarith
    have h2 : x₀ - h ≤ x₀ := by linarith
    simp [unifIndicator2D_def, hf, h1, h2]
  exact Filter.Tendsto.congr' hcongr.symm (hdiff_tendsto.pow 2)

/-- **Property P2 lower bound in 2D** (`main.tex`, Section 2 & Eq. `\eqref{ud2}`): when the jump
`J = fPos(x₀, y) - fNeg(x₀, y)` across `p.1 = x₀` is nonzero, `unifIndicator2D f (x₀, y) h` is
uniformly bounded below by a strictly positive constant `c₀ > 0` for all small `h > 0`. -/
theorem unifIndicator2D_jump_lower_bound {f fNeg fPos : ℝ × ℝ → ℝ} {x₀ y : ℝ}
    (hf : ∀ p : ℝ × ℝ, f p = if p.1 ≤ x₀ then fNeg p else fPos p)
    (hfNeg : ContinuousWithinAt fNeg {p : ℝ × ℝ | p.1 ≤ x₀} (x₀, y))
    (hfPos : ContinuousWithinAt fPos {p : ℝ × ℝ | x₀ < p.1} (x₀, y))
    (hJ : fPos (x₀, y) - fNeg (x₀, y) ≠ 0) :
    ∃ c₀ δ, 0 < c₀ ∧ 0 < δ ∧ ∀ h, 0 < h → h < δ → c₀ ≤ unifIndicator2D f (x₀, y) h := by
  have hlim := unifIndicator2D_jump_tendsto hf hfNeg hfPos
  have hJ_pos : 0 < (fPos (x₀, y) - fNeg (x₀, y)) ^ 2 := sq_pos_of_ne_zero hJ
  have hev : ∀ᶠ h in 𝓝[>] 0, (fPos (x₀, y) - fNeg (x₀, y)) ^ 2 / 2 < unifIndicator2D f (x₀, y) h :=
    hlim.eventually (Ioi_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨(fPos (x₀, y) - fNeg (x₀, y)) ^ 2 / 2, δ, by positivity, hδ_pos, fun h hh₀ hhδ ↦ ?_⟩
  have hdist : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh₀]
    exact hhδ
  exact le_of_lt (hδ hdist hh₀)

/-! ### Scattered Polynomial-Reproducing Weights, Normal Equations, and Tikhonov Regularization -/

private theorem isUnit_mulVec_eq_iff {K : Type*} [Fintype K] [DecidableEq K]
    {A : Matrix K K ℝ} (hA : IsUnit A) (w y : K → ℝ) :
    A *ᵥ w = y ↔ w = A⁻¹ *ᵥ y := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  · subst h
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

/-- **Normal equations for scattered Laplacian weights** (`main.tex`, Section 5): if the
polynomial evaluation matrix `V` has injective `mulVec` (equivalently full column rank), then
`Vᵀ * V` is symmetric positive definite, invertible, and `(Vᵀ * V) *ᵥ w = Vᵀ *ᵥ b` holds if and
only if `w = (Vᵀ * V)⁻¹ *ᵥ (Vᵀ *ᵥ b)`. -/
theorem gramMatrix_posDef_of_injective {M K : Type*} [Fintype M] [Fintype K] [DecidableEq K]
    (V : Matrix M K ℝ) (hV : Function.Injective V.mulVec) :
    (Vᵀ * V).PosDef ∧ IsUnit (Vᵀ * V) ∧
      ∀ w b, (Vᵀ * V) *ᵥ w = Vᵀ *ᵥ b ↔ w = (Vᵀ * V)⁻¹ *ᵥ (Vᵀ *ᵥ b) := by
  have hpos : (Vᵀ * V).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self V hV
  have hunit : IsUnit (Vᵀ * V) := hpos.isUnit
  exact ⟨hpos, hunit, fun w b ↦ isUnit_mulVec_eq_iff hunit w (Vᵀ *ᵥ b)⟩

/-- **Tikhonov-regularized normal equations** (`main.tex`, Section 5): for any polynomial
evaluation matrix `V` and any regularization parameter `lam > 0`, `Vᵀ * V + lam • I` is strictly
positive definite and invertible, and `(Vᵀ * V + lam • I) *ᵥ w = Vᵀ *ᵥ b` holds if and only if
`w = (Vᵀ * V + lam • I)⁻¹ *ᵥ (Vᵀ *ᵥ b)`. -/
theorem tikhonovMatrix_posDef {M K : Type*} [Fintype M] [Fintype K] [DecidableEq K]
    (V : Matrix M K ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (Vᵀ * V + lam • (1 : Matrix K K ℝ)).PosDef ∧
      IsUnit (Vᵀ * V + lam • (1 : Matrix K K ℝ)) ∧
      ∀ w b, (Vᵀ * V + lam • (1 : Matrix K K ℝ)) *ᵥ w = Vᵀ *ᵥ b ↔
        w = (Vᵀ * V + lam • (1 : Matrix K K ℝ))⁻¹ *ᵥ (Vᵀ *ᵥ b) := by
  have hsemi : (Vᵀ * V).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self V
  have hreg : (lam • (1 : Matrix K K ℝ)).PosDef :=
    (Matrix.PosDef.one (n := K) (R := ℝ)).smul hlam
  have hpos : (Vᵀ * V + lam • (1 : Matrix K K ℝ)).PosDef :=
    Matrix.PosDef.posSemidef_add hsemi hreg
  have hunit : IsUnit (Vᵀ * V + lam • (1 : Matrix K K ℝ)) := hpos.isUnit
  exact ⟨hpos, hunit, fun w b ↦ isUnit_mulVec_eq_iff hunit w (Vᵀ *ᵥ b)⟩

/-- **Exact Laplacian reproduction on polynomial spaces** (`main.tex`, Section 5): if weights `w`
satisfy the moment system `V *ᵥ w = b` with `V_{l,j} = p_l(x_j)` and `b_l = Δ p_l(x_0)`, then
`∑ j, w_j q(x_j) = Δ q(x_0)` for every linear combination `q = ∑ l, c_l p_l`. -/
theorem polynomial_reproduction_of_moment_eq {E M K : Type*} [Fintype M] [Fintype K]
    (stencil : K → E) (p : M → E → ℝ) (lapP : M → ℝ) (V : Matrix M K ℝ) (w : K → ℝ) (b : M → ℝ)
    (hV : ∀ l j, V l j = p l (stencil j)) (hb : ∀ l, b l = lapP l) (hw : V *ᵥ w = b)
    (c : M → ℝ) :
    ∑ j : K, w j * (∑ l : M, c l * p l (stencil j)) = ∑ l : M, c l * lapP l := by
  calc
    ∑ j : K, w j * (∑ l : M, c l * p l (stencil j))
        = ∑ j : K, ∑ l : M, c l * (V l j * w j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hV l j]
            ring
    _ = ∑ l : M, c l * (∑ j : K, V l j * w j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ l : M, c l * ((V *ᵥ w) l) := rfl
    _ = ∑ l : M, c l * lapP l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hw, hb l]

/-! ### Exact Equivalence on 3-Point 1D and 5-Point 2D Uniform Stencils -/

/-- Centered 3-point uniform 1D stencil `[x - h, x, x + h]` (`main.tex`, Section 5). -/
@[expose] def uniformStencil1D (x h : ℝ) : Fin 3 → ℝ :=
  ![x - h, x, x + h]

theorem uniformStencil1D_def (x h : ℝ) :
    uniformStencil1D x h = ![x - h, x, x + h] :=
  rfl

private theorem uniformStencil1D_zero (x h : ℝ) : uniformStencil1D x h 0 = x - h := rfl
private theorem uniformStencil1D_one (x h : ℝ) : uniformStencil1D x h 1 = x := rfl
private theorem uniformStencil1D_two (x h : ℝ) : uniformStencil1D x h 2 = x + h := rfl

/-- Second-derivative stencil weights `[1/h^2, -2/h^2, 1/h^2]` on a 3-point uniform 1D grid
(`main.tex`, Section 5). -/
@[expose] noncomputable def uniformLaplacianWeights1D (h : ℝ) : Fin 3 → ℝ :=
  ![1 / h ^ 2, -2 / h ^ 2, 1 / h ^ 2]

theorem uniformLaplacianWeights1D_def (h : ℝ) :
    uniformLaplacianWeights1D h = ![1 / h ^ 2, -2 / h ^ 2, 1 / h ^ 2] :=
  rfl

private theorem uniformLaplacianWeights1D_zero (h : ℝ) :
    uniformLaplacianWeights1D h 0 = 1 / h ^ 2 := rfl
private theorem uniformLaplacianWeights1D_one (h : ℝ) :
    uniformLaplacianWeights1D h 1 = -2 / h ^ 2 := rfl
private theorem uniformLaplacianWeights1D_two (h : ℝ) :
    uniformLaplacianWeights1D h 2 = 1 / h ^ 2 := rfl

/-- Univariate quadratic monomial Vandermonde matrix `V_{l,j} = p_l(stencil_j)` (`main.tex`,
Section 5). -/
@[expose] def vandermonde1D (x₀ : ℝ) (stencil : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun l j ↦ monomialBasis1D x₀ (stencil j) l

theorem vandermonde1D_def (x₀ : ℝ) (stencil : Fin 3 → ℝ) :
    vandermonde1D x₀ stencil = Matrix.of fun l j ↦ monomialBasis1D x₀ (stencil j) l :=
  rfl

@[simp]
theorem vandermonde1D_apply (x₀ : ℝ) (stencil : Fin 3 → ℝ) (l j : Fin 3) :
    vandermonde1D x₀ stencil l j = monomialBasis1D x₀ (stencil j) l :=
  rfl

/-- For a 3-point uniform 1D stencil `[x - h, x, x + h]` with `h > 0`, the local fill-scale
equals `h` (`main.tex`, Section 5). -/
theorem localFillScale_uniformStencil1D {x h : ℝ} (hh : 0 < h) :
    localFillScale 3 x (uniformStencil1D x h) = h := by
  rw [localFillScale_def, Fin.sum_univ_three, uniformStencil1D_zero, uniformStencil1D_one,
    uniformStencil1D_two]
  simp only [sub_sub_cancel_left, sub_self, add_sub_cancel_left, Real.norm_eq_abs, abs_neg,
    abs_zero, abs_of_pos hh]
  norm_num
  ring

private theorem monomialBasis1D_zero (x₀ x : ℝ) : monomialBasis1D x₀ x ⟨0, by omega⟩ = 1 := rfl
private theorem monomialBasis1D_one (x₀ x : ℝ) : monomialBasis1D x₀ x ⟨1, by omega⟩ = x - x₀ := rfl
private theorem monomialBasis1D_two (x₀ x : ℝ) :
    monomialBasis1D x₀ x ⟨2, by omega⟩ = (x - x₀) ^ 2 := rfl

private theorem laplacianRhs1D_zero : laplacianRhs1D ⟨0, by omega⟩ = 0 := rfl
private theorem laplacianRhs1D_one : laplacianRhs1D ⟨1, by omega⟩ = 0 := rfl
private theorem laplacianRhs1D_two : laplacianRhs1D ⟨2, by omega⟩ = 2 := rfl

/-- The uniform 1D weights `[1/h^2, -2/h^2, 1/h^2]` satisfy the quadratic moment system
`V *ᵥ w = (0, 0, 2)ᵀ` (`main.tex`, Section 5). -/
theorem vandermonde1D_mulVec_uniformLaplacianWeights1D {x h : ℝ} (hh : h ≠ 0) :
    vandermonde1D x (uniformStencil1D x h) *ᵥ uniformLaplacianWeights1D h = laplacianRhs1D := by
  ext l
  fin_cases l <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, vandermonde1D_apply,
        uniformStencil1D_zero, uniformStencil1D_one, uniformStencil1D_two,
        uniformLaplacianWeights1D_zero, uniformLaplacianWeights1D_one,
        uniformLaplacianWeights1D_two, monomialBasis1D_zero, monomialBasis1D_one,
        monomialBasis1D_two, laplacianRhs1D_zero, laplacianRhs1D_one, laplacianRhs1D_two,
        sub_sub_cancel_left, sub_self, add_sub_cancel_left]
      field_simp [hh]
      ring

/-- The uniform 1D weights `[1/h^2, -2/h^2, 1/h^2]` solve the normal equations
`(Vᵀ * V) *ᵥ w = Vᵀ *ᵥ (0, 0, 2)ᵀ` (`main.tex`, Section 5). -/
theorem gram1D_mulVec_uniformLaplacianWeights1D {x h : ℝ} (hh : h ≠ 0) :
    ((vandermonde1D x (uniformStencil1D x h))ᵀ * vandermonde1D x (uniformStencil1D x h)) *ᵥ
      uniformLaplacianWeights1D h =
      (vandermonde1D x (uniformStencil1D x h))ᵀ *ᵥ laplacianRhs1D := by
  rw [← Matrix.mulVec_mulVec, vandermonde1D_mulVec_uniformLaplacianWeights1D hh]

/-- On a 3-point uniform 1D grid with `h > 0`, the scattered smoothness indicator reproduces
the uniform undivided second-difference indicator `unifIndicator1D f x h` (`main.tex`,
Section 5, Eq. `\eqref{ud1}`). -/
theorem scatteredIndicator_uniformStencil1D {x h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) :
    scatteredIndicator 3 x (uniformStencil1D x h) (uniformLaplacianWeights1D h) f =
      unifIndicator1D f x h := by
  have hh₀ : h ≠ 0 := ne_of_gt hh
  rw [scatteredIndicator_def, localFillScale_uniformStencil1D hh, unifIndicator1D_def,
    Fin.sum_univ_three, uniformStencil1D_zero, uniformStencil1D_one, uniformStencil1D_two,
    uniformLaplacianWeights1D_zero, uniformLaplacianWeights1D_one, uniformLaplacianWeights1D_two]
  field_simp [hh₀]
  ring

/-- Centered 5-point uniform 2D stencil `[(x, y), (x + h, y), (x - h, y), (x, y + h), (x, y - h)]`
in `EuclideanSpace ℝ (Fin 2)` (`main.tex`, Section 5). -/
@[expose] noncomputable def uniformStencil2D (x y h : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[x, y], !₂[x + h, y], !₂[x - h, y], !₂[x, y + h], !₂[x, y - h]]

theorem uniformStencil2D_def (x y h : ℝ) :
    uniformStencil2D x y h =
      ![!₂[x, y], !₂[x + h, y], !₂[x - h, y], !₂[x, y + h], !₂[x, y - h]] :=
  rfl

private theorem uniformStencil2D_zero (x y h : ℝ) : uniformStencil2D x y h 0 = !₂[x, y] := rfl
private theorem uniformStencil2D_one (x y h : ℝ) : uniformStencil2D x y h 1 = !₂[x + h, y] := rfl
private theorem uniformStencil2D_two (x y h : ℝ) : uniformStencil2D x y h 2 = !₂[x - h, y] := rfl
private theorem uniformStencil2D_three (x y h : ℝ) : uniformStencil2D x y h 3 = !₂[x, y + h] := rfl
private theorem uniformStencil2D_four (x y h : ℝ) : uniformStencil2D x y h 4 = !₂[x, y - h] := rfl

/-- Five-point Laplacian weights `[-4/h^2, 1/h^2, 1/h^2, 1/h^2, 1/h^2]` on a uniform 2D grid
(`main.tex`, Section 5). -/
@[expose] noncomputable def uniformLaplacianWeights2D (h : ℝ) : Fin 5 → ℝ :=
  ![-4 / h ^ 2, 1 / h ^ 2, 1 / h ^ 2, 1 / h ^ 2, 1 / h ^ 2]

theorem uniformLaplacianWeights2D_def (h : ℝ) :
    uniformLaplacianWeights2D h = ![-4 / h ^ 2, 1 / h ^ 2, 1 / h ^ 2, 1 / h ^ 2, 1 / h ^ 2] :=
  rfl

private theorem uniformLaplacianWeights2D_zero (h : ℝ) :
    uniformLaplacianWeights2D h 0 = -4 / h ^ 2 := rfl
private theorem uniformLaplacianWeights2D_one (h : ℝ) :
    uniformLaplacianWeights2D h 1 = 1 / h ^ 2 := rfl
private theorem uniformLaplacianWeights2D_two (h : ℝ) :
    uniformLaplacianWeights2D h 2 = 1 / h ^ 2 := rfl
private theorem uniformLaplacianWeights2D_three (h : ℝ) :
    uniformLaplacianWeights2D h 3 = 1 / h ^ 2 := rfl
private theorem uniformLaplacianWeights2D_four (h : ℝ) :
    uniformLaplacianWeights2D h 4 = 1 / h ^ 2 := rfl

/-- Bivariate quadratic monomial Vandermonde matrix `V_{l,j} = p_l(stencil_j)` (`main.tex`,
Section 5). -/
@[expose] def vandermonde2D (p₀ : ℝ × ℝ) (stencil : Fin 5 → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 6) (Fin 5) ℝ :=
  Matrix.of fun l j ↦ monomialBasis2D p₀ (stencil j 0, stencil j 1) l

theorem vandermonde2D_def (p₀ : ℝ × ℝ) (stencil : Fin 5 → EuclideanSpace ℝ (Fin 2)) :
    vandermonde2D p₀ stencil =
      Matrix.of fun l j ↦ monomialBasis2D p₀ (stencil j 0, stencil j 1) l :=
  rfl

@[simp]
theorem vandermonde2D_apply (p₀ : ℝ × ℝ) (stencil : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (l : Fin 6) (j : Fin 5) :
    vandermonde2D p₀ stencil l j = monomialBasis2D p₀ (stencil j 0, stencil j 1) l :=
  rfl

private theorem norm_euclidean2_eq_of_sq {a b r : ℝ} (hr : 0 ≤ r) (hsq : a ^ 2 + b ^ 2 = r ^ 2) :
    ‖!₂[a, b]‖ = r := by
  have hnorm_sq : ‖!₂[a, b]‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  exact (sq_eq_sq₀ (norm_nonneg _) hr).mp hnorm_sq

/-- For a 5-point uniform 2D stencil with `h > 0`, the Euclidean local fill-scale equals `h`
(`main.tex`, Section 5). -/
theorem localFillScale_uniformStencil2D {x y h : ℝ} (hh : 0 < h) :
    localFillScale 5 !₂[x, y] (uniformStencil2D x y h) = h := by
  rw [localFillScale_def, Fin.sum_univ_five, uniformStencil2D_zero, uniformStencil2D_one,
    uniformStencil2D_two, uniformStencil2D_three, uniformStencil2D_four, sub_self, norm_zero]
  have hd1 : !₂[x + h, y] - !₂[x, y] = !₂[h, 0] := by
    ext i
    fin_cases i <;> simp
  have hd2 : !₂[x - h, y] - !₂[x, y] = !₂[-h, 0] := by
    ext i
    fin_cases i <;> simp
  have hd3 : !₂[x, y + h] - !₂[x, y] = !₂[0, h] := by
    ext i
    fin_cases i <;> simp
  have hd4 : !₂[x, y - h] - !₂[x, y] = !₂[0, -h] := by
    ext i
    fin_cases i <;> simp
  rw [hd1, hd2, hd3, hd4,
    norm_euclidean2_eq_of_sq hh.le (by ring),
    norm_euclidean2_eq_of_sq hh.le (by ring),
    norm_euclidean2_eq_of_sq hh.le (by ring),
    norm_euclidean2_eq_of_sq hh.le (by ring)]
  norm_num
  ring

private theorem monomialBasis2D_zero (p₀ p : ℝ × ℝ) :
    monomialBasis2D p₀ p ⟨0, by omega⟩ = 1 := rfl
private theorem monomialBasis2D_one (p₀ p : ℝ × ℝ) :
    monomialBasis2D p₀ p ⟨1, by omega⟩ = p.1 - p₀.1 := rfl
private theorem monomialBasis2D_two (p₀ p : ℝ × ℝ) :
    monomialBasis2D p₀ p ⟨2, by omega⟩ = p.2 - p₀.2 := rfl
private theorem monomialBasis2D_three (p₀ p : ℝ × ℝ) :
    monomialBasis2D p₀ p ⟨3, by omega⟩ = (p.1 - p₀.1) ^ 2 := rfl
private theorem monomialBasis2D_four (p₀ p : ℝ × ℝ) :
    monomialBasis2D p₀ p ⟨4, by omega⟩ = (p.1 - p₀.1) * (p.2 - p₀.2) := rfl
private theorem monomialBasis2D_five (p₀ p : ℝ × ℝ) :
    monomialBasis2D p₀ p ⟨5, by omega⟩ = (p.2 - p₀.2) ^ 2 := rfl

private theorem laplacianRhs2D_zero : laplacianRhs2D ⟨0, by omega⟩ = 0 := rfl
private theorem laplacianRhs2D_one : laplacianRhs2D ⟨1, by omega⟩ = 0 := rfl
private theorem laplacianRhs2D_two : laplacianRhs2D ⟨2, by omega⟩ = 0 := rfl
private theorem laplacianRhs2D_three : laplacianRhs2D ⟨3, by omega⟩ = 2 := rfl
private theorem laplacianRhs2D_four : laplacianRhs2D ⟨4, by omega⟩ = 0 := rfl
private theorem laplacianRhs2D_five : laplacianRhs2D ⟨5, by omega⟩ = 2 := rfl

/-- The 5-point uniform 2D weights `[-4/h^2, 1/h^2, 1/h^2, 1/h^2, 1/h^2]` satisfy the bivariate
quadratic moment system `V *ᵥ w = (0, 0, 0, 2, 0, 2)ᵀ` (`main.tex`, Section 5). -/
theorem vandermonde2D_mulVec_uniformLaplacianWeights2D {x y h : ℝ} (hh : h ≠ 0) :
    vandermonde2D (x, y) (uniformStencil2D x y h) *ᵥ uniformLaplacianWeights2D h =
      laplacianRhs2D := by
  ext l
  fin_cases l <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, vandermonde2D_apply,
        uniformStencil2D_zero, uniformStencil2D_one, uniformStencil2D_two,
        uniformStencil2D_three, uniformStencil2D_four, uniformLaplacianWeights2D_zero,
        uniformLaplacianWeights2D_one, uniformLaplacianWeights2D_two,
        uniformLaplacianWeights2D_three, uniformLaplacianWeights2D_four,
        monomialBasis2D_zero, monomialBasis2D_one, monomialBasis2D_two,
        monomialBasis2D_three, monomialBasis2D_four, monomialBasis2D_five,
        laplacianRhs2D_zero, laplacianRhs2D_one, laplacianRhs2D_two,
        laplacianRhs2D_three, laplacianRhs2D_four, laplacianRhs2D_five,
        Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, sub_self,
        add_sub_cancel_left, sub_sub_cancel_left]
      field_simp [hh]
      ring

/-- The 5-point uniform 2D weights solve the normal equations
`(Vᵀ * V) *ᵥ w = Vᵀ *ᵥ (0, 0, 0, 2, 0, 2)ᵀ` (`main.tex`, Section 5). -/
theorem gram2D_mulVec_uniformLaplacianWeights2D {x y h : ℝ} (hh : h ≠ 0) :
    ((vandermonde2D (x, y) (uniformStencil2D x y h))ᵀ *
        vandermonde2D (x, y) (uniformStencil2D x y h)) *ᵥ
      uniformLaplacianWeights2D h =
      (vandermonde2D (x, y) (uniformStencil2D x y h))ᵀ *ᵥ laplacianRhs2D := by
  rw [← Matrix.mulVec_mulVec, vandermonde2D_mulVec_uniformLaplacianWeights2D hh]

/-- On a 5-point uniform 2D grid with `h > 0`, the scattered smoothness indicator reproduces
the uniform 5-point Laplacian indicator `unifIndicator2D f (x, y) h` (`main.tex`, Section 5,
Eq. `\eqref{ud2}`). -/
theorem scatteredIndicator_uniformStencil2D {x y h : ℝ} (hh : 0 < h) (f : ℝ × ℝ → ℝ) :
    scatteredIndicator 5 !₂[x, y] (uniformStencil2D x y h) (uniformLaplacianWeights2D h)
        (fun q ↦ f (q 0, q 1)) =
      unifIndicator2D f (x, y) h := by
  have hh₀ : h ≠ 0 := ne_of_gt hh
  rw [scatteredIndicator_def, localFillScale_uniformStencil2D hh, unifIndicator2D_def,
    Fin.sum_univ_five, uniformStencil2D_zero, uniformStencil2D_one, uniformStencil2D_two,
    uniformStencil2D_three, uniformStencil2D_four, uniformLaplacianWeights2D_zero,
    uniformLaplacianWeights2D_one, uniformLaplacianWeights2D_two, uniformLaplacianWeights2D_three,
    uniformLaplacianWeights2D_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hh₀]
  ring

end

end Papers.arxiv_2603_23074
