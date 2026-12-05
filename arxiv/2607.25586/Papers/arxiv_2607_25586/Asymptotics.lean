module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Wang, Leonardo Cianfanelli, Giacomo
   Como, Wenjun Mei, "A Minimal Dynamical Model for Incubation-Outbreak Transitions in Social
   Norm Diffusion", arXiv:2607.25586 (v1), https://arxiv.org/abs/2607.25586v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25586.LevelSets
public import Papers.arxiv_2607_25586.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Incubation-Outbreak Social Norm Diffusion Model: Global Asymptotic Behavior

Formalization of the global asymptotic convergence analysis and basin of attraction
characterization for the time-rescaled two-dimensional social norm diffusion model
(`arXiv:2607.25586v1`), proved under standard Lean axioms:

1. **Horizontal monotonicity and boundary limits of the invariant**: horizontal derivative of
   `x ↦ invariantH β γ x 0` on `(-∞, 1)`, strict monotonicity below or at threshold (`β ≤ γ`),
   boundary limits as `x → 1⁻` (diverging to `+∞` when `β < γ` or `1 ≤ β`, and tending to `0`
   with strictly negative values on `(-∞, 1)` when `β = γ < 1`), unimodality above threshold
   (`γ < β`) around `γ / β`, and convexity bounds on `levelCurve β γ 0`.
2. **Below- and at-threshold convergence (`β ≤ γ`)**: every trajectory in `stateSet` with
   `p₀.1 < 1` and `β < γ ∨ 1 ≤ β ∨ invariantH β γ p₀.1 p₀.2 < 0` converges to the unique
   zero-advocacy equilibrium `(xStar, 0)` on its level curve; in the boundary case `β = γ < 1`
   with `p₀.1 < 1` and `0 ≤ invariantH γ γ p₀.1 p₀.2`, no `(xStar, 0)` with `xStar ∈ [0, 1)`
   shares the invariant value and the trajectory converges to `(1, 0)`; trajectories starting on
   `x₀ = 1` converge to `(1, 0)`.
3. **Above-threshold basin `basinAs` and dichotomy (`γ < β`)**: forward invariance of `basinAs β γ`
   and `stateSet \ basinAs β γ`, convergence of every trajectory in `basinAs β γ` to `(xStar, 0)`
   (with `xStar = p₀.1` when `p₀.2 = 0`, and `xStar ∈ (p₀.1, γ / β]` the smallest level-set root
   when `0 < p₀.2`), and global convergence of every trajectory in `stateSet \ basinAs β γ` to
   the endemic equilibrium `(1, 1 - γ / β)`.
4. **Global forward ODE solution formulations**: corresponding convergence theorems for arbitrary
   `ODE.IsGlobalForwardODESol` trajectories in `stateSet`.

## Main declarations

* `hasDerivAt_invariantH_fst_zero`, `strictMonoOn_invariantH_zero_of_le`,
  `tendsto_invariantH_zero_atTop_one_of_lt_or_one_le`,
  `tendsto_invariantH_zero_nhds_zero_of_eq_lt_one`, `invariantH_zero_neg_of_eq_lt_one`: horizontal
  calculus and boundary limits of `x ↦ invariantH β γ x 0` for `β ≤ γ`.
* `strictMonoOn_invariantH_zero_left`, `strictAntiOn_invariantH_zero_right`,
  `invariantH_zero_le_at_div`, `invariantH_zero_lt_at_div`, `levelCurve_zero_at_div`,
  `levelCurve_zero_pos_of_ne`, `levelCurve_zero_nonneg`, `levelCurve_zero_lt_sub`: unimodality of
  `x ↦ invariantH β γ x 0` and geometry of `levelCurve β γ 0` for `γ < β`.
* `tendsto_below_threshold_unique`, `not_exists_invariantH_zero_eq_at_threshold_ge_zero`,
  `tendsto_at_threshold_lt_one_ge_zero`, `tendsto_below_threshold_one`: global asymptotic
  convergence below and at threshold (`β ≤ γ`), including the `β = γ < 1` boundary case.
* `basinAs`, `basinAs_def`, `mem_basinAs_iff`, `basinAs_subset_stateSet`, `sol_mem_basinAs`,
  `sol_mem_compl_basinAs`: subcritical attracting basin `A_s` and positive invariance of both
  `basinAs` and `stateSet \ basinAs`.
* `tendsto_above_threshold_basinAs_eq_zero`, `tendsto_above_threshold_basinAs_pos`,
  `tendsto_above_threshold_basinAs`, `tendsto_above_threshold_compl_basinAs`: dichotomy of global
  convergence above threshold (`γ < β`).
* `isGlobalForwardODESol_tendsto_below_threshold`,
  `isGlobalForwardODESol_tendsto_at_threshold_ge_zero`,
  `isGlobalForwardODESol_tendsto_above_threshold_basinAs`,
  `isGlobalForwardODESol_tendsto_above_threshold_compl_basinAs`: global forward ODE versions.

## Source correspondence

* Source: `draft_R2.tex` (`arXiv:2607.25586v1`).
* Section 5.1:
  - Below/at-threshold convergence (`\eqref{eq:as_below}`, `\eqref{eq:as_below2}`):
    `tendsto_below_threshold_unique`, `tendsto_at_threshold_lt_one_ge_zero`,
    `tendsto_below_threshold_one`, `isGlobalForwardODESol_tendsto_below_threshold`.
  - Attracting set $A_s$: `basinAs`, `basinAs_def`, `mem_basinAs_iff`, `sol_mem_basinAs`,
    `sol_mem_compl_basinAs`.
  - Above-threshold convergence dichotomy: `tendsto_above_threshold_basinAs_eq_zero`,
    `tendsto_above_threshold_basinAs_pos`, `tendsto_above_threshold_basinAs`,
    `tendsto_above_threshold_compl_basinAs`,
    `isGlobalForwardODESol_tendsto_above_threshold_basinAs`,
    `isGlobalForwardODESol_tendsto_above_threshold_compl_basinAs`.

## Formalization Notes

* In `draft_R2.tex` (`arXiv:2607.25586v1`), Section 5.1, the first proposition of Section 5.1
  asserts that when $\beta \le \gamma$ and $x_0 < 1$, $(x(t), y(t)) \to (x^*, 0)$ where
  $(x^*, 0) \in A$ is the unique point in $A$ satisfying $H_\beta(x_0, y_0) = H_\beta(x^*, 0)$.
  When $\beta = \gamma < 1$, $H_\gamma(x, 0) = -(\gamma / (1 - \gamma)) (1 - x)^{1 - \gamma} < 0$
  for all $x \in [0, 1)$ and $H_\gamma(x, 0) \to 0$ as $x \to 1^-$ (while $H_\gamma(1, 0)$ is
  undefined, as noted in Remark `\ref{remark:H}`). Consequently, for any initial state
  $(x_0, y_0) \in A$ with $x_0 < 1$ and $H_\gamma(x_0, y_0) \ge 0$ (for example,
  $(\beta, \gamma) = (1 / 2, 1 / 2)$ and $(x_0, y_0) = (3 / 4, 3 / 4) \in A$, where
  $H_{1/2}(3 / 4, 3 / 4) = 1 > 0$), no point $(x^*, 0) \in A$ with $x^* < 1$ satisfies
  $H_\gamma(x^*, 0) = H_\gamma(x_0, y_0)$, and the trajectory converges to $(1, 0)$. The regular
  case ($\beta < \gamma \lor 1 \le \beta \lor H_\beta(x_0, y_0) < 0$) and this boundary case
  ($\beta = \gamma < 1 \land 0 \le H_\gamma(x_0, y_0)$) are formalized in
  `tendsto_below_threshold_unique`, `not_exists_invariantH_zero_eq_at_threshold_ge_zero`, and
  `tendsto_at_threshold_lt_one_ge_zero`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped intervalIntegral Topology

namespace Papers.arxiv_2607_25586

/-! ## 1. Horizontal Derivative and Boundary Behavior of `invariantH` -/

section HorizontalInvariant

/-- For `0 < β` and `x < 1`, the horizontal slice `u ↦ invariantH β γ u 0` is differentiable at
`x` with derivative `β * (1 - x) ^ (-β - 1) * (γ / β - x)`. -/
theorem hasDerivAt_invariantH_fst_zero {β γ x : ℝ} (hβ : 0 < β) (hx : x < 1) :
    HasDerivAt (fun u ↦ invariantH β γ u 0) (β * (1 - x) ^ (-β - 1) * (γ / β - x)) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub 1
  by_cases h1 : β = 1
  · subst h1
    have hinv := (hsub.inv h1x.ne').const_mul (γ - 1)
    have hlog := hsub.log h1x.ne'
    refine (hinv.sub hlog).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
      |>.congr_deriv ?_
    · simp [invariantH_one, div_eq_mul_inv]
    · have hexp : (-1 : ℝ) - 1 = -2 := by norm_num
      rw [hexp, Real.rpow_neg h1x.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [h1x.ne']
      ring
  · have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hp1 := (hsub.rpow_const (p := -β) (Or.inl h1x.ne')).const_mul (γ / β - 1)
    have hp2 := (hsub.rpow_const (p := 1 - β) (Or.inl h1x.ne')).const_mul (β / (1 - β))
    refine (hp1.sub hp2).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
      |>.congr_deriv ?_
    · simp [invariantH_ne_one h1]
    · have hexp : (1 - x) ^ (1 - β - 1) = (1 - x) ^ (-β) := by
        congr 1; ring
      have hpow : (1 - x) ^ (-β) = (1 - x) ^ (-β - 1) * (1 - x) := by
        calc
          (1 - x) ^ (-β) = (1 - x) ^ ((-β - 1) + 1) := by congr 1; ring
          _ = (1 - x) ^ (-β - 1) * (1 - x) ^ (1 : ℝ) := Real.rpow_add h1x (-β - 1) 1
          _ = (1 - x) ^ (-β - 1) * (1 - x) := by rw [Real.rpow_one]
      rw [hexp, hpow]
      field_simp [hβ.ne', h1b]
      ring

private lemma continuousOn_invariantH_fst_zero {β : ℝ} (γ : ℝ) (hβ : 0 < β) :
    ContinuousOn (fun x ↦ invariantH β γ x 0) (Iio 1) :=
  fun _ hx ↦ (hasDerivAt_invariantH_fst_zero hβ hx).continuousAt.continuousWithinAt

/-- Below or at the threshold (`0 < β`, `0 < γ`, `β ≤ γ`), `x ↦ invariantH β γ x 0` is strictly
increasing on `(-∞, 1)`. -/
theorem strictMonoOn_invariantH_zero_of_le {β γ : ℝ} (hβ : 0 < β) (hle : β ≤ γ) :
    StrictMonoOn (fun x ↦ invariantH β γ x 0) (Iio 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Iio (1 : ℝ))
    (continuousOn_invariantH_fst_zero γ hβ)
    (f' := fun x ↦ β * (1 - x) ^ (-β - 1) * (γ / β - x)) ?_ ?_
  · intro x hx
    rw [interior_Iio] at hx
    exact (hasDerivAt_invariantH_fst_zero hβ hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Iio] at hx
    have hx1 : x < 1 := hx
    have h1gb : 1 ≤ γ / β := (one_le_div hβ).mpr hle
    exact mul_pos (mul_pos hβ (Real.rpow_pos_of_pos (sub_pos.mpr hx1) _)) (by linarith)

/-- Below threshold (`β < γ`) or when `1 ≤ β ≤ γ`, `invariantH β γ x 0 → +∞` as `x → 1⁻`. -/
theorem tendsto_invariantH_zero_atTop_one_of_lt_or_one_le {β γ : ℝ} (hβ : 0 < β)
    (hle : β ≤ γ) (h : β < γ ∨ 1 ≤ β) :
    Tendsto (fun x ↦ invariantH β γ x 0) (𝓝[<] 1) atTop := by
  refine tendsto_invariantH_atTop_one hβ ?_
  rcases h with hlt | h1le
  · exact Or.inl (sub_neg.mpr ((one_lt_div hβ).mpr hlt))
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Or.inr ⟨h1le, by rw [div_self hβ.ne', sub_self]⟩
    · exact Or.inl (sub_neg.mpr ((one_lt_div hβ).mpr hlt))

/-- At the threshold `β = γ < 1` (`0 < γ`), `invariantH γ γ x 0 → 0` as `x → 1⁻`. -/
theorem tendsto_invariantH_zero_nhds_zero_of_eq_lt_one {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun x ↦ invariantH γ γ x 0) (𝓝[<] 1) (𝓝 0) := by
  have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id (x := 𝓝 (1 : ℝ)))).mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun x : ℝ ↦ (1 - x) ^ (1 - γ)) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ ↦ u ^ (1 - γ)) 0 :=
      Real.continuousAt_rpow_const 0 (1 - γ) (Or.inr (sub_pos.mpr hγ1).le)
    have hcomp : (fun x : ℝ ↦ (1 - x) ^ (1 - γ)) =
        (fun u : ℝ ↦ u ^ (1 - γ)) ∘ (fun x : ℝ ↦ 1 - x) := rfl
    rw [hcomp]
    simpa [Real.zero_rpow (sub_pos.mpr hγ1).ne'] using hc.tendsto.comp hsub
  have hmul : Tendsto (fun x : ℝ ↦ -(γ / (1 - γ)) * (1 - x) ^ (1 - γ)) (𝓝[<] 1) (𝓝 0) := by
    simpa using hpow.const_mul (-(γ / (1 - γ)))
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  rw [invariantH_ne_one hγ1.ne, zero_add, div_self hγ.ne', sub_self, zero_mul, zero_sub, neg_mul]

/-- At the threshold `β = γ < 1` (`0 < γ`), `invariantH γ γ x 0 < 0` for every `x < 1`. -/
theorem invariantH_zero_neg_of_eq_lt_one {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∀ x < 1, invariantH γ γ x 0 < 0 := by
  intro x hx
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  rw [invariantH_ne_one hγ1.ne, zero_add, div_self hγ.ne', sub_self, zero_mul, zero_sub]
  exact neg_neg_of_pos (mul_pos (div_pos hγ (sub_pos.mpr hγ1)) (Real.rpow_pos_of_pos h1x _))

/-- Above the threshold (`0 < γ`, `γ < β`), `x ↦ invariantH β γ x 0` is strictly increasing on
`(-∞, γ / β]`. -/
theorem strictMonoOn_invariantH_zero_left {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    StrictMonoOn (fun x ↦ invariantH β γ x 0) (Iic (γ / β)) := by
  have hβ : 0 < β := hγ.trans hγβ
  have hsub : Iic (γ / β) ⊆ Iio 1 := fun x hx ↦ hx.trans_lt ((div_lt_one hβ).mpr hγβ)
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic (γ / β))
    ((continuousOn_invariantH_fst_zero γ hβ).mono hsub)
    (f' := fun x ↦ β * (1 - x) ^ (-β - 1) * (γ / β - x)) ?_ ?_
  · intro x hx
    rw [interior_Iic] at hx
    exact (hasDerivAt_invariantH_fst_zero hβ (hsub hx.le)).hasDerivWithinAt
  · intro x hx
    rw [interior_Iic] at hx
    exact mul_pos (mul_pos hβ (Real.rpow_pos_of_pos (sub_pos.mpr (hsub hx.le)) _))
      (sub_pos.mpr hx)

/-- Above the threshold (`0 < γ`, `γ < β`), `x ↦ invariantH β γ x 0` is strictly decreasing on
`[γ / β, 1)`. -/
theorem strictAntiOn_invariantH_zero_right {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    StrictAntiOn (fun x ↦ invariantH β γ x 0) (Ico (γ / β) 1) := by
  have hβ : 0 < β := hγ.trans hγβ
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico (γ / β) 1)
    ((continuousOn_invariantH_fst_zero γ hβ).mono Ico_subset_Iio_self)
    (f' := fun x ↦ β * (1 - x) ^ (-β - 1) * (γ / β - x))
    (fun x hx ↦ (hasDerivAt_invariantH_fst_zero hβ
      (interior_subset hx).2).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ico] at hx
  exact mul_neg_of_pos_of_neg
    (mul_pos hβ (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)) (sub_neg.mpr hx.1)

/-- Above the threshold (`0 < γ`, `γ < β`), `invariantH β γ x 0 ≤ invariantH β γ (γ / β) 0` for
all `x < 1`. -/
theorem invariantH_zero_le_at_div {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    ∀ x < 1, invariantH β γ x 0 ≤ invariantH β γ (γ / β) 0 := by
  have hβ : 0 < β := hγ.trans hγβ
  have hdiv1 : γ / β < 1 := (div_lt_one hβ).mpr hγβ
  intro x hx
  rcases le_or_gt x (γ / β) with hle | hgt
  · exact (strictMonoOn_invariantH_zero_left hγ hγβ).monotoneOn hle le_rfl hle
  · exact (strictAntiOn_invariantH_zero_right hγ hγβ).antitoneOn ⟨le_rfl, hdiv1⟩ ⟨hgt.le, hx⟩
      hgt.le

/-- Above the threshold (`0 < γ`, `γ < β`), `invariantH β γ x 0 < invariantH β γ (γ / β) 0` for
all `x < 1` with `x ≠ γ / β`. -/
theorem invariantH_zero_lt_at_div {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    ∀ x < 1, x ≠ γ / β → invariantH β γ x 0 < invariantH β γ (γ / β) 0 := by
  have hβ : 0 < β := hγ.trans hγβ
  have hdiv1 : γ / β < 1 := (div_lt_one hβ).mpr hγβ
  intro x hx hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_invariantH_zero_left hγ hγβ hlt.le le_rfl hlt
  · exact strictAntiOn_invariantH_zero_right hγ hγβ ⟨le_rfl, hdiv1⟩ ⟨hgt.le, hx⟩ hgt

private lemma isStrictConvexRegime_zero {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    IsStrictConvexRegime β γ 0 := by
  refine ⟨le_rfl, ?_⟩
  by_cases hβ : 1 ≤ β
  · exact Or.inl hβ
  · exact Or.inr (thresholdEps_pos hγ hγβ (not_le.mp hβ))

/-- Above the threshold (`0 < γ`, `γ < β`), the zero-level curve `levelCurve β γ 0` vanishes at
`γ / β`. -/
theorem levelCurve_zero_at_div {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    levelCurve β γ 0 (γ / β) = 0 := by
  have hβ : 0 < β := hγ.trans hγβ
  have hdiv1 : γ / β < 1 := (div_lt_one hβ).mpr hγβ
  symm
  rw [← invariantH_eq_iff_eq_levelCurve_of_lt hγ hγβ hdiv1, add_zero]

/-- Above the threshold (`0 < γ`, `γ < β`), `0 < levelCurve β γ 0 x` for every `x < 1` with
`x ≠ γ / β`. -/
theorem levelCurve_zero_pos_of_ne {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    ∀ x < 1, x ≠ γ / β → 0 < levelCurve β γ 0 x := by
  have hβ : 0 < β := hγ.trans hγβ
  intro x hx hne
  have hlt := invariantH_zero_lt_at_div hγ hγβ x hx hne
  rw [← add_zero (invariantH β γ (γ / β) 0), ← invariantH_levelCurve hγ hγβ 0 hx] at hlt
  exact (strictMono_invariantH_snd hβ hx).lt_iff_lt.mp hlt

/-- Above the threshold (`0 < γ`, `γ < β`), `0 ≤ levelCurve β γ 0 x` for all `x ∈ [0, 1]`. -/
theorem levelCurve_zero_nonneg {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    ∀ x ∈ Icc 0 1, 0 ≤ levelCurve β γ 0 x := by
  have hβ : 0 < β := hγ.trans hγβ
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rw [levelCurve_at_one hβ 0]
    exact sub_nonneg.mpr ((div_le_one hβ).mpr hγβ.le)
  · rcases eq_or_ne x (γ / β) with rfl | hne
    · exact (levelCurve_zero_at_div hγ hγβ).ge
    · exact (levelCurve_zero_pos_of_ne hγ hγβ x hx1 hne).le

/-- Above the threshold (`0 < γ`, `γ < β`), `levelCurve β γ 0 x < x - γ / β` for every
`x ∈ (γ / β, 1)`. -/
theorem levelCurve_zero_lt_sub {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    ∀ x ∈ Ioo (γ / β) 1, levelCurve β γ 0 x < x - γ / β := by
  have hβ : 0 < β := hγ.trans hγβ
  have hconv := strictConvexOn_levelCurve hγ hγβ (isStrictConvexRegime_zero hγ hγβ)
  have hden : 0 < 1 - γ / β := sub_pos.mpr ((div_lt_one hβ).mpr hγβ)
  intro x hx
  have hsum : (1 - x) / (1 - γ / β) + (x - γ / β) / (1 - γ / β) = 1 := by
    field_simp [hden.ne']; ring
  have hx_comb : ((1 - x) / (1 - γ / β)) • (γ / β) +
      ((x - γ / β) / (1 - γ / β)) • (1 : ℝ) = x := by
    simp only [smul_eq_mul]; field_simp [hden.ne']; ring
  have hlt := hconv.2 ⟨(div_pos hγ hβ).le, (div_le_one hβ).mpr hγβ.le⟩ ⟨zero_le_one, le_rfl⟩
    ((div_lt_one hβ).mpr hγβ).ne (div_pos (sub_pos.mpr hx.2) hden)
    (div_pos (sub_pos.mpr hx.1) hden) hsum
  rw [hx_comb, levelCurve_zero_at_div hγ hγβ, levelCurve_at_one hβ 0] at hlt
  have hrhs : ((1 - x) / (1 - γ / β)) • (0 : ℝ) +
      ((x - γ / β) / (1 - γ / β)) • (1 - γ / β) = x - γ / β := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact div_mul_cancel₀ _ hden.ne'
  linarith

end HorizontalInvariant

/-! ## 2. Global Asymptotic Behavior Below and at Threshold (`β ≤ γ`) -/

section BelowThreshold

private lemma normField_snd_eq (β γ x y : ℝ) :
    (normField β γ (x, y)).2 = (β * (x - y) - γ) * y := by
  simp only [normField_apply]
  ring

private lemma sol_snd_pos {β γ : ℝ} (hγ : 0 < γ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ stateSet) (hy₀ : 0 < p₀.2) {t : ℝ} (ht : 0 ≤ t) :
    0 < (sol β γ p₀ t).2 :=
  snd_pos_of_pos hy₀
    (((isGlobalForwardODESol_sol hγ hp₀).mono_domain (subset_univ _)).restrict_Icc ht)
    t ⟨ht, le_rfl⟩

private lemma continuousAt_invariantH {β γ x y : ℝ} (hβ : 0 < β) (hx : x < 1) :
    ContinuousAt (fun p : ℝ × ℝ ↦ invariantH β γ p.1 p.2) (x, y) := by
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
  by_cases h1 : β = 1
  · subst h1
    have hc : ContinuousAt
        (fun p : ℝ × ℝ ↦ (p.2 + γ - 1) / (1 - p.1) - Real.log (1 - p.1)) (x, y) :=
      (((continuousAt_snd.add continuousAt_const).sub continuousAt_const).div
        (continuousAt_const.sub continuousAt_fst) h1x).sub
        ((continuousAt_const.sub continuousAt_fst).log h1x)
    exact hc.congr (Eventually.of_forall fun p ↦ (invariantH_one γ p.1 p.2).symm)
  · have hc : ContinuousAt
        (fun p : ℝ × ℝ ↦
          (p.2 + γ / β - 1) * (1 - p.1) ^ (-β) - (β / (1 - β)) * (1 - p.1) ^ (1 - β))
        (x, y) :=
      (((continuousAt_snd.add continuousAt_const).sub continuousAt_const).mul
        ((continuousAt_const.sub continuousAt_fst).rpow_const (Or.inl h1x))).sub
        (continuousAt_const.mul
          ((continuousAt_const.sub continuousAt_fst).rpow_const (Or.inl h1x)))
    exact hc.congr (Eventually.of_forall fun p ↦ (invariantH_ne_one h1 γ p.1 p.2).symm)

private lemma invariantH_tendsto_zero_eq {β γ x_inf : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) (hx₀ : p₀.1 < 1) (hx_inf : x_inf < 1)
    (hlim : Tendsto (sol β γ p₀) atTop (𝓝 (x_inf, 0))) :
    invariantH β γ x_inf 0 = invariantH β γ p₀.1 p₀.2 := by
  have hcont := (continuousAt_invariantH (γ := γ) (y := 0) hβ hx_inf).tendsto.comp hlim
  have hconst : (fun t ↦ invariantH β γ (sol β γ p₀ t).1 (sol β γ p₀ t).2) =ᶠ[atTop]
      fun _ ↦ invariantH β γ p₀.1 p₀.2 :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ invariantH_sol_eq hβ hγ hp₀ hx₀ t ht
  exact tendsto_nhds_unique hcont (tendsto_const_nhds.congr' hconst.symm)

private lemma tendsto_of_monotoneOn_bddAbove {f : ℝ → ℝ} {U : ℝ}
    (hf : MonotoneOn f (Ici 0)) (hU : ∀ t ≥ 0, f t ≤ U) :
    ∃ L ∈ Icc (f 0) U, Tendsto f atTop (𝓝 L) ∧ ∀ t ≥ 0, f t ≤ L := by
  let g : ℝ → ℝ := fun t ↦ f (max t 0)
  have hg_mono : Monotone g := fun _ _ hab ↦
    hf (le_max_right _ 0) (le_max_right _ 0) (max_le_max hab le_rfl)
  have hg_bdd : BddAbove (range g) :=
    ⟨U, fun _ ⟨t, ht⟩ ↦ ht ▸ hU (max t 0) (le_max_right t 0)⟩
  refine ⟨⨆ t, g t, ⟨?_, ?_⟩, ?_, fun t ht ↦ ?_⟩
  · simpa [g] using le_ciSup hg_bdd 0
  · exact ciSup_le fun t ↦ hU (max t 0) (le_max_right t 0)
  · refine (tendsto_atTop_ciSup hg_mono hg_bdd).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [g, max_eq_left ht]
  · have hfg : f t = g t := by simp [g, max_eq_left ht]
    rw [hfg]
    exact le_ciSup hg_bdd t

private lemma tendsto_of_antitoneOn_bddBelow {f : ℝ → ℝ} {L : ℝ}
    (hf : AntitoneOn f (Ici 0)) (hL : ∀ t ≥ 0, L ≤ f t) :
    ∃ M ∈ Icc L (f 0), Tendsto f atTop (𝓝 M) ∧ ∀ t ≥ 0, M ≤ f t := by
  obtain ⟨M', hmem, hlim, hle⟩ :=
    tendsto_of_monotoneOn_bddAbove (f := fun t ↦ -f t) (U := -L)
      (fun a ha b hb hab ↦ neg_le_neg (hf ha hb hab)) (fun t ht ↦ neg_le_neg (hL t ht))
  refine ⟨-M', ⟨by linarith [hmem.2], by linarith [hmem.1]⟩, ?_, fun t ht ↦ by linarith [hle t ht]⟩
  simpa using hlim.neg

private lemma sol_eq_of_snd_eq_zero {β γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) (hy₀ : p₀.2 = 0) :
    ∀ t ≥ 0, sol β γ p₀ t = (p₀.1, 0) := by
  have hp₀_eq : p₀ = (p₀.1, 0) := Prod.ext rfl hy₀
  have hconst : ODE.IsGlobalForwardODESol (normField β γ) stateSet p₀ (fun _ ↦ (p₀.1, 0)) := by
    refine ⟨hp₀_eq.symm, fun _ _ ↦ hp₀_eq ▸ hp₀, fun t _ ↦ ?_⟩
    rw [show normField β γ (p₀.1, 0) = 0 by ext <;> simp [normField_apply]]
    exact hasDerivWithinAt_const t (Ici 0) (p₀.1, 0)
  intro t ht
  exact (eq_sol_of_isGlobalForwardODESol_stateSet hγ hp₀ hconst ht).symm

private lemma antitoneOn_snd_of_fst_le_div {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) (hx_le : ∀ t ≥ 0, (sol β γ p₀ t).1 ≤ γ / β) :
    AntitoneOn (fun t ↦ (sol β γ p₀ t).2) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
    (f' := fun t ↦ (normField β γ (sol β γ p₀ t)).2)
    (contDiff_sol β γ p₀).continuous.snd.continuousOn ?_ ?_
  · intro t ht
    have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_sol_of_mem_stateSet hγ hp₀ ht0)).hasDerivWithinAt.mono interior_subset
  · intro t ht
    have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
    have hmem := sol_mem_stateSet (β := β) hγ hp₀ ht0
    have hxt := hx_le t ht0
    have hrate : β * ((sol β γ p₀ t).1 - (sol β γ p₀ t).2) - γ ≤ 0 := by
      have h2 : β * ((sol β γ p₀ t).1 - (sol β γ p₀ t).2) ≤ β * (γ / β) :=
        mul_le_mul_of_nonneg_left (by linarith [hmem.1]) hβ.le
      rw [mul_div_cancel₀ γ hβ.ne'] at h2
      linarith
    rw [normField_snd_eq]
    exact mul_nonpos_of_nonpos_of_nonneg hrate hmem.1

/-- Below or at the threshold (`0 < β`, `0 < γ`, `β ≤ γ`), the public advocacy component
`t ↦ (sol β γ p₀ t).2` is monotonically non-increasing on `[0, ∞)` for every `p₀ ∈ stateSet`. -/
theorem antitoneOn_snd_of_le {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hle : β ≤ γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) :
    AntitoneOn (fun t ↦ (sol β γ p₀ t).2) (Ici 0) := by
  have h1gb : 1 ≤ γ / β := (one_le_div hβ).mpr hle
  exact antitoneOn_snd_of_fst_le_div hβ hγ hp₀ fun t ht ↦
    (sol_mem_stateSet hγ hp₀ ht).2.2.trans h1gb

private lemma mul_sub_le_of_deriv_ge {f f' : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b)) (hf_deriv : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hL : ∀ s ∈ Ioo a b, L ≤ f' s) : L * (b - a) ≤ f b - f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hf_cont hf_deriv
    have hcL := hL c hc
    rw [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at hcL
    exact hcL

private lemma sub_le_mul_of_deriv_le {f f' : ℝ → ℝ} {a b U : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b)) (hf_deriv : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hU : ∀ s ∈ Ioo a b, f' s ≤ U) : f b - f a ≤ U * (b - a) := by
  have h := mul_sub_le_of_deriv_ge (f := fun s ↦ -f s) (f' := fun s ↦ -f' s) (L := -U)
    hab hf_cont.neg (fun s hs ↦ (hf_deriv s hs).neg) fun s hs ↦ neg_le_neg (hU s hs)
  linarith

private lemma tendsto_of_fst_le_div {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) (hx_le : ∀ t ≥ 0, (sol β γ p₀ t).1 ≤ γ / β) :
    ∃ xStar ∈ Icc p₀.1 (min 1 (γ / β)), Tendsto (sol β γ p₀) atTop (𝓝 (xStar, 0)) := by
  let x : ℝ → ℝ := fun t ↦ (sol β γ p₀ t).1
  let y : ℝ → ℝ := fun t ↦ (sol β γ p₀ t).2
  obtain ⟨xStar, hxStar_mem, hx_lim, hx_le_star⟩ := tendsto_of_monotoneOn_bddAbove
    (monotoneOn_fst_of_mem_stateSet hγ hp₀)
    fun t ht ↦ le_min (sol_mem_stateSet hγ hp₀ ht).2.2 (hx_le t ht)
  obtain ⟨yStar, hyStar_mem, hy_lim, hy_ge_star⟩ := tendsto_of_antitoneOn_bddBelow
    (antitoneOn_snd_of_fst_le_div hβ hγ hp₀ hx_le)
    fun t ht ↦ (sol_mem_stateSet hγ hp₀ ht).1
  have hx0 : x 0 = p₀.1 := by simp [x]
  have hy0 : y 0 = p₀.2 := by simp [y]
  rw [sol_zero] at hxStar_mem hyStar_mem
  have hyStar_eq : yStar = 0 := by
    by_contra hy_ne
    have hy_pos : 0 < yStar := lt_of_le_of_ne hyStar_mem.1 (Ne.symm hy_ne)
    rcases lt_or_eq_of_le (hxStar_mem.2.trans (min_le_left 1 (γ / β))) with hx_lt1 | hx_eq1
    · let t : ℝ := (1 - p₀.1) / ((1 - xStar) * yStar) + 1
      have ht_pos : 0 < t :=
        add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr hp₀.2.2) (by positivity)) zero_lt_one
      have hmvt := mul_sub_le_of_deriv_ge (f := x)
        (f' := fun s ↦ (normField β γ (sol β γ p₀ s)).1) (L := (1 - xStar) * yStar) ht_pos.le
        (contDiff_sol β γ p₀).continuous.fst.continuousOn
        (fun s hs ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_sol_of_mem_stateSet hγ hp₀ hs.1.le))
        fun s hs ↦ by
          simp only [normField_apply]
          exact mul_le_mul (sub_le_sub_left (hx_le_star s hs.1.le) 1) (hy_ge_star s hs.1.le)
            hy_pos.le (sub_nonneg.mpr (sol_mem_stateSet hγ hp₀ hs.1.le).2.2)
      have hxt_le1 : x t ≤ 1 := (sol_mem_stateSet hγ hp₀ ht_pos.le).2.2
      have hmul : (1 - xStar) * yStar * (t - 0) = (1 - p₀.1) + (1 - xStar) * yStar := by
        dsimp [t]
        field_simp [(mul_pos (sub_pos.mpr hx_lt1) hy_pos).ne']
        ring
      linarith [mul_pos (sub_pos.mpr hx_lt1) hy_pos]
    · have hbg : β ≤ γ := (one_le_div hβ).mp (hx_eq1 ▸ (hxStar_mem.2.trans (min_le_right _ _)))
      let t : ℝ := p₀.2 / (β * yStar ^ 2) + 1
      have ht_pos : 0 < t :=
        add_pos_of_nonneg_of_pos (div_nonneg hp₀.1 (mul_nonneg hβ.le (sq_nonneg _))) zero_lt_one
      have hmvt := sub_le_mul_of_deriv_le (f := y)
        (f' := fun s ↦ (normField β γ (sol β γ p₀ s)).2) (U := -(β * yStar ^ 2)) ht_pos.le
        (contDiff_sol β γ p₀).continuous.snd.continuousOn
        (fun s hs ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_sol_of_mem_stateSet hγ hp₀ hs.1.le))
        fun s hs ↦ by
          have hxc_le1 : x s ≤ 1 := (sol_mem_stateSet hγ hp₀ hs.1.le).2.2
          have hyc_ge : yStar ≤ y s := hy_ge_star s hs.1.le
          have hrate_le : β * (x s - y s) - γ ≤ -(β * yStar) := by
            have h2 : β * (x s - y s) ≤ β * (1 - yStar) :=
              mul_le_mul_of_nonneg_left (sub_le_sub hxc_le1 hyc_ge) hβ.le
            linarith
          rw [normField_snd_eq]
          nlinarith [mul_pos hβ hy_pos]
      have hyt_ge0 : 0 ≤ y t := (sol_mem_stateSet hγ hp₀ ht_pos.le).1
      have hmul : -(β * yStar ^ 2) * (t - 0) = -p₀.2 - β * yStar ^ 2 := by
        dsimp [t]
        field_simp [(mul_pos hβ (sq_pos_of_pos hy_pos)).ne']
        ring
      linarith [mul_pos hβ (sq_pos_of_pos hy_pos)]
  subst hyStar_eq
  exact ⟨xStar, hxStar_mem, hx_lim.prodMk_nhds hy_lim⟩

/-- Below or at the threshold (`0 < β`, `0 < γ`, `β ≤ γ`), for every `p₀ ∈ stateSet` with `p₀.1 < 1`
such that `β < γ ∨ 1 ≤ β ∨ invariantH β γ p₀.1 p₀.2 < 0`, `sol β γ p₀` converges to the unique
point `(xStar, 0) ∈ stateSet` with `xStar < 1` sharing `invariantH β γ p₀.1 p₀.2`. -/
theorem tendsto_below_threshold_unique {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hle : β ≤ γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) (hx₀ : p₀.1 < 1)
    (hreg : β < γ ∨ 1 ≤ β ∨ invariantH β γ p₀.1 p₀.2 < 0) :
    ∃ xStar ∈ Ico 0 1, (xStar, 0) ∈ stateSet ∧ p₀.1 ≤ xStar ∧
      invariantH β γ xStar 0 = invariantH β γ p₀.1 p₀.2 ∧
      (∀ x' ∈ Ico 0 1, invariantH β γ x' 0 = invariantH β γ p₀.1 p₀.2 → x' = xStar) ∧
      Tendsto (sol β γ p₀) atTop (𝓝 (xStar, 0)) := by
  have h1gb : 1 ≤ γ / β := (one_le_div hβ).mpr hle
  obtain ⟨xStar, hxStar_mem, hlim⟩ :=
    tendsto_of_fst_le_div hβ hγ hp₀ fun t ht ↦ (sol_mem_stateSet hγ hp₀ ht).2.2.trans h1gb
  have hxStar_le1 : xStar ≤ 1 := hxStar_mem.2.trans (min_le_left 1 (γ / β))
  have hxStar_lt1 : xStar < 1 := by
    by_contra hnot
    have hxStar_eq1 : xStar = 1 := le_antisymm hxStar_le1 (not_lt.mp hnot)
    subst hxStar_eq1
    have hy₀_pos : 0 < p₀.2 := by
      by_contra hy0
      have hy0_eq : p₀.2 = 0 := le_antisymm (not_lt.mp hy0) hp₀.1
      have hconst : Tendsto (sol β γ p₀) atTop (𝓝 (p₀.1, 0)) :=
        tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
          (sol_eq_of_snd_eq_zero hγ hp₀ hy0_eq t ht).symm)
      have heq := tendsto_nhds_unique hconst hlim
      linarith [congrArg Prod.fst heq]
    have hx_lt1 : ∀ t ≥ 0, (sol β γ p₀ t).1 < 1 := fun t ht ↦ by
      have hloc := ((isGlobalForwardODESol_sol (β := β) hγ hp₀).mono_domain
        (subset_univ _)).restrict_Icc ht
      exact fst_lt_one_of_lt hx₀ hloc t ⟨ht, le_rfl⟩
    have hy_pos : ∀ t ≥ 0, 0 < (sol β γ p₀ t).2 := fun _ ht ↦
      sol_snd_pos hγ hp₀ hy₀_pos ht
    have hx_nhdsLT : Tendsto (fun t ↦ (sol β γ p₀ t).1) atTop (𝓝[<] 1) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_fst.tendsto _).comp hlim,
          (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hx_lt1 t ht⟩
    have hH_lt : ∀ t ≥ 0, invariantH β γ (sol β γ p₀ t).1 0 < invariantH β γ p₀.1 p₀.2 :=
      fun t ht ↦ by
        rw [← invariantH_sol_eq hβ hγ hp₀ hx₀ t ht]
        exact strictMono_invariantH_snd hβ (hx_lt1 t ht) (hy_pos t ht)
    by_cases htop_case : β < γ ∨ 1 ≤ β
    · have htop := (tendsto_invariantH_zero_atTop_one_of_lt_or_one_le
        hβ hle htop_case).comp hx_nhdsLT
      obtain ⟨t, ht0, hgt⟩ :=
        ((eventually_ge_atTop (0 : ℝ)).and
          (htop.eventually_gt_atTop (invariantH β γ p₀.1 p₀.2))).exists
      exact (hH_lt t ht0).not_ge hgt.le
    · push Not at htop_case
      obtain rfl := le_antisymm hle htop_case.1
      have h0lim := (tendsto_invariantH_zero_nhds_zero_of_eq_lt_one hβ htop_case.2).comp hx_nhdsLT
      have hle0 : 0 ≤ invariantH β β p₀.1 p₀.2 :=
        le_of_tendsto h0lim ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hH_lt t ht).le)
      rcases hreg with hlt | h1le | hH_neg <;> linarith
  have hxStar_nonneg : 0 ≤ xStar := (hp₀.1.trans hp₀.2.1).trans hxStar_mem.1
  have hH_eq : invariantH β γ xStar 0 = invariantH β γ p₀.1 p₀.2 :=
    invariantH_tendsto_zero_eq hβ hγ hp₀ hx₀ hxStar_lt1 hlim
  refine ⟨xStar, ⟨hxStar_nonneg, hxStar_lt1⟩, ⟨le_rfl, hxStar_nonneg, hxStar_lt1.le⟩,
    hxStar_mem.1, hH_eq, fun x' hx' hHx' ↦ ?_, hlim⟩
  exact (strictMonoOn_invariantH_zero_of_le hβ hle).injOn
    hx'.2 hxStar_lt1 (hHx'.trans hH_eq.symm)

/-- At the threshold `β = γ < 1` (`0 < γ`), for any `p₀ : ℝ × ℝ` with
`0 ≤ invariantH γ γ p₀.1 p₀.2`, no `xStar ∈ [0, 1)` satisfies
`invariantH γ γ xStar 0 = invariantH γ γ p₀.1 p₀.2`. -/
theorem not_exists_invariantH_zero_eq_at_threshold_ge_zero {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    {p₀ : ℝ × ℝ} (hH : 0 ≤ invariantH γ γ p₀.1 p₀.2) :
    ¬ ∃ xStar ∈ Ico 0 1, invariantH γ γ xStar 0 = invariantH γ γ p₀.1 p₀.2 := by
  rintro ⟨xStar, hxStar, heq⟩
  linarith [invariantH_zero_neg_of_eq_lt_one hγ hγ1 xStar hxStar.2]

/-- At the threshold `β = γ < 1` (`0 < γ`), for any `p₀ ∈ stateSet` with `p₀.1 < 1` and
`0 ≤ invariantH γ γ p₀.1 p₀.2`, `sol γ γ p₀` converges to `(1, 0)`. -/
theorem tendsto_at_threshold_lt_one_ge_zero {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) (hx₀ : p₀.1 < 1)
    (hH : 0 ≤ invariantH γ γ p₀.1 p₀.2) :
    Tendsto (sol γ γ p₀) atTop (𝓝 (1, 0)) := by
  obtain ⟨xStar, hxStar_mem, hlim⟩ :=
    tendsto_of_fst_le_div hγ hγ hp₀ fun t ht ↦ by
      rw [div_self hγ.ne']
      exact (sol_mem_stateSet hγ hp₀ ht).2.2
  have hxStar_le1 : xStar ≤ 1 := hxStar_mem.2.trans (min_le_left 1 (γ / γ))
  have hxStar_eq1 : xStar = 1 := by
    by_contra hne
    have hxStar_lt1 : xStar < 1 := lt_of_le_of_ne hxStar_le1 hne
    have hHeq : invariantH γ γ xStar 0 = invariantH γ γ p₀.1 p₀.2 :=
      invariantH_tendsto_zero_eq hγ hγ hp₀ hx₀ hxStar_lt1 hlim
    linarith [invariantH_zero_neg_of_eq_lt_one hγ hγ1 xStar hxStar_lt1]
  rwa [hxStar_eq1] at hlim

/-- Below or at the threshold (`0 < β`, `0 < γ`, `β ≤ γ`), every trajectory starting at
`p₀ ∈ stateSet` with `p₀.1 = 1` converges to `(1, 0)`. -/
theorem tendsto_below_threshold_one {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hle : β ≤ γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) (hx₀ : p₀.1 = 1) :
    Tendsto (sol β γ p₀) atTop (𝓝 (1, 0)) := by
  have h1gb : 1 ≤ γ / β := (one_le_div hβ).mpr hle
  obtain ⟨xStar, hxStar_mem, hlim⟩ :=
    tendsto_of_fst_le_div hβ hγ hp₀ fun t ht ↦ (sol_mem_stateSet hγ hp₀ ht).2.2.trans h1gb
  have hxStar_eq1 : xStar = 1 :=
    le_antisymm (hxStar_mem.2.trans (min_le_left 1 (γ / β))) (hx₀ ▸ hxStar_mem.1)
  rwa [hxStar_eq1] at hlim

end BelowThreshold

/-! ## 3. Subcritical Basin `basinAs` and Convergence Dichotomy Above Threshold (`γ < β`) -/

section AboveThreshold

/-- Subcritical attracting basin `A_s` above the threshold (`γ < β`), consisting of states
`(x, y) ∈ stateSet` either under the zero-level curve `x ≤ γ / β` and `y ≤ levelCurve β γ 0 x`,
or on the zero-advocacy boundary `y = 0`. -/
noncomputable def basinAs (β γ : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ stateSet | (p.1 ≤ γ / β ∧ p.2 ≤ levelCurve β γ 0 p.1) ∨ p.2 = 0}

/-- Defining equality for `basinAs`. -/
theorem basinAs_def (β γ : ℝ) :
    basinAs β γ = {p ∈ stateSet | (p.1 ≤ γ / β ∧ p.2 ≤ levelCurve β γ 0 p.1) ∨ p.2 = 0} := rfl

@[simp, grind =]
theorem mem_basinAs_iff {β γ : ℝ} {p : ℝ × ℝ} :
    p ∈ basinAs β γ ↔
      p ∈ stateSet ∧ ((p.1 ≤ γ / β ∧ p.2 ≤ levelCurve β γ 0 p.1) ∨ p.2 = 0) :=
  Iff.rfl

/-- The attracting set `basinAs β γ` is a subset of `stateSet`. -/
theorem basinAs_subset_stateSet (β γ : ℝ) : basinAs β γ ⊆ stateSet :=
  fun _ hp ↦ hp.1

private lemma invariantH_le_at_div_of_le_levelCurve {β γ x y : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hx : x < 1) (hy : y ≤ levelCurve β γ 0 x) :
    invariantH β γ x y ≤ invariantH β γ (γ / β) 0 := by
  calc
    invariantH β γ x y ≤ invariantH β γ x (levelCurve β γ 0 x) :=
      (strictMono_invariantH_snd (hγ.trans hγβ) hx).monotone hy
    _ = invariantH β γ (γ / β) 0 := by
      rw [invariantH_levelCurve hγ hγβ 0 hx, add_zero]

/-- Above the threshold (`0 < γ`, `γ < β`), `basinAs β γ` is positively invariant under
`sol β γ`. -/
theorem sol_mem_basinAs {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ basinAs β γ) :
    ∀ t ≥ 0, sol β γ p₀ t ∈ basinAs β γ := by
  have hβ : 0 < β := hγ.trans hγβ
  have hdiv1 : γ / β < 1 := (div_lt_one hβ).mpr hγβ
  intro t ht
  refine ⟨sol_mem_stateSet hγ hp₀.1 ht, ?_⟩
  rcases eq_or_lt_of_le hp₀.1.1 with hy0 | hy0
  · right
    rw [sol_eq_of_snd_eq_zero hγ hp₀.1 hy0.symm t ht]
  · left
    obtain ⟨hp₀_div, hp₀_lc⟩ : p₀.1 ≤ γ / β ∧ p₀.2 ≤ levelCurve β γ 0 p₀.1 := by
      rcases hp₀.2 with h | h
      · exact h
      · exact absurd h hy0.ne'
    have hx₀ : p₀.1 < 1 := hp₀_div.trans_lt hdiv1
    have hH0 := invariantH_le_at_div_of_le_levelCurve hγ hγβ hx₀ hp₀_lc
    have hxt_le : (sol β γ p₀ t).1 ≤ γ / β := by
      by_contra hgt
      have hlt : γ / β < (sol β γ p₀ t).1 := not_le.mp hgt
      have hivt : γ / β ∈ Icc (sol β γ p₀ 0).1 (sol β γ p₀ t).1 := by
        rw [sol_zero]
        exact ⟨hp₀_div, hlt.le⟩
      obtain ⟨s, hs, hxs⟩ := intermediate_value_Icc ht
        (contDiff_sol β γ p₀).continuous.fst.continuousOn hivt
      have hys_pos : 0 < (sol β γ p₀ s).2 := sol_snd_pos hγ hp₀.1 hy0 hs.1
      have hHs : invariantH β γ (γ / β) (sol β γ p₀ s).2 ≤ invariantH β γ (γ / β) 0 := by
        have heq := invariantH_sol_eq hβ hγ hp₀.1 hx₀ s hs.1
        dsimp only at hxs
        rw [hxs] at heq
        linarith
      have hys_le : (sol β γ p₀ s).2 ≤ 0 :=
        (strictMono_invariantH_snd hβ hdiv1).le_iff_le.mp hHs
      linarith
    refine ⟨hxt_le, ?_⟩
    have hxt1 : (sol β γ p₀ t).1 < 1 := hxt_le.trans_lt hdiv1
    rw [← (strictMono_invariantH_snd hβ hxt1).le_iff_le,
      invariantH_levelCurve hγ hγβ 0 hxt1, add_zero, invariantH_sol_eq hβ hγ hp₀.1 hx₀ t ht]
    exact hH0

/-- Above the threshold (`0 < γ`, `γ < β`), the complement `stateSet \ basinAs β γ` is positively
invariant under `sol β γ`. -/
theorem sol_mem_compl_basinAs {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet \ basinAs β γ) :
    ∀ t ≥ 0, sol β γ p₀ t ∈ stateSet \ basinAs β γ := by
  have hβ : 0 < β := hγ.trans hγβ
  have hdiv1 : γ / β < 1 := (div_lt_one hβ).mpr hγβ
  have hy₀_pos : 0 < p₀.2 :=
    lt_of_le_of_ne hp₀.1.1 fun h ↦ hp₀.2 ⟨hp₀.1, Or.inr h.symm⟩
  intro t ht
  refine ⟨sol_mem_stateSet hγ hp₀.1 ht, fun hmem ↦ hp₀.2 ⟨hp₀.1, ?_⟩⟩
  have hyt_pos : 0 < (sol β γ p₀ t).2 := sol_snd_pos hγ hp₀.1 hy₀_pos ht
  rcases hmem.2 with ⟨hxt_div, hyt_lc⟩ | hyt0
  · left
    have hx₀_le : p₀.1 ≤ (sol β γ p₀ t).1 := by
      simpa using monotoneOn_fst_of_mem_stateSet hγ hp₀.1 le_rfl ht ht
    have hx₀_div : p₀.1 ≤ γ / β := hx₀_le.trans hxt_div
    have hx₀_lt1 : p₀.1 < 1 := hx₀_div.trans_lt hdiv1
    have hxt_lt1 : (sol β γ p₀ t).1 < 1 := hxt_div.trans_lt hdiv1
    refine ⟨hx₀_div, ?_⟩
    rw [← (strictMono_invariantH_snd hβ hx₀_lt1).le_iff_le,
      invariantH_levelCurve hγ hγβ 0 hx₀_lt1, add_zero,
      ← invariantH_sol_eq hβ hγ hp₀.1 hx₀_lt1 t ht]
    exact invariantH_le_at_div_of_le_levelCurve hγ hγβ hxt_lt1 hyt_lc
  · exact absurd hyt0 hyt_pos.ne'

/-- Any trajectory starting on the zero-advocacy segment `(p₀.1, 0) ∈ stateSet` (`0 < γ`)
remains constant at `(p₀.1, 0)`. -/
theorem tendsto_above_threshold_basinAs_eq_zero {β γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) (hy₀ : p₀.2 = 0) :
    (∀ t ≥ 0, sol β γ p₀ t = (p₀.1, 0)) ∧ Tendsto (sol β γ p₀) atTop (𝓝 (p₀.1, 0)) := by
  have hconst := sol_eq_of_snd_eq_zero (β := β) hγ hp₀ hy₀
  refine ⟨hconst, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (hconst t ht).symm

/-- Above the threshold (`0 < γ`, `γ < β`), any trajectory starting in `basinAs β γ` with
`0 < p₀.2` converges to the unique `(xStar, 0)` with `xStar ∈ (p₀.1, γ / β]` sharing the invariant
value `invariantH β γ p₀.1 p₀.2` (the smallest root in `[0, 1)`). -/
theorem tendsto_above_threshold_basinAs_pos {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ basinAs β γ) (hy₀ : 0 < p₀.2) :
    ∃ xStar ∈ Ioc p₀.1 (γ / β),
      (xStar, 0) ∈ stateSet ∧
      invariantH β γ xStar 0 = invariantH β γ p₀.1 p₀.2 ∧
      (∀ x' ∈ Ico 0 1, invariantH β γ x' 0 = invariantH β γ p₀.1 p₀.2 → xStar ≤ x') ∧
      Tendsto (sol β γ p₀) atTop (𝓝 (xStar, 0)) := by
  have hβ : 0 < β := hγ.trans hγβ
  have hdiv1 : γ / β < 1 := (div_lt_one hβ).mpr hγβ
  obtain ⟨hp₀_div, hp₀_lc⟩ : p₀.1 ≤ γ / β ∧ p₀.2 ≤ levelCurve β γ 0 p₀.1 := by
    rcases hp₀.2 with h | h
    · exact h
    · exact absurd h hy₀.ne'
  have hx₀_lt1 : p₀.1 < 1 := hp₀_div.trans_lt hdiv1
  have hH_gt : invariantH β γ p₀.1 0 < invariantH β γ p₀.1 p₀.2 :=
    strictMono_invariantH_snd hβ hx₀_lt1 hy₀
  have hH_le := invariantH_le_at_div_of_le_levelCurve hγ hγβ hx₀_lt1 hp₀_lc
  obtain ⟨xStar, hxStar_mem, hH_eq⟩ := intermediate_value_Icc hp₀_div
    ((continuousOn_invariantH_fst_zero γ hβ).mono fun _ hx ↦ hx.2.trans_lt hdiv1)
    ⟨hH_gt.le, hH_le⟩
  have hxStar_gt : p₀.1 < xStar := lt_of_le_of_ne hxStar_mem.1 fun h ↦ by
    rw [← h] at hH_eq
    linarith
  have hxStar_lt1 : xStar < 1 := hxStar_mem.2.trans_lt hdiv1
  have hxStar_nonneg : 0 ≤ xStar := (hp₀.1.1.trans hp₀.1.2.1).trans hxStar_mem.1
  have hmin_root :
      ∀ x' ∈ Ico 0 1, invariantH β γ x' 0 = invariantH β γ p₀.1 p₀.2 → xStar ≤ x' := by
    intro x' _ hHx'
    by_contra hlt
    have hx'_lt : x' < xStar := not_le.mp hlt
    have hlt_H := strictMonoOn_invariantH_zero_left hγ hγβ
      (hx'_lt.le.trans hxStar_mem.2) hxStar_mem.2 hx'_lt
    linarith
  have hxt_le_star : ∀ t ≥ 0, (sol β γ p₀ t).1 ≤ xStar := by
    intro t ht
    by_contra hgt
    have hlt : xStar < (sol β γ p₀ t).1 := not_le.mp hgt
    have hivt : xStar ∈ Icc (sol β γ p₀ 0).1 (sol β γ p₀ t).1 := by
      rw [sol_zero]
      exact ⟨hxStar_gt.le, hlt.le⟩
    obtain ⟨s, hs, hxs⟩ := intermediate_value_Icc ht
      (contDiff_sol β γ p₀).continuous.fst.continuousOn hivt
    have hys_pos : 0 < (sol β γ p₀ s).2 := sol_snd_pos hγ hp₀.1 hy₀ hs.1
    have hHs : invariantH β γ xStar (sol β γ p₀ s).2 = invariantH β γ xStar 0 := by
      have heq := invariantH_sol_eq hβ hγ hp₀.1 hx₀_lt1 s hs.1
      dsimp only at hxs hH_eq
      rw [hxs, ← hH_eq] at heq
      exact heq
    have hys_eq : (sol β γ p₀ s).2 = 0 :=
      (strictMono_invariantH_snd hβ hxStar_lt1).injective hHs
    linarith
  obtain ⟨x_inf, hx_inf_mem, hlim⟩ := tendsto_of_fst_le_div hβ hγ hp₀.1
    fun t ht ↦ (hxt_le_star t ht).trans hxStar_mem.2
  have hx_inf_div : x_inf ≤ γ / β := hx_inf_mem.2.trans (min_le_right 1 (γ / β))
  have hx_inf_lt1 : x_inf < 1 := hx_inf_div.trans_lt hdiv1
  have hH_inf : invariantH β γ x_inf 0 = invariantH β γ p₀.1 p₀.2 :=
    invariantH_tendsto_zero_eq hβ hγ hp₀.1 hx₀_lt1 hx_inf_lt1 hlim
  have hx_inf_eq : x_inf = xStar :=
    (strictMonoOn_invariantH_zero_left hγ hγβ).injOn hx_inf_div hxStar_mem.2
      (hH_inf.trans hH_eq.symm)
  rw [hx_inf_eq] at hlim
  exact ⟨xStar, ⟨hxStar_gt, hxStar_mem.2⟩, ⟨le_rfl, hxStar_nonneg, hxStar_lt1.le⟩,
    hH_eq, hmin_root, hlim⟩

/-- Above the threshold (`0 < γ`, `γ < β`), every trajectory starting in `basinAs β γ` converges
to a zero-advocacy equilibrium `(xStar, 0) ∈ stateSet` with `xStar ∈ [p₀.1, 1]`. -/
theorem tendsto_above_threshold_basinAs {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ basinAs β γ) :
    ∃ xStar ∈ Icc p₀.1 1,
      (xStar, 0) ∈ stateSet ∧
      (p₀.2 = 0 → xStar = p₀.1) ∧
      (0 < p₀.2 → xStar ∈ Ioc p₀.1 (γ / β) ∧
        invariantH β γ xStar 0 = invariantH β γ p₀.1 p₀.2 ∧
        ∀ x' ∈ Ico 0 1, invariantH β γ x' 0 = invariantH β γ p₀.1 p₀.2 → xStar ≤ x') ∧
      Tendsto (sol β γ p₀) atTop (𝓝 (xStar, 0)) := by
  have hβ : 0 < β := hγ.trans hγβ
  have hdiv1 : γ / β < 1 := (div_lt_one hβ).mpr hγβ
  rcases eq_or_lt_of_le hp₀.1.1 with hy0 | hy0
  · obtain ⟨_, hlim⟩ := tendsto_above_threshold_basinAs_eq_zero hγ hp₀.1 hy0.symm
    exact ⟨p₀.1, ⟨le_rfl, hp₀.1.2.2⟩, ⟨le_rfl, hp₀.1.1.trans hp₀.1.2.1, hp₀.1.2.2⟩,
      fun _ ↦ rfl, fun h ↦ absurd hy0.symm h.ne', hlim⟩
  · obtain ⟨xStar, hxStar_ioc, hxStar_state, hH_eq, hmin, hlim⟩ :=
      tendsto_above_threshold_basinAs_pos hγ hγβ hp₀ hy0
    have hxStar_div : xStar ≤ γ / β := hxStar_ioc.2
    exact ⟨xStar, ⟨hxStar_ioc.1.le, hxStar_div.trans hdiv1.le⟩, hxStar_state,
      fun h ↦ absurd h hy0.ne', fun _ ↦ ⟨hxStar_ioc, hH_eq, hmin⟩, hlim⟩

private lemma le_of_le_of_deriv_neg {f f' : ℝ → ℝ} {T₀ t M : ℝ} (hT : T₀ ≤ t)
    (hf_cont : ContinuousOn f (Icc T₀ t))
    (hf_deriv : ∀ s ∈ Ioo T₀ t, HasDerivAt f (f' s) s)
    (h0 : f T₀ ≤ M) (hneg : ∀ s ∈ Ioo T₀ t, M < f s → f' s < 0) :
    f t ≤ M := by
  by_contra hgt
  have hMt : M < f t := not_le.mp hgt
  let A : Set ℝ := {s ∈ Icc T₀ t | f s ≤ M}
  let sStar := sSup A
  have hmem : sStar ∈ A :=
    (hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
      ⟨T₀, ⟨le_rfl, hT⟩, h0⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have hsStar_lt : sStar < t :=
    lt_of_le_of_ne hmem.1.2 fun h ↦ by linarith [h ▸ hmem.2]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hsStar_lt
    (hf_cont.mono (Icc_subset_Icc_left hmem.1.1))
    fun s hs ↦ hf_deriv s ⟨hmem.1.1.trans_lt hs.1, hs.2⟩
  have hMc : M < f c := by
    by_contra hle
    exact hc.1.not_ge (le_csSup ⟨t, fun _ hs ↦ hs.1.2⟩
      ⟨⟨hmem.1.1.trans hc.1.le, hc.2.le⟩, not_lt.mp hle⟩)
  have hfc_neg : f' c < 0 := hneg c ⟨hmem.1.1.trans_lt hc.1, hc.2⟩ hMc
  have hslope_pos : 0 < (f t - f sStar) / (t - sStar) :=
    div_pos (by linarith [hmem.2]) (sub_pos.mpr hsStar_lt)
  linarith

private lemma eventually_le_of_deriv_neg {f f' : ℝ → ℝ} {T₀ L M c : ℝ} (hc : 0 < c)
    (hf_cont : Continuous f) (hf_deriv : ∀ s ≥ T₀, HasDerivAt f (f' s) s)
    (hf_bdd : ∀ s ≥ T₀, L ≤ f s) (hneg : ∀ s ≥ T₀, M < f s → f' s ≤ -c) :
    ∃ T₁ ≥ T₀, ∀ t ≥ T₁, f t ≤ M := by
  have hex : ∃ T₁ ≥ T₀, f T₁ ≤ M := by
    by_contra hnot
    have hgt : ∀ s ≥ T₀, M < f s := fun s hs ↦ not_le.mp fun hle ↦ hnot ⟨s, hs, hle⟩
    let d : ℝ := max 0 (f T₀ - L) / c + 1
    have hd_pos : 0 < d :=
      add_pos_of_nonneg_of_pos (div_nonneg (le_max_left _ _) hc.le) zero_lt_one
    have hmvt := sub_le_mul_of_deriv_le (f := f) (f' := f') (a := T₀) (b := T₀ + d) (U := -c)
      (le_add_of_nonneg_right hd_pos.le) hf_cont.continuousOn
      (fun s hs ↦ hf_deriv s (le_rfl.trans hs.1.le))
      fun s hs ↦ hneg s (le_rfl.trans hs.1.le) (hgt s (le_rfl.trans hs.1.le))
    have hft : L ≤ f (T₀ + d) := hf_bdd (T₀ + d) (le_add_of_nonneg_right hd_pos.le)
    have hcd : f T₀ - L < c * d := by
      have hmul : c * d = max 0 (f T₀ - L) + c := by
        dsimp [d]
        field_simp [hc.ne']
      linarith [le_max_right (0 : ℝ) (f T₀ - L)]
    nlinarith
  obtain ⟨T₁, hT₁, hT₁_le⟩ := hex
  exact ⟨T₁, hT₁, fun t ht ↦ le_of_le_of_deriv_neg ht hf_cont.continuousOn
    (fun s hs ↦ hf_deriv s (hT₁.trans hs.1.le)) hT₁_le
    fun s hs hMs ↦ (hneg s (hT₁.trans hs.1.le) hMs).trans_lt (neg_lt_zero.mpr hc)⟩

private lemma eventually_ge_of_deriv_pos {f f' : ℝ → ℝ} {T₀ U m c : ℝ} (hc : 0 < c)
    (hf_cont : Continuous f) (hf_deriv : ∀ s ≥ T₀, HasDerivAt f (f' s) s)
    (hf_bdd : ∀ s ≥ T₀, f s ≤ U) (hpos : ∀ s ≥ T₀, f s < m → c ≤ f' s) :
    ∃ T₁ ≥ T₀, ∀ t ≥ T₁, m ≤ f t := by
  obtain ⟨T₁, hT₁, hle⟩ := eventually_le_of_deriv_neg (f := fun s ↦ -f s)
    (f' := fun s ↦ -f' s) (T₀ := T₀) (L := -U) (M := -m) hc hf_cont.neg
    (fun s hs ↦ (hf_deriv s hs).neg) (fun s hs ↦ neg_le_neg (hf_bdd s hs))
    fun s hs hm ↦ neg_le_neg (hpos s hs (by linarith))
  exact ⟨T₁, hT₁, fun t ht ↦ by linarith [hle t ht]⟩

/-- Above the threshold (`0 < γ`, `γ < β`), every trajectory starting in `stateSet \ basinAs β γ`
converges to the endemic equilibrium `(1, 1 - γ / β)`. -/
theorem tendsto_above_threshold_compl_basinAs {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet \ basinAs β γ) :
    Tendsto (sol β γ p₀) atTop (𝓝 (1, 1 - γ / β)) := by
  have hβ : 0 < β := hγ.trans hγβ
  have hdiv1 : γ / β < 1 := (div_lt_one hβ).mpr hγβ
  let yStar : ℝ := 1 - γ / β
  have hyStar_pos : 0 < yStar := sub_pos.mpr hdiv1
  have hyStar_mul : β * yStar = β - γ := by
    dsimp [yStar]
    rw [mul_sub, mul_one, mul_div_cancel₀ γ hβ.ne']
  have hy₀_pos : 0 < p₀.2 :=
    lt_of_le_of_ne hp₀.1.1 fun h ↦ hp₀.2 ⟨hp₀.1, Or.inr h.symm⟩
  have hy_pos : ∀ t ≥ 0, 0 < (sol β γ p₀ t).2 := fun _ ht ↦
    sol_snd_pos hγ hp₀.1 hy₀_pos ht
  have hex_t0 : ∃ t₀ ≥ 0, γ / β < (sol β γ p₀ t₀).1 := by
    by_cases hgt : γ / β < p₀.1
    · exact ⟨0, le_rfl, by simpa using hgt⟩
    · have hp₀_div : p₀.1 ≤ γ / β := not_lt.mp hgt
      have hx₀_lt1 : p₀.1 < 1 := hp₀_div.trans_lt hdiv1
      have hy₀_gt : levelCurve β γ 0 p₀.1 < p₀.2 := by
        by_contra hle
        exact hp₀.2 ⟨hp₀.1, Or.inl ⟨hp₀_div, not_lt.mp hle⟩⟩
      have hH_gt : invariantH β γ (γ / β) 0 < invariantH β γ p₀.1 p₀.2 := by
        rw [← add_zero (invariantH β γ (γ / β) 0), ← invariantH_levelCurve hγ hγβ 0 hx₀_lt1]
        exact strictMono_invariantH_snd hβ hx₀_lt1 hy₀_gt
      by_contra hnot
      have hx_le : ∀ t ≥ 0, (sol β γ p₀ t).1 ≤ γ / β :=
        fun t ht ↦ not_lt.mp fun h ↦ hnot ⟨t, ht, h⟩
      obtain ⟨x_inf, hx_inf_mem, hlim⟩ := tendsto_of_fst_le_div hβ hγ hp₀.1 hx_le
      have hx_inf_lt1 : x_inf < 1 :=
        (hx_inf_mem.2.trans (min_le_right 1 (γ / β))).trans_lt hdiv1
      have hH_inf := invariantH_tendsto_zero_eq hβ hγ hp₀.1 hx₀_lt1 hx_inf_lt1 hlim
      linarith [invariantH_zero_le_at_div hγ hγβ x_inf hx_inf_lt1]
  obtain ⟨t₀, ht₀, hxt₀⟩ := hex_t0
  let η₀ : ℝ := min (sol β γ p₀ t₀).2 ((sol β γ p₀ t₀).1 - γ / β)
  have hη₀ : 0 < η₀ := lt_min (hy_pos t₀ ht₀) (sub_pos.mpr hxt₀)
  have hy_ge_eta : ∀ t ≥ t₀, η₀ ≤ (sol β γ p₀ t).2 := by
    intro t ht
    have hle : -(sol β γ p₀ t).2 ≤ -η₀ := by
      refine le_of_le_of_deriv_neg (f := fun s ↦ -(sol β γ p₀ s).2)
        (f' := fun s ↦ -(normField β γ (sol β γ p₀ s)).2) (M := -η₀) ht
        (contDiff_sol β γ p₀).continuous.snd.neg.continuousOn
        (fun s hs ↦ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_sol_of_mem_stateSet hγ hp₀.1 (ht₀.trans hs.1.le))).neg)
        (neg_le_neg (min_le_left _ _)) fun s hs hlt ↦ ?_
      have hxs_ge : (sol β γ p₀ t₀).1 ≤ (sol β γ p₀ s).1 :=
        monotoneOn_fst_of_mem_stateSet hγ hp₀.1 ht₀ (ht₀.trans hs.1.le) hs.1.le
      have hgap : 0 < (sol β γ p₀ s).1 - (sol β γ p₀ s).2 - γ / β := by
        have hle_diff : η₀ ≤ (sol β γ p₀ t₀).1 - γ / β := min_le_right _ _
        linarith
      have hrate : 0 < β * ((sol β γ p₀ s).1 - (sol β γ p₀ s).2) - γ := by
        have hmul := mul_pos hβ hgap
        rw [mul_sub, mul_div_cancel₀ γ hβ.ne'] at hmul
        exact hmul
      rw [normField_snd_eq]
      exact neg_neg_of_pos (mul_pos hrate (hy_pos s (ht₀.trans hs.1.le)))
    linarith
  have hx_lim : Tendsto (fun t ↦ (sol β γ p₀ t).1) atTop (𝓝 1) := by
    have h1sub_le : ∀ t ≥ t₀, 1 - (sol β γ p₀ t).1 ≤
        (1 - p₀.1) * Real.exp (-η₀ * (t - t₀)) := by
      intro t ht
      have ht_ge0 : 0 ≤ t := ht₀.trans ht
      have hloc := ((isGlobalForwardODESol_sol (β := β) hγ hp₀.1).mono_domain
        (subset_univ _)).restrict_Icc ht_ge0
      rw [one_sub_fst_eq_mul_exp_of_localSol hloc t ⟨ht_ge0, le_rfl⟩]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sub_nonneg.mpr hp₀.1.2.2)
      have hcont : ContinuousOn (fun s ↦ -(sol β γ p₀ s).2) (Icc 0 t) :=
        (contDiff_sol β γ p₀).continuous.snd.neg.continuousOn
      have hint1 : IntervalIntegrable (fun s ↦ -(sol β γ p₀ s).2) volume 0 t₀ :=
        (hcont.mono (Icc_subset_Icc_right ht)).intervalIntegrable_of_Icc ht₀
      have hint2 : IntervalIntegrable (fun s ↦ -(sol β γ p₀ s).2) volume t₀ t :=
        (hcont.mono (Icc_subset_Icc_left ht₀)).intervalIntegrable_of_Icc ht
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hpart1 : ∫ s in 0..t₀, -(sol β γ p₀ s).2 ≤ 0 := by
        simpa using intervalIntegral.integral_mono_on ht₀ hint1
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 t₀)
          fun s hs ↦ neg_nonpos.mpr (sol_mem_stateSet hγ hp₀.1 hs.1).1
      have hpart2 : ∫ s in t₀..t, -(sol β γ p₀ s).2 ≤ -η₀ * (t - t₀) := by
        simpa [mul_comm] using intervalIntegral.integral_mono_on ht hint2
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ -η₀) volume t₀ t)
          fun s hs ↦ neg_le_neg (hy_ge_eta s hs.1)
      linarith
    have hexp_lim : Tendsto (fun t : ℝ ↦ (1 - p₀.1) * Real.exp (-η₀ * (t - t₀)))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
      have hlin : Tendsto (fun t : ℝ ↦ -η₀ * (t - t₀)) atTop atBot := by
        have hneg : Tendsto (fun t : ℝ ↦ -(η₀ * (t - t₀))) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (hsub.const_mul_atTop hη₀)
        simpa [neg_mul] using hneg
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (1 - p₀.1)
    have h1sub_lim : Tendsto (fun t ↦ 1 - (sol β γ p₀ t).1) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
        ((eventually_ge_atTop t₀).mono fun t ht ↦
          sub_nonneg.mpr (sol_mem_stateSet hγ hp₀.1 (ht₀.trans ht)).2.2)
        ((eventually_ge_atTop t₀).mono h1sub_le)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1sub_lim
  have hy_lim : Tendsto (fun t ↦ (sol β γ p₀ t).2) atTop (𝓝 yStar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min (ε / 3) (min (yStar / 2) (η₀ / 2))
    have hδ : 0 < δ := lt_min (by positivity) (lt_min (half_pos hyStar_pos) (half_pos hη₀))
    have hδ_eps : 2 * δ < ε := by linarith [min_le_left (ε / 3) (min (yStar / 2) (η₀ / 2))]
    have hc_pos : 0 < β * δ * η₀ := mul_pos (mul_pos hβ hδ) hη₀
    have hy_deriv : ∀ s ≥ 0, HasDerivAt (fun t ↦ (sol β γ p₀ t).2)
        ((normField β γ (sol β γ p₀ s)).2) s :=
      fun s hs ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_sol_of_mem_stateSet hγ hp₀.1 hs)
    obtain ⟨T₁, hT₁, hy_up⟩ := eventually_le_of_deriv_neg
      (f := fun t ↦ (sol β γ p₀ t).2) (f' := fun t ↦ (normField β γ (sol β γ p₀ t)).2)
      (T₀ := t₀) (L := 0) (M := yStar + δ) hc_pos (contDiff_sol β γ p₀).continuous.snd
      (fun s hs ↦ hy_deriv s (ht₀.trans hs))
      (fun s hs ↦ (sol_mem_stateSet hγ hp₀.1 (ht₀.trans hs)).1)
      fun s hs hgt ↦ by
        have hxs_le1 := (sol_mem_stateSet (β := β) hγ hp₀.1 (ht₀.trans hs)).2.2
        have h2 : β * ((sol β γ p₀ s).1 - (sol β γ p₀ s).2) ≤ β * (1 - (yStar + δ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hβ.le
        have hrate : β * ((sol β γ p₀ s).1 - (sol β γ p₀ s).2) - γ ≤ -(β * δ) := by linarith
        have hys_ge : η₀ ≤ (sol β γ p₀ s).2 := hy_ge_eta s hs
        rw [normField_snd_eq]
        nlinarith [mul_pos hβ hδ]
    obtain ⟨T₂, hx_near⟩ :=
      ((eventually_ge_atTop t₀).and
        (hx_lim.eventually (Metric.ball_mem_nhds 1 hδ))).exists_forall_of_atTop
    have hT₂_t0 : t₀ ≤ T₂ := (hx_near T₂ le_rfl).1
    obtain ⟨T₃, hT₃, hy_low⟩ := eventually_ge_of_deriv_pos
      (f := fun t ↦ (sol β γ p₀ t).2) (f' := fun t ↦ (normField β γ (sol β γ p₀ t)).2)
      (T₀ := T₂) (U := 1) (m := yStar - 2 * δ) hc_pos (contDiff_sol β γ p₀).continuous.snd
      (fun s hs ↦ hy_deriv s (ht₀.trans (hT₂_t0.trans hs)))
      (fun s hs ↦ by
        have hmem := sol_mem_stateSet (β := β) hγ hp₀.1 (ht₀.trans (hT₂_t0.trans hs))
        exact hmem.2.1.trans hmem.2.2)
      fun s hs hlt ↦ by
        have hball := (hx_near s hs).2
        rw [Real.dist_eq] at hball
        have hxs_ge : 1 - δ ≤ (sol β γ p₀ s).1 := by linarith [(abs_lt.mp hball).1]
        have h2 : β * ((1 - δ) - (yStar - 2 * δ)) ≤
            β * ((sol β γ p₀ s).1 - (sol β γ p₀ s).2) :=
          mul_le_mul_of_nonneg_left (by linarith) hβ.le
        have hrate : β * δ ≤ β * ((sol β γ p₀ s).1 - (sol β γ p₀ s).2) - γ := by linarith
        have hys_ge : η₀ ≤ (sol β γ p₀ s).2 := hy_ge_eta s (hT₂_t0.trans hs)
        rw [normField_snd_eq]
        nlinarith [mul_pos hβ hδ]
    refine ⟨max T₁ T₃, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy_low t ((le_max_right T₁ T₃).trans ht)],
      by linarith [hy_up t ((le_max_left T₁ T₃).trans ht)]⟩
  exact hx_lim.prodMk_nhds hy_lim

end AboveThreshold

/-! ## 4. Global Forward ODE Solution Formulations -/

section GlobalODESolutions

private lemma tendsto_of_eqOn_Ici {p q : ℝ → ℝ × ℝ} {L : Filter (ℝ × ℝ)}
    (heq : EqOn p q (Ici 0)) (hq : Tendsto q atTop L) :
    Tendsto p atTop L :=
  hq.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (heq ht).symm)

/-- Global forward ODE formulation of below/at-threshold convergence (`0 < β`, `0 < γ`, `β ≤ γ`)
for `p₀.1 < 1` and `β < γ ∨ 1 ≤ β ∨ invariantH β γ p₀.1 p₀.2 < 0`. -/
theorem isGlobalForwardODESol_tendsto_below_threshold {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hle : β ≤ γ) {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (normField β γ) stateSet p₀ p) (hx₀ : p₀.1 < 1)
    (hreg : β < γ ∨ 1 ≤ β ∨ invariantH β γ p₀.1 p₀.2 < 0) :
    ∃ xStar ∈ Ico 0 1, (xStar, 0) ∈ stateSet ∧ p₀.1 ≤ xStar ∧
      invariantH β γ xStar 0 = invariantH β γ p₀.1 p₀.2 ∧
      (∀ x' ∈ Ico 0 1, invariantH β γ x' 0 = invariantH β γ p₀.1 p₀.2 → x' = xStar) ∧
      Tendsto p atTop (𝓝 (xStar, 0)) := by
  have hp₀ : p₀ ∈ stateSet := hp.apply_zero ▸ hp.mem_domain le_rfl
  obtain ⟨xStar, hxStar, hstate, hx_le, hH, huniq, hlim⟩ :=
    tendsto_below_threshold_unique hβ hγ hle hp₀ hx₀ hreg
  exact ⟨xStar, hxStar, hstate, hx_le, hH, huniq,
    tendsto_of_eqOn_Ici (eq_sol_of_isGlobalForwardODESol_stateSet hγ hp₀ hp) hlim⟩

/-- Global forward ODE formulation at the threshold `β = γ < 1` (`0 < γ`) for `p₀.1 < 1` and
`0 ≤ invariantH γ γ p₀.1 p₀.2`. -/
theorem isGlobalForwardODESol_tendsto_at_threshold_ge_zero {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (normField γ γ) stateSet p₀ p) (hx₀ : p₀.1 < 1)
    (hH : 0 ≤ invariantH γ γ p₀.1 p₀.2) :
    Tendsto p atTop (𝓝 (1, 0)) := by
  have hp₀ : p₀ ∈ stateSet := hp.apply_zero ▸ hp.mem_domain le_rfl
  exact tendsto_of_eqOn_Ici (eq_sol_of_isGlobalForwardODESol_stateSet hγ hp₀ hp)
    (tendsto_at_threshold_lt_one_ge_zero hγ hγ1 hp₀ hx₀ hH)

/-- Global forward ODE formulation of below/at-threshold convergence (`0 < β`, `0 < γ`, `β ≤ γ`)
for `p₀.1 = 1`. -/
theorem isGlobalForwardODESol_tendsto_below_threshold_one {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hle : β ≤ γ) {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (normField β γ) stateSet p₀ p) (hx₀ : p₀.1 = 1) :
    Tendsto p atTop (𝓝 (1, 0)) := by
  have hp₀ : p₀ ∈ stateSet := hp.apply_zero ▸ hp.mem_domain le_rfl
  exact tendsto_of_eqOn_Ici (eq_sol_of_isGlobalForwardODESol_stateSet hγ hp₀ hp)
    (tendsto_below_threshold_one hβ hγ hle hp₀ hx₀)

/-- Global forward ODE formulation of above-threshold convergence (`0 < γ`, `γ < β`) inside the
attracting set `basinAs β γ`. -/
theorem isGlobalForwardODESol_tendsto_above_threshold_basinAs {β γ : ℝ} (hγ : 0 < γ)
    (hγβ : γ < β) {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (normField β γ) stateSet p₀ p) (hp₀ : p₀ ∈ basinAs β γ) :
    ∃ xStar ∈ Icc p₀.1 1,
      (xStar, 0) ∈ stateSet ∧
      (p₀.2 = 0 → xStar = p₀.1) ∧
      (0 < p₀.2 → xStar ∈ Ioc p₀.1 (γ / β) ∧
        invariantH β γ xStar 0 = invariantH β γ p₀.1 p₀.2 ∧
        ∀ x' ∈ Ico 0 1, invariantH β γ x' 0 = invariantH β γ p₀.1 p₀.2 → xStar ≤ x') ∧
      Tendsto p atTop (𝓝 (xStar, 0)) := by
  obtain ⟨xStar, hxStar, hstate, h0, hpos, hlim⟩ := tendsto_above_threshold_basinAs hγ hγβ hp₀
  exact ⟨xStar, hxStar, hstate, h0, hpos,
    tendsto_of_eqOn_Ici (eq_sol_of_isGlobalForwardODESol_stateSet hγ hp₀.1 hp) hlim⟩

/-- Global forward ODE formulation of above-threshold convergence (`0 < γ`, `γ < β`) outside
`basinAs β γ` to the endemic equilibrium `(1, 1 - γ / β)`. -/
theorem isGlobalForwardODESol_tendsto_above_threshold_compl_basinAs {β γ : ℝ} (hγ : 0 < γ)
    (hγβ : γ < β) {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (normField β γ) stateSet p₀ p)
    (hp₀ : p₀ ∈ stateSet \ basinAs β γ) :
    Tendsto p atTop (𝓝 (1, 1 - γ / β)) := by
  exact tendsto_of_eqOn_Ici (eq_sol_of_isGlobalForwardODESol_stateSet hγ hp₀.1 hp)
    (tendsto_above_threshold_compl_basinAs hγ hγβ hp₀)

/-- Non-vacuity benchmark witnesses showing that above-threshold subcritical states
(`basinAs 2 1` with `0 < y`), supercritical states (`stateSet \ basinAs 2 1`), and the
threshold boundary regime (`β = γ = 1 / 2`, `x₀ < 1`, `0 ≤ invariantH γ γ x₀ y₀`) are all
inhabited by concrete non-degenerate points of `stateSet`. -/
theorem exists_nondegenerate_regime_witnesses :
    ((1 / 4 : ℝ), (1 / 8 : ℝ)) ∈ basinAs 2 1 ∧
      ((1 / 2 : ℝ), (1 / 4 : ℝ)) ∈ stateSet \ basinAs 2 1 ∧
      ((3 / 4 : ℝ), (3 / 4 : ℝ)) ∈ stateSet ∧
      0 < invariantH (1 / 2) (1 / 2) (3 / 4) (3 / 4) := by
  have hstate1 : ((1 / 4 : ℝ), (1 / 8 : ℝ)) ∈ stateSet := ⟨by norm_num, by norm_num, by norm_num⟩
  have hstate2 : ((1 / 2 : ℝ), (1 / 4 : ℝ)) ∈ stateSet := ⟨by norm_num, by norm_num, by norm_num⟩
  have hstate3 : ((3 / 4 : ℝ), (3 / 4 : ℝ)) ∈ stateSet := ⟨by norm_num, by norm_num, by norm_num⟩
  have rpow_neg_nat : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → a ^ (-(n : ℝ)) = (a ^ n)⁻¹ :=
    fun a n ha ↦ by rw [Real.rpow_neg ha, Real.rpow_natCast]
  have hlc1 : levelCurve 2 1 0 (1 / 4) = 1 / 8 := by
    symm
    rw [← invariantH_eq_iff_eq_levelCurve_of_lt (by norm_num) (by norm_num) (by norm_num),
      invariantH_ne_one (by norm_num), invariantH_ne_one (by norm_num)]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      show (1 : ℝ) - 2 = -((1 : ℕ) : ℝ) by norm_num,
      rpow_neg_nat _ 2 (by norm_num), rpow_neg_nat _ 1 (by norm_num),
      rpow_neg_nat _ 2 (by norm_num), rpow_neg_nat _ 1 (by norm_num)]
    norm_num
  have hlc2 : levelCurve 2 1 0 (1 / 2) = 0 := by
    simpa using levelCurve_zero_at_div (β := 2) (γ := 1) (by norm_num) (by norm_num)
  have hH3 : invariantH (1 / 2) (1 / 2) (3 / 4) (3 / 4) = 1 := by
    rw [invariantH_ne_one (by norm_num)]
    have hbase : (1 - (3 / 4 : ℝ)) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
    have hsqrt : (1 - (3 / 4 : ℝ)) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [hbase, ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        Real.rpow_one]
    have hinv_sqrt : (1 - (3 / 4 : ℝ)) ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [hbase, ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (-(1 / 2)) = -1 by norm_num,
        Real.rpow_neg (by norm_num), Real.rpow_one]
      norm_num
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hinv_sqrt, hsqrt]
    norm_num
  refine ⟨⟨hstate1, Or.inl ⟨by norm_num, by rw [hlc1]⟩⟩,
    ⟨hstate2, ?_⟩, hstate3, by rw [hH3]; exact zero_lt_one⟩
  rintro ⟨_, ⟨_, hle⟩ | heq⟩
  · rw [hlc2] at hle
    norm_num at hle
  · norm_num at heq

end GlobalODESolutions

end Papers.arxiv_2607_25586
