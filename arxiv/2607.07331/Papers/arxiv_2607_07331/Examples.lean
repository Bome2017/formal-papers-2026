module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Lorenzetti, George Weiss, "The
   strong stability of the Perron-Frobenius semigroup and almost global attractivity",
   arXiv:2607.07331 (arXiv:2607.07331v1), https://arxiv.org/abs/2607.07331, DOI:
   https://doi.org/10.1016/j.sysconle.2025.106029. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2607_07331.MainTheorem

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal

/-!
# One-Dimensional Nonlinear Cubic Examples (Examples 1 and 2)

This module formalizes Examples 1 and 2 of Pietro Lorenzetti and George Weiss, *"The strong
stability of the Perron-Frobenius semigroup and almost global attractivity"*
(`arXiv:2607.07331v1`), under standard Lean axioms.

## Main declarations

- **Coordinate identification & ODE curve helpers**:
  `Papers.arxiv_2607_07331.finOneEquiv`,
  `Papers.arxiv_2607_07331.mem_flowInterval_and_flow_eq_Ioo`,
  `Papers.arxiv_2607_07331.flow_eq_of_hasDerivAt_univ`,
  `Papers.arxiv_2607_07331.flowInterval_eq_Iio_of_blowup`,
  `Papers.arxiv_2607_07331.convergesToSet_of_tendsto_mem`
- **Example 1 ($\dot{x} = x^3 - x$, finite escape & strong stability)**:
  `Papers.arxiv_2607_07331.cubicEscapeField`,
  `Papers.arxiv_2607_07331.flow_cubicEscapeField_of_pos`,
  `Papers.arxiv_2607_07331.convergesToSet_cubicEscapeField_singleton_zero`,
  `Papers.arxiv_2607_07331.mem_flowDomainSlice_cubicEscapeField_two_iff`,
  `Papers.arxiv_2607_07331.isInvariantSet_cubicEscapeField_image_Icc`,
  `Papers.arxiv_2607_07331.ae_bddAbove_or_convergesToSet_cubicEscapeField_image_Icc`,
  `Papers.arxiv_2607_07331.isStronglyStable_cubicEscapeField_image_Icc`,
  `Papers.arxiv_2607_07331.not_isAlmostForwardComplete_cubicEscapeField`,
  `Papers.arxiv_2607_07331.det_fderiv_flow_neg_cubicEscapeField`
- **Example 2 ($\dot{x} = -x^3 + x$, bistable attractors & Lyapunov stability)**:
  `Papers.arxiv_2607_07331.bistableCubicField`,
  `Papers.arxiv_2607_07331.isForwardComplete_bistableCubicField`,
  `Papers.arxiv_2607_07331.isAlmostGlobalAttractor_bistableCubicField_twoPoint`,
  `Papers.arxiv_2607_07331.isLyapunovStable_bistableCubicField_twoPoint`,
  `Papers.arxiv_2607_07331.isGlobalAttractor_bistableCubicField_threePoint`,
  `Papers.arxiv_2607_07331.not_isLyapunovStable_bistableCubicField_threePoint`

## Source correspondence

- `art165.tex` (`arXiv:2607.07331v1`):
  - Example 1, `\label{eq:L_simple_sys}`
    (L442–455, L1120–1147): `cubicEscapeField` and associated flow, escape, Jacobian, and
    Perron–Frobenius strong-stability theorems.
  - Example 2, `\label{eq:simple_sys2}` (L566–574): `bistableCubicField`, $\Lambda_1 = \{-1, 1\}$,
    and $\Lambda_2 = \{-1, 0, 1\}$.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_07331

open Filter Function Manifold MeasureTheory Metric Set TauCeti TauCeti.Semigroups ODE
open scoped ContDiff Manifold Topology ENNReal NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev EucM (n : ℕ) := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-! ### 0. Coordinate Identification and Maximal Integral Curve Helpers -/

/-- Canonical continuous linear equivalence between $\mathbb{R}$ and $\mathbb{R}^1$. -/
def finOneEquiv : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm

/-- Unfolding equation for `finOneEquiv`. -/
theorem finOneEquiv_def : finOneEquiv = (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 1) ℝ).symm := by rfl

/-- Coordinate evaluation of `finOneEquiv` at index `0`. -/
@[simp, grind =] theorem finOneEquiv_apply_zero (r : ℝ) : finOneEquiv r 0 = r := by rfl

/-- Inverse of `finOneEquiv` evaluates at coordinate `0`. -/
@[simp, grind =] theorem finOneEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    finOneEquiv.symm x = x 0 := by rfl

private theorem norm_finOneEquiv (r : ℝ) : ‖finOneEquiv r‖ = |r| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]

private theorem dist_finOneEquiv (r s : ℝ) : dist (finOneEquiv r) (finOneEquiv s) = |r - s| := by
  rw [dist_eq_norm, ← map_sub, norm_finOneEquiv]

/-- If $\gamma$ solves $\dot{\gamma} = f(\gamma)$ on $(a, b) \ni 0$ with $\gamma(0) = x_0$, then
$(a, b) \subseteq I_{x_0}$ and $\phi_t(x_0) = \gamma(t)$ for every $t \in (a, b)$. -/
theorem mem_flowInterval_and_flow_eq_Ioo {n : ℕ} {f : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f) {x₀ : EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h0 : γ 0 = x₀)
    (hd : ∀ s ∈ Ioo a b, HasDerivAt γ (f (γ s)) s) {t : ℝ} (ht : t ∈ Ioo a b) :
    t ∈ flowInterval f x₀ ∧ flow f t x₀ = γ t := by
  have hγ : IsMIntegralCurveOn (I := EucM n) γ f (Ioo a b) :=
    (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn (v := (f : (x : Euc n) →
      TangentSpace (EucM n) x))).mpr fun s hs ↦ (hd s hs).hasDerivWithinAt
  exact ⟨mem_flowInterval.mpr ((mem_flowDomain (I := EucM n)).mpr
      (hγ.subset_maximalIntegralCurveInterval ⟨ha, hb⟩ h0 ht)), (flow_apply f t x₀).trans
    ((flowOf_apply (I := EucM n) f t x₀).trans (hγ.eqOn_maximalIntegralCurve
      (contMDiff_vectorSpace_iff_contDiff.mpr hf) ⟨ha, hb⟩ h0 ht))⟩

/-- If $\gamma : \mathbb{R} \to \mathbb{R}^n$ solves $\dot{\gamma} = f(\gamma)$ on all of
$\mathbb{R}$ with $\gamma(0) = x_0$, then $I_{x_0} = \mathbb{R}$ and $\phi_t(x_0) = \gamma(t)$ for
all $t \in \mathbb{R}$. -/
theorem flow_eq_of_hasDerivAt_univ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f) {x₀ : EuclideanSpace ℝ (Fin n)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h0 : γ 0 = x₀) (hd : ∀ s, HasDerivAt γ (f (γ s)) s) :
    flowInterval f x₀ = univ ∧ ∀ t, flow f t x₀ = γ t := by
  have hall (t : ℝ) := mem_flowInterval_and_flow_eq_Ioo hf
    (lt_of_le_of_lt (min_le_left (-1) (t - 1)) (by norm_num))
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 (t + 1))) h0 (fun s _ ↦ hd s)
    ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith),
      lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
  exact ⟨eq_univ_of_forall fun t ↦ (hall t).1, fun t ↦ (hall t).2⟩

/-- If $\gamma$ solves $\dot{\gamma} = f(\gamma)$ on $(-\infty, T)$ ($T > 0$) with $\gamma(0) = x_0$
and $\|\gamma(s)\| \to \infty$ as $s \to T^-$, then $I_{x_0} = (-\infty, T)$ and
$\phi_t(x_0) = \gamma(t)$ for all $t < T$. -/
theorem flowInterval_eq_Iio_of_blowup {n : ℕ} {f : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f) {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hT : 0 < T) {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h0 : γ 0 = x₀)
    (hd : ∀ s < T, HasDerivAt γ (f (γ s)) s) (hblow : Tendsto (fun s ↦ ‖γ s‖) (𝓝[<] T) atTop) :
    flowInterval f x₀ = Iio T ∧ ∀ t < T, flow f t x₀ = γ t := by
  have hsub (t : ℝ) (ht : t < T) := mem_flowInterval_and_flow_eq_Ioo hf
    (lt_of_le_of_lt (min_le_left (-1) (t - 1)) (by norm_num)) hT h0 (fun s hs ↦ hd s hs.2)
    ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith), ht⟩
  have hnotT : T ∉ flowInterval f x₀ := fun hmem ↦ by
    have hcont : ContinuousAt (fun s ↦ ‖flow f s x₀‖) T := continuous_norm.continuousAt.comp
      ((mdifferentiableAt_flowOf (contMDiff_vectorSpace_iff_contDiff.mpr hf)
        (mem_flowInterval.mp hmem)).continuousAt.congr
        (Filter.Eventually.of_forall fun s ↦ (flow_apply f s x₀).symm))
    have heq : (fun s ↦ ‖flow f s x₀‖) =ᶠ[𝓝[<] T] fun s ↦ ‖γ s‖ :=
      eventually_nhdsWithin_of_forall fun s hs ↦ congrArg Norm.norm (hsub s hs).2
    exact absurd hblow (((hcont.mono_left nhdsWithin_le_nhds).congr' heq).not_tendsto
      (disjoint_nhds_atTop _))
  exact ⟨Subset.antisymm (fun t ht ↦ by_contra fun hge ↦ hnotT ((ordConnected_flowInterval f
    x₀).out (zero_mem_flowInterval hf x₀) ht ⟨hT.le, not_lt.mp hge⟩)) fun t ht ↦ (hsub t ht).1,
    fun t ht ↦ (hsub t ht).2⟩

private theorem tendsto_mul_inv_atTop_nhdsLT {c T : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : Continuous g) (hgT : g T = 0) (hpos : ∀ s < T, 0 < g s) :
    Tendsto (fun s ↦ c * (g s)⁻¹) (𝓝[<] T) atTop :=
  Tendsto.const_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((hg.tendsto' T 0 hgT).mono_left
      nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall hpos)))

/-- If a forward trajectory starting at $x_0$ exists on $[0, \infty)$ and converges to a point
$p \in \Lambda$, then $x_0$ converges to $\Lambda$. -/
theorem convergesToSet_of_tendsto_mem {n : ℕ} {f : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)} {Λ : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ Λ) (hdom : ∀ t ≥ 0, t ∈ flowInterval f x₀)
    (hlim : Tendsto (fun t ↦ flow f t x₀) atTop (𝓝 p)) : ConvergesToSet f Λ x₀ :=
  (convergesToSet_iff_infDist ⟨p, hp⟩).mpr ⟨hdom, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (tendsto_iff_dist_tendsto_zero.mp hlim) (fun _ ↦ infDist_nonneg)
    (fun _ ↦ infDist_le_dist_of_mem hp)⟩

/-! ### 1. Example 1: One-Dimensional Cubic Escape System $\dot{x} = x^3 - x$ -/

private def cubicDenom (α x₀ t : ℝ) : ℝ := (1 - x₀ ^ 2) * Real.exp (2 * α * t) + x₀ ^ 2

private def cubicCurve (α x₀ t : ℝ) : ℝ := x₀ / Real.sqrt (cubicDenom α x₀ t)

private theorem hasDerivAt_cubicCurve (α x₀ t : ℝ) (hpos : 0 < cubicDenom α x₀ t) :
    HasDerivAt (cubicCurve α x₀) (α * ((cubicCurve α x₀ t) ^ 3 - cubicCurve α x₀ t)) t := by
  have hden : HasDerivAt (cubicDenom α x₀) ((1 - x₀ ^ 2) * (Real.exp (2 * α * t) * (2 * α))) t :=
    ((((hasDerivAt_id t).const_mul (2 * α) |>.congr_deriv (mul_one _)).exp).const_mul
      (1 - x₀ ^ 2)).add_const (x₀ ^ 2)
  have hsp : 0 < Real.sqrt (cubicDenom α x₀ t) := Real.sqrt_pos.mpr hpos
  refine ((hasDerivAt_const t x₀).fun_div (HasDerivAt.sqrt hden hpos.ne') hsp.ne').congr_deriv ?_
  simp only [cubicCurve, zero_mul, zero_sub]; have hsq := Real.sq_sqrt hpos.le
  set r := Real.sqrt (cubicDenom α x₀ t); field_simp [hsp.ne']; rw [hsq]; dsimp [cubicDenom]; ring

/-- Vector field $f(x) = x^3 - x$ on $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`). -/
def cubicEscapeField : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun x ↦ finOneEquiv ((x 0) ^ 3 - x 0)

/-- Unfolding equation for `cubicEscapeField`. -/
theorem cubicEscapeField_def : cubicEscapeField = fun x ↦ finOneEquiv ((x 0) ^ 3 - x 0) := by rfl

/-- Coordinate evaluation of `cubicEscapeField`. -/
@[simp, grind =] theorem cubicEscapeField_apply (x : EuclideanSpace ℝ (Fin 1)) :
    cubicEscapeField x = finOneEquiv ((x 0) ^ 3 - x 0) := by rfl

/-- Smoothness ($C^1$) of the cubic escape vector field $f(x) = x^3 - x$. -/
theorem contDiff_cubicEscapeField : ContDiff ℝ 1 cubicEscapeField :=
  finOneEquiv.contDiff.comp ((finOneEquiv.symm.contDiff.pow 3).sub finOneEquiv.symm.contDiff)

private theorem hasDerivAt_finOne_cubicEscape (x₀ t : ℝ) (hpos : 0 < cubicDenom 1 x₀ t) :
    HasDerivAt (fun s ↦ finOneEquiv (cubicCurve 1 x₀ s))
      (cubicEscapeField (finOneEquiv (cubicCurve 1 x₀ t))) t := by
  simpa [Function.comp_def] using finOneEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_cubicCurve 1 x₀ t hpos)

private theorem cubicDenom_pos_of_abs_le_one (α : ℝ) {x₀ : ℝ} (hx₀ : |x₀| ≤ 1) (t : ℝ) :
    0 < cubicDenom α x₀ t := by
  rcases eq_or_lt_of_le (by rw [← sq_abs]; nlinarith [abs_nonneg x₀] : x₀ ^ 2 ≤ 1) with h | h
  · rw [cubicDenom, h]; norm_num
  · dsimp [cubicDenom]; nlinarith [Real.exp_pos (2 * α * t), sq_nonneg x₀]

private theorem cubicDenom_pos_iff_of_one_lt_abs {x₀ : ℝ} (hx₀ : 1 < |x₀|) (s : ℝ) :
    0 < cubicDenom 1 x₀ s ↔ s < (1 / 2 : ℝ) * Real.log (x₀ ^ 2 / (x₀ ^ 2 - 1)) := by
  have hsub : 0 < x₀ ^ 2 - 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x₀]
  have hdiv : 0 < x₀ ^ 2 / (x₀ ^ 2 - 1) := div_pos (by linarith) hsub
  have h1 : 0 < cubicDenom 1 x₀ s ↔ (x₀ ^ 2 - 1) * Real.exp (2 * 1 * s) < x₀ ^ 2 := by
    dsimp [cubicDenom]; constructor <;> intro h <;> linarith
  rw [h1, ← lt_div_iff₀' hsub]; nth_rw 1 [← Real.exp_log hdiv]
  rw [Real.exp_lt_exp]; constructor <;> intro h <;> linarith

/-- For $|x_0| \le 1$, the maximal solution interval of $\dot{x} = x^3 - x$ is $\mathbb{R}$, with
explicit closed-form solution $\phi_t(x_0) = x_0 / \sqrt{(1 - x_0^2)e^{2t} + x_0^2}$. -/
theorem flowInterval_cubicEscapeField_of_abs_le_one {x₀ : ℝ} (hx₀ : |x₀| ≤ 1) :
    flowInterval cubicEscapeField (finOneEquiv x₀) = univ ∧ ∀ t : ℝ,
      flow cubicEscapeField t (finOneEquiv x₀) =
        finOneEquiv (x₀ / Real.sqrt ((1 - x₀ ^ 2) * Real.exp (2 * t) + x₀ ^ 2)) := by
  simpa only [cubicCurve, cubicDenom, mul_one] using flow_eq_of_hasDerivAt_univ
    contDiff_cubicEscapeField (x₀ := finOneEquiv x₀)
    (γ := fun s ↦ finOneEquiv (cubicCurve 1 x₀ s)) (by simp [cubicCurve, cubicDenom]) fun s ↦
      hasDerivAt_finOne_cubicEscape x₀ s (cubicDenom_pos_of_abs_le_one 1 hx₀ s)

/-- For $|x_0| > 1$, the maximal solution interval of $\dot{x} = x^3 - x$ is
$(-\infty, \frac{1}{2}\log\frac{x_0^2}{x_0^2 - 1})$, with finite-time escape to infinity. -/
theorem flowInterval_cubicEscapeField_of_one_lt_abs {x₀ : ℝ} (hx₀ : 1 < |x₀|) :
    flowInterval cubicEscapeField (finOneEquiv x₀) =
      Iio ((1 / 2 : ℝ) * Real.log (x₀ ^ 2 / (x₀ ^ 2 - 1))) ∧
      ∀ t < (1 / 2 : ℝ) * Real.log (x₀ ^ 2 / (x₀ ^ 2 - 1)),
        flow cubicEscapeField t (finOneEquiv x₀) =
          finOneEquiv (x₀ / Real.sqrt ((1 - x₀ ^ 2) * Real.exp (2 * t) + x₀ ^ 2)) := by
  have hsub : 0 < x₀ ^ 2 - 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x₀]
  have hdiv_gt : 1 < x₀ ^ 2 / (x₀ ^ 2 - 1) := (one_lt_div hsub).mpr (by linarith)
  set T : ℝ := (1 / 2 : ℝ) * Real.log (x₀ ^ 2 / (x₀ ^ 2 - 1))
  have hden (s : ℝ) : s < T → 0 < cubicDenom 1 x₀ s :=
    (cubicDenom_pos_iff_of_one_lt_abs hx₀ s).mpr
  have hsqrt_T : Real.sqrt (cubicDenom 1 x₀ T) = 0 := by
    rw [show cubicDenom 1 x₀ T = 0 by dsimp [cubicDenom]; rw [show 2 * 1 * T =
      Real.log (x₀ ^ 2 / (x₀ ^ 2 - 1)) by dsimp [T]; ring,
      Real.exp_log (zero_lt_one.trans hdiv_gt)]; field_simp [hsub.ne']; ring, Real.sqrt_zero]
  have hcont : Continuous (fun s ↦ Real.sqrt (cubicDenom 1 x₀ s)) := Real.continuous_sqrt.comp
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id'))).add continuous_const)
  have hblow : Tendsto (fun s ↦ ‖finOneEquiv (cubicCurve 1 x₀ s)‖) (𝓝[<] T) atTop :=
    (tendsto_mul_inv_atTop_nhdsLT (zero_lt_one.trans hx₀) hcont hsqrt_T
      fun s hs ↦ Real.sqrt_pos.mpr (hden s hs)).congr' (eventually_nhdsWithin_of_forall fun s hs ↦
        by dsimp only; rw [norm_finOneEquiv, cubicCurve, abs_div,
             abs_of_pos (Real.sqrt_pos.mpr (hden s hs)), div_eq_mul_inv])
  simpa only [cubicCurve, cubicDenom, mul_one] using flowInterval_eq_Iio_of_blowup
    contDiff_cubicEscapeField (x₀ := finOneEquiv x₀)
    (mul_pos (by norm_num) (Real.log_pos hdiv_gt)) (γ := fun s ↦ finOneEquiv (cubicCurve 1 x₀ s))
    (by simp [cubicCurve, cubicDenom]) (fun s hs ↦ hasDerivAt_finOne_cubicEscape x₀ s (hden s hs))
    hblow

/-- Exact characterization of $t \in I_{x_0}$ for $\dot{x} = x^3 - x$ via positivity of
$(1 - x_0^2)e^{2t} + x_0^2$. -/
theorem mem_flowInterval_cubicEscapeField_iff (x₀ t : ℝ) :
    t ∈ flowInterval cubicEscapeField (finOneEquiv x₀) ↔
      0 < (1 - x₀ ^ 2) * Real.exp (2 * t) + x₀ ^ 2 := by
  refine (le_or_gt |x₀| 1).elim (fun hle ↦ ?_) (fun hgt ↦ ?_)
  · rw [(flowInterval_cubicEscapeField_of_abs_le_one hle).1]
    simpa [cubicDenom] using cubicDenom_pos_of_abs_le_one 1 hle t
  · rw [(flowInterval_cubicEscapeField_of_one_lt_abs hgt).1, mem_Iio]
    simpa [cubicDenom] using (cubicDenom_pos_iff_of_one_lt_abs hgt t).symm

/-- Explicit flow formula $\phi_t(x_0) = x_0 / \sqrt{(1 - x_0^2)e^{2t} + x_0^2}$ whenever
$(1 - x_0^2)e^{2t} + x_0^2 > 0$. -/
theorem flow_cubicEscapeField_of_pos {x₀ t : ℝ}
    (hpos : 0 < (1 - x₀ ^ 2) * Real.exp (2 * t) + x₀ ^ 2) :
    t ∈ flowInterval cubicEscapeField (finOneEquiv x₀) ∧
      flow cubicEscapeField t (finOneEquiv x₀) =
        finOneEquiv (x₀ / Real.sqrt ((1 - x₀ ^ 2) * Real.exp (2 * t) + x₀ ^ 2)) := by
  have ht := (mem_flowInterval_cubicEscapeField_iff x₀ t).mpr hpos
  refine ⟨ht, (le_or_gt |x₀| 1).elim
    (fun hle ↦ (flowInterval_cubicEscapeField_of_abs_le_one hle).2 t)
    fun hgt ↦ (flowInterval_cubicEscapeField_of_one_lt_abs hgt).2 t ?_⟩
  rwa [(flowInterval_cubicEscapeField_of_one_lt_abs hgt).1, mem_Iio] at ht

/-- Every trajectory starting in $(-1, 1)$ converges to $\{0\}$ under $\dot{x} = x^3 - x$. -/
theorem convergesToSet_cubicEscapeField_singleton_zero {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-1 : ℝ) 1) :
    ConvergesToSet cubicEscapeField {0} (finOneEquiv x₀) := by
  have hflow := flowInterval_cubicEscapeField_of_abs_le_one (abs_lt.mpr hx₀).le
  refine convergesToSet_of_tendsto_mem (mem_singleton 0) (fun t _ ↦ by rw [hflow.1]; trivial) ?_
  have h1 : 0 < 1 - x₀ ^ 2 := by have := abs_lt.mpr hx₀; rw [← sq_abs]; nlinarith [abs_nonneg x₀]
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt ((1 - x₀ ^ 2) * Real.exp (2 * t) + x₀ ^ 2))
      atTop atTop := Real.tendsto_sqrt_atTop.comp ((Tendsto.const_mul_atTop h1
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num)))).atTop_add
        tendsto_const_nhds)
  have hm := mul_zero x₀ ▸ (tendsto_const_nhds (x := x₀)).mul (tendsto_inv_atTop_zero.comp hsqrt)
  exact (map_zero finOneEquiv ▸ (finOneEquiv.continuous.tendsto 0).comp
    (hm.congr fun _ ↦ (div_eq_mul_inv _ _).symm)).congr fun t ↦ (hflow.2 t).symm

/-- $+1$ is an equilibrium point of $\dot{x} = x^3 - x$. -/
theorem flow_cubicEscapeField_one (t : ℝ) :
    flow cubicEscapeField t (finOneEquiv 1) = finOneEquiv 1 := by
  rw [(flowInterval_cubicEscapeField_of_abs_le_one (by norm_num : |(1 : ℝ)| ≤ 1)).2 t]; simp

/-- $-1$ is an equilibrium point of $\dot{x} = x^3 - x$. -/
theorem flow_cubicEscapeField_neg_one (t : ℝ) :
    flow cubicEscapeField t (finOneEquiv (-1)) = finOneEquiv (-1) := by
  rw [(flowInterval_cubicEscapeField_of_abs_le_one (by norm_num : |(-1 : ℝ)| ≤ 1)).2 t]; simp

/-- Every point of $[-1, 1]$ belongs to $D_t$ for all $t \in \mathbb{R}$. -/
theorem image_Icc_subset_flowDomainSlice_cubicEscapeField (t : ℝ) :
    finOneEquiv '' Icc (-1 : ℝ) 1 ⊆ flowDomainSlice cubicEscapeField t := by
  rintro _ ⟨x₀, hx₀, rfl⟩; rw [mem_flowDomainSlice,
    (flowInterval_cubicEscapeField_of_abs_le_one (abs_le.mpr hx₀)).1]; trivial

/-- Every initial condition with $|x_0| > 1$ has finite forward escape time
($\sup I_{x_0} < \infty$). -/
theorem bddAbove_flowInterval_cubicEscapeField_of_one_lt_abs {x₀ : ℝ} (hx₀ : 1 < |x₀|) :
    BddAbove (flowInterval cubicEscapeField (finOneEquiv x₀)) := by
  rw [(flowInterval_cubicEscapeField_of_one_lt_abs hx₀).1]; exact bddAbove_Iio

/-- Explicit escape-time threshold at $x_0 = 2$:
$2 \in D_t \iff t < \frac{1}{2}\log(4/3)$. -/
theorem mem_flowDomainSlice_cubicEscapeField_two_iff (t : ℝ) :
    finOneEquiv 2 ∈ flowDomainSlice cubicEscapeField t ↔ t < (1 / 2 : ℝ) * Real.log (4 / 3) := by
  rw [mem_flowDomainSlice, (flowInterval_cubicEscapeField_of_one_lt_abs
    (by norm_num : (1 : ℝ) < |2|)).1, mem_Iio]; norm_num

/-- For every $\delta \in [0, 1]$, $\Lambda = [-\delta, \delta]$ is a nonempty invariant set for
$\dot{x} = x^3 - x$. -/
theorem isInvariantSet_cubicEscapeField_image_Icc {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    (finOneEquiv '' Icc (-δ) δ).Nonempty ∧
      IsInvariantSet cubicEscapeField (finOneEquiv '' Icc (-δ) δ) := by
  refine ⟨⟨finOneEquiv 0, 0, ⟨by linarith [hδ.1], hδ.1⟩, rfl⟩, isInvariantSet_iff.mpr
    ⟨(isCompact_Icc.image finOneEquiv.continuous).isClosed, ?_⟩⟩
  rintro _ ⟨x₀, hx₀, rfl⟩ t ht0 _; have habs_δ : |x₀| ≤ δ := abs_le.mpr hx₀
  rw [(flowInterval_cubicEscapeField_of_abs_le_one (habs_δ.trans hδ.2)).2 t]
  refine ⟨x₀ / Real.sqrt ((1 - x₀ ^ 2) * Real.exp (2 * t) + x₀ ^ 2), abs_le.mp ?_, rfl⟩
  have hsq : x₀ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x₀, habs_δ.trans hδ.2]
  have hge : 1 ≤ Real.sqrt ((1 - x₀ ^ 2) * Real.exp (2 * t) + x₀ ^ 2) := by
    have hexp : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    simpa using Real.sqrt_le_sqrt (by nlinarith : 1 ≤ (1 - x₀ ^ 2) * Real.exp (2 * t) + x₀ ^ 2)
  rw [abs_div, abs_of_pos (zero_lt_one.trans_le hge)]
  exact (div_le_self (abs_nonneg x₀) hge).trans habs_δ

/-- For every $\delta \in [0, 1]$ and almost every $x \in \mathbb{R}^1$, the trajectory of
$\dot{x} = x^3 - x$ either escapes in finite time or converges to $[-\delta, \delta]$. -/
theorem ae_bddAbove_or_convergesToSet_cubicEscapeField_image_Icc {δ : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1) : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
      BddAbove (flowInterval cubicEscapeField x) ∨
        ConvergesToSet cubicEscapeField (finOneEquiv '' Icc (-δ) δ) x := by
  rw [ae_iff]; refine measure_mono_null (t := {finOneEquiv (-1), finOneEquiv 1}) (fun x hx ↦ ?_)
    (Set.Finite.measure_zero (by simp) volume)
  rw [Set.mem_ofPred_eq, not_or] at hx; obtain ⟨x₀, rfl⟩ := finOneEquiv.surjective x
  rcases lt_trichotomy |x₀| 1 with hlt | heq | hgt
  · have hc0 := convergesToSet_iff.mp
      (convergesToSet_cubicEscapeField_singleton_zero (abs_lt.mp hlt))
    have h0 : (0 : Euc 1) ∈ finOneEquiv '' Icc (-δ) δ :=
      ⟨0, ⟨by linarith [hδ.1], hδ.1⟩, map_zero finOneEquiv⟩
    exact (hx.2 (convergesToSet_iff.mpr ⟨hc0.1, tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hc0.2 (fun _ ↦ bot_le)
      (fun _ ↦ infEDist_anti (singleton_subset_iff.mpr h0))⟩)).elim
  · exact ((abs_eq (zero_le_one' ℝ)).mp heq).elim (· ▸ Or.inr rfl) (· ▸ Or.inl rfl)
  · exact (hx.1 (bddAbove_flowInterval_cubicEscapeField_of_one_lt_abs hgt)).elim

/-- For any $\delta \in [0, 1]$ and $\Lambda = [-\delta, \delta]$, the Perron-Frobenius semigroup
on $L^1(\Lambda_\varepsilon^c)$ associated to $\dot{x} = x^3 - x$ is strongly stable for every
$\varepsilon > 0$. -/
theorem isStronglyStable_cubicEscapeField_image_Icc {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    StronglyContinuousSemigroup.IsStronglyStable
      (perronFrobeniusSemigroupOnCompl contDiff_cubicEscapeField
        (isInvariantSet_attractorNeighborhood contDiff_cubicEscapeField
          (finOneEquiv '' Icc (-δ) δ) ε)).toStronglyContinuousSemigroup :=
  (almost_global_attractivity_or_escape_iff_stronglyStable contDiff_cubicEscapeField
    (isInvariantSet_cubicEscapeField_image_Icc hδ).1
    (isInvariantSet_cubicEscapeField_image_Icc hδ).2).mp
    (ae_bddAbove_or_convergesToSet_cubicEscapeField_image_Icc hδ) ε hε

/-- The cubic escape system $\dot{x} = x^3 - x$ is not almost forward complete, since $(1, \infty)$
has infinite Lebesgue measure and escapes in finite time. -/
theorem not_isAlmostForwardComplete_cubicEscapeField :
    ¬ IsAlmostForwardComplete cubicEscapeField := by
  rw [isAlmostForwardComplete_iff]; intro hnull
  let iso : ℝ ≃ₗᵢ[ℝ] Euc 1 := { finOneEquiv.toLinearEquiv with
    norm_map' := fun r ↦ (norm_finOneEquiv r).trans (Real.norm_eq_abs r).symm }
  have hvol : (volume : Measure ℝ) (Ioi (1 : ℝ)) = 0 := by
    rw [← iso.symm.measurePreserving.measure_preimage measurableSet_Ioi.nullMeasurableSet]
    refine measure_mono_null (fun x hx ↦ ?_) hnull; obtain ⟨r, rfl⟩ := finOneEquiv.surjective x
    exact bddAbove_flowInterval_cubicEscapeField_of_one_lt_abs
      ((show (1 : ℝ) < r from hx).trans_le (le_abs_self r))
  exact ENNReal.top_ne_zero (Real.volume_Ioi ▸ hvol)

/-- Explicit backward-flow Jacobian determinant $\det \frac{\partial \phi_{-t}(x)}{\partial x}$ for
$\dot{x} = x^3 - x$. -/
theorem det_fderiv_flow_neg_cubicEscapeField {x₀ t : ℝ}
    (hpos : 0 < (1 - x₀ ^ 2) * Real.exp (-2 * t) + x₀ ^ 2) :
    (fderiv ℝ (flow cubicEscapeField (-t)) (finOneEquiv x₀)).det =
      (Real.sqrt ((1 - x₀ ^ 2) * Real.exp (-2 * t) + x₀ ^ 2) -
        x₀ ^ 2 * ((1 - Real.exp (-2 * t)) /
          Real.sqrt ((1 - x₀ ^ 2) * Real.exp (-2 * t) + x₀ ^ 2))) /
        ((1 - x₀ ^ 2) * Real.exp (-2 * t) + x₀ ^ 2) := by
  let g : ℝ → ℝ := fun y ↦ (1 - y ^ 2) * Real.exp (-2 * t) + y ^ 2
  have hdg : HasDerivAt g (2 * x₀ * (1 - Real.exp (-2 * t))) x₀ :=
    ((((hasDerivAt_const x₀ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x₀)).mul_const
      (Real.exp (-2 * t))).fun_add (hasDerivAt_pow 2 x₀)).congr_deriv (by ring)
  have hsp : 0 < Real.sqrt (g x₀) := Real.sqrt_pos.mpr hpos
  have hdsqrt : HasDerivAt (fun y ↦ Real.sqrt (g y))
      (x₀ * ((1 - Real.exp (-2 * t)) / Real.sqrt (g x₀))) x₀ :=
    (HasDerivAt.sqrt hdg hpos.ne').congr_deriv (by field_simp [hsp.ne'])
  set c : ℝ := (Real.sqrt (g x₀) - x₀ ^ 2 * ((1 - Real.exp (-2 * t)) / Real.sqrt (g x₀))) / g x₀
  have hdphi : HasDerivAt (fun y ↦ y / Real.sqrt (g y)) c x₀ :=
    ((hasDerivAt_id' x₀).fun_div hdsqrt hsp.ne').congr_deriv
      (by rw [Real.sq_sqrt hpos.le]; dsimp [c]; ring)
  have hev : flow cubicEscapeField (-t) =ᶠ[𝓝 (finOneEquiv x₀)]
      fun z ↦ finOneEquiv ((finOneEquiv.symm z) / Real.sqrt (g (finOneEquiv.symm z))) := by
    filter_upwards [((isOpen_and_contDiffOn_flowDomainSlice contDiff_cubicEscapeField
      (-t)).1).mem_nhds (mem_flowDomainSlice.mpr ((mem_flowInterval_cubicEscapeField_iff x₀
        (-t)).mpr (by simpa [show 2 * (-t) = -2 * t by ring] using hpos)))] with z hz
    obtain ⟨y, rfl⟩ := finOneEquiv.surjective z
    simpa only [finOneEquiv_symm_apply, finOneEquiv_apply_zero, g,
      show 2 * (-t) = -2 * t by ring] using
      (flow_cubicEscapeField_of_pos ((mem_flowInterval_cubicEscapeField_iff y (-t)).mp
        (mem_flowDomainSlice.mp hz))).2
  have hfderiv : HasFDerivAt (flow cubicEscapeField (-t))
      (c • ContinuousLinearMap.id ℝ (Euc 1)) (finOneEquiv x₀) :=
    (((finOneEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x₀ hdphi).hasFDerivAt.comp
      (finOneEquiv x₀) finOneEquiv.symm.toContinuousLinearMap.hasFDerivAt).congr_of_eventuallyEq
      hev).congr_fderiv (by ext v i; rw [Subsingleton.elim i 0]; simp [mul_comm])
  rw [hfderiv.fderiv]; change LinearMap.det (c • (LinearMap.id : Module.End ℝ (Euc 1))) = c
  rw [LinearMap.det_smul, finrank_euclideanSpace_fin, pow_one, LinearMap.det_id, mul_one]

/-! ### 2. Example 2: Bistable Cubic System $\dot{x} = -x^3 + x$ -/

/-- Vector field $f(x) = -x^3 + x$ on $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`). -/
def bistableCubicField : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun x ↦ finOneEquiv (-(x 0) ^ 3 + x 0)

/-- Unfolding equation for `bistableCubicField`. -/
theorem bistableCubicField_def :
    bistableCubicField = fun x ↦ finOneEquiv (-(x 0) ^ 3 + x 0) := by rfl

/-- Coordinate evaluation of `bistableCubicField`. -/
@[simp, grind =] theorem bistableCubicField_apply (x : EuclideanSpace ℝ (Fin 1)) :
    bistableCubicField x = finOneEquiv (-(x 0) ^ 3 + x 0) := by rfl

/-- Smoothness ($C^1$) of the bistable cubic vector field $f(x) = -x^3 + x$. -/
theorem contDiff_bistableCubicField : ContDiff ℝ 1 bistableCubicField :=
  finOneEquiv.contDiff.comp ((finOneEquiv.symm.contDiff.pow 3).neg.add finOneEquiv.symm.contDiff)

private theorem hasDerivAt_finOne_bistable (x₀ t : ℝ) (hpos : 0 < cubicDenom (-1) x₀ t) :
    HasDerivAt (fun s ↦ finOneEquiv (cubicCurve (-1) x₀ s))
      (bistableCubicField (finOneEquiv (cubicCurve (-1) x₀ t))) t :=
  (finOneEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_cubicCurve (-1) x₀ t hpos)).congr_deriv (by
      simp only [bistableCubicField_apply, finOneEquiv_apply_zero, ContinuousLinearEquiv.coe_coe]
      exact congrArg finOneEquiv (by ring))

/-- Explicit forward flow formula $\phi_t(x_0) = x_0 / \sqrt{(1 - x_0^2)e^{-2t} + x_0^2}$ for all
$t \ge 0$ under $\dot{x} = -x^3 + x$. -/
theorem flow_bistableCubicField_of_nonneg (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ flowInterval bistableCubicField (finOneEquiv x₀) ∧
      flow bistableCubicField t (finOneEquiv x₀) =
        finOneEquiv (x₀ / Real.sqrt ((1 - x₀ ^ 2) * Real.exp (-2 * t) + x₀ ^ 2)) := by
  have hcont : Continuous (cubicDenom (-1) x₀) := (continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id'))).add continuous_const
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (continuous_const (y := (0 : ℝ))) hcont) 0 (by simp [cubicDenom])
  have hden : ∀ s ∈ Ioo (-δ) (t + 1), 0 < cubicDenom (-1) x₀ s := fun s hs ↦ by
    rcases lt_or_ge s 0 with hneg | hnonneg
    · exact hball (mem_ball_zero_iff.mpr
        (by rw [Real.norm_eq_abs, abs_of_neg hneg]; linarith [hs.1]))
    · have := Real.exp_le_one_iff.mpr (by linarith : 2 * (-1) * s ≤ 0)
      dsimp [cubicDenom]; nlinarith [Real.exp_pos (2 * (-1) * s), sq_nonneg x₀]
  have hm := mem_flowInterval_and_flow_eq_Ioo contDiff_bistableCubicField (x₀ := finOneEquiv x₀)
    (neg_lt_zero.mpr hδ) (by linarith : 0 < t + 1)
    (γ := fun s ↦ finOneEquiv (cubicCurve (-1) x₀ s)) (by simp [cubicCurve, cubicDenom])
    (fun s hs ↦ hasDerivAt_finOne_bistable x₀ s (hden s hs))
    ⟨(neg_lt_zero.mpr hδ).trans_le ht, lt_add_one t⟩
  exact ⟨hm.1,
    by simpa [cubicCurve, cubicDenom, show 2 * (-1 : ℝ) * t = -2 * t by ring] using hm.2⟩

/-- The bistable cubic system $\dot{x} = -x^3 + x$ is forward complete on $\mathbb{R}^1$. -/
theorem isForwardComplete_bistableCubicField : IsForwardComplete bistableCubicField :=
  isForwardComplete_iff.mpr fun x _ ht ↦
    let ⟨x₀, hx₀⟩ := finOneEquiv.surjective x; hx₀ ▸ (flow_bistableCubicField_of_nonneg x₀ ht).1

private theorem convergesToSet_bistable_of_ne_zero {Λ : Set (Euc 1)}
    (hm : finOneEquiv (-1) ∈ Λ) (hp : finOneEquiv 1 ∈ Λ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    ConvergesToSet bistableCubicField Λ (finOneEquiv x₀) := by
  have hexp : Tendsto (fun t ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hden : Tendsto (fun t ↦ (1 - x₀ ^ 2) * Real.exp (-2 * t) + x₀ ^ 2) atTop (𝓝 (x₀ ^ 2)) := by
    simpa using (hexp.const_mul (1 - x₀ ^ 2)).add_const (x₀ ^ 2)
  have hlim : Tendsto (fun t ↦ flow bistableCubicField t (finOneEquiv x₀)) atTop
      (𝓝 (finOneEquiv (x₀ / |x₀|))) :=
    ((finOneEquiv.continuous.tendsto (x₀ / |x₀|)).comp ((tendsto_const_nhds (x := x₀)).div
      ((Real.continuous_sqrt.tendsto' (x₀ ^ 2) |x₀| (Real.sqrt_sq_eq_abs x₀)).comp hden)
      (abs_ne_zero.mpr hx₀))).congr' (eventually_atTop.mpr ⟨0, fun t ht ↦
        (flow_bistableCubicField_of_nonneg x₀ ht).2.symm⟩)
  have hdom (t : ℝ) (ht : 0 ≤ t) := (flow_bistableCubicField_of_nonneg x₀ ht).1
  rcases lt_or_gt_of_ne hx₀ with hneg | hpos
  · rw [abs_of_neg hneg, div_neg, div_self hneg.ne] at hlim
    exact convergesToSet_of_tendsto_mem hm hdom hlim
  · rw [abs_of_pos hpos, div_self hpos.ne'] at hlim
    exact convergesToSet_of_tendsto_mem hp hdom hlim

/-- The two-point equilibrium set $\Lambda_1 = \{-1, 1\}$ is invariant for $\dot{x} = -x^3 + x$. -/
theorem isInvariantSet_bistableCubicField_twoPoint :
    IsInvariantSet bistableCubicField {finOneEquiv (-1), finOneEquiv 1} :=
  isInvariantSet_iff.mpr ⟨Set.Finite.isClosed (by simp), fun x hx t ht _ ↦ by
    rcases hx with rfl | rfl <;> rw [(flow_bistableCubicField_of_nonneg _ ht).2] <;> simp⟩

/-- The two-point equilibrium set $\Lambda_1 = \{-1, 1\}$ is an almost global attractor for
$\dot{x} = -x^3 + x$. -/
theorem isAlmostGlobalAttractor_bistableCubicField_twoPoint :
    IsAlmostGlobalAttractor bistableCubicField {finOneEquiv (-1), finOneEquiv 1} := by
  rw [isAlmostGlobalAttractor_iff]; refine ⟨isInvariantSet_bistableCubicField_twoPoint,
    measure_mono_null (t := {0}) (fun x hx ↦ ?_) (measure_singleton 0)⟩
  obtain ⟨x₀, rfl⟩ := finOneEquiv.surjective x
  exact (em (x₀ = 0)).elim (by rintro rfl; simp) fun h ↦
    (hx (convergesToSet_bistable_of_ne_zero (Or.inl rfl) (Or.inr rfl) h)).elim

private theorem abs_bistable_sub_one_le {u t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) :
    |u / Real.sqrt ((1 - u ^ 2) * Real.exp (-2 * t) + u ^ 2) - 1| ≤ |u - 1| := by
  set e := Real.exp (-2 * t); have he0 : 0 < e := Real.exp_pos _
  have he1 : 0 ≤ 1 - e := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hd : 0 < (1 - u ^ 2) * e + u ^ 2 := by nlinarith [sq_nonneg u]
  set r := Real.sqrt ((1 - u ^ 2) * e + u ^ 2); have hr : 0 < r := Real.sqrt_pos.mpr hd
  have hr2 : r ^ 2 = (1 - u ^ 2) * e + u ^ 2 := Real.sq_sqrt hd.le
  have h1 : (r - 1) * (r - u) ≤ 0 := nonpos_of_mul_nonpos_left (by
    rw [show (r - 1) * (r - u) * ((r + 1) * (r + u)) = (r ^ 2 - 1) * (r ^ 2 - u ^ 2) by ring, hr2,
      show ((1 - u ^ 2) * e + u ^ 2 - 1) * ((1 - u ^ 2) * e + u ^ 2 - u ^ 2) =
        -((1 - u ^ 2) ^ 2 * e * (1 - e)) by ring]; exact neg_nonpos.mpr (by positivity))
    (by positivity)
  have h2 : 0 ≤ (r - 1) * (u - 1) := nonneg_of_mul_nonneg_left (by
    rw [show (r - 1) * (u - 1) * (r + 1) = (r ^ 2 - 1) * (u - 1) by ring, hr2,
      show ((1 - u ^ 2) * e + u ^ 2 - 1) * (u - 1) = (u - 1) ^ 2 * (u + 1) * (1 - e) by ring]
    positivity) (by positivity)
  refine sq_le_sq.mp ((mul_le_mul_iff_of_pos_right (sq_pos_of_pos hr)).mp ?_)
  have h3 : 0 ≤ u * (-(r - 1) * (r - u) + r * ((r - 1) * (u - 1))) :=
    mul_nonneg hu.le (add_nonneg (by linarith) (mul_nonneg hr.le h2))
  rw [show (u / r - 1) ^ 2 * r ^ 2 = (u - r) ^ 2 by field_simp [hr.ne']]
  linarith [show (u - 1) ^ 2 * r ^ 2 - (u - r) ^ 2 =
    u * (-(r - 1) * (r - u) + r * ((r - 1) * (u - 1))) by ring]

/-- The two-point equilibrium set $\Lambda_1 = \{-1, 1\}$ is Lyapunov stable for
$\dot{x} = -x^3 + x$. -/
theorem isLyapunovStable_bistableCubicField_twoPoint :
    IsLyapunovStable bistableCubicField {finOneEquiv (-1), finOneEquiv 1} := by
  have hne : ({finOneEquiv (-1), finOneEquiv 1} : Set (Euc 1)).Nonempty := ⟨_, Or.inl rfl⟩
  rw [isLyapunovStable_iff_infDist hne]; refine ⟨isInvariantSet_bistableCubicField_twoPoint,
    fun ε hε ↦ ⟨min ε (1 / 2), lt_min hε (by norm_num), fun x hx t ht ↦ ?_⟩⟩
  obtain ⟨x₀, rfl⟩ := finOneEquiv.surjective x
  refine ⟨(flow_bistableCubicField_of_nonneg x₀ ht).1, ?_⟩
  obtain ⟨z, hz, hdist⟩ :=
    (Set.Finite.isCompact (by simp)).exists_infDist_eq_dist hne (finOneEquiv x₀)
  rw [hdist] at hx; rw [(flow_bistableCubicField_of_nonneg x₀ ht).2]
  refine (infDist_le_dist_of_mem hz).trans_lt ?_; rcases hz with rfl | h1
  · rw [dist_finOneEquiv] at hx ⊢
    have hu : 0 < -x₀ := by linarith [(abs_lt.mp (hx.trans_le (min_le_right _ _))).2]
    have hsym : |x₀ / Real.sqrt ((1 - x₀ ^ 2) * Real.exp (-2 * t) + x₀ ^ 2) - (-1)| =
        |(-x₀) / Real.sqrt ((1 - (-x₀) ^ 2) * Real.exp (-2 * t) + (-x₀) ^ 2) - 1| := by
      rw [← abs_neg, neg_sq]; congr 1; ring
    exact (hsym.trans_le (abs_bistable_sub_one_le hu ht)).trans_lt
      ((by rw [← abs_neg]; congr 1; ring : |-x₀ - 1| = |x₀ - (-1)|).trans_lt
        (hx.trans_le (min_le_left _ _)))
  · rw [mem_singleton_iff.mp h1, dist_finOneEquiv] at hx ⊢; exact (abs_bistable_sub_one_le
      (by linarith [(abs_lt.mp (hx.trans_le (min_le_right _ _))).1]) ht).trans_lt
      (hx.trans_le (min_le_left _ _))

/-- The three-point equilibrium set $\Lambda_2 = \{-1, 0, 1\}$ is a global attractor (and in
particular invariant) for $\dot{x} = -x^3 + x$. -/
theorem isGlobalAttractor_bistableCubicField_threePoint :
    IsGlobalAttractor bistableCubicField {finOneEquiv (-1), 0, finOneEquiv 1} := by
  rw [isGlobalAttractor_iff, isInvariantSet_iff]
  refine ⟨⟨Set.Finite.isClosed (by simp), ?_⟩, fun x ↦ ?_⟩
  · rintro x (rfl | rfl | rfl) t ht _
    · rw [(flow_bistableCubicField_of_nonneg (-1) ht).2]; left; simp
    · rw [← map_zero finOneEquiv, (flow_bistableCubicField_of_nonneg 0 ht).2]; right; left; simp
    · rw [(flow_bistableCubicField_of_nonneg 1 ht).2]; right; right; simp
  · obtain ⟨x₀, rfl⟩ := finOneEquiv.surjective x; by_cases hx₀ : x₀ = 0
    · subst hx₀; refine convergesToSet_of_tendsto_mem (Or.inr (Or.inl rfl))
        (fun t ht ↦ (flow_bistableCubicField_of_nonneg 0 ht).1) (tendsto_const_nhds.congr'
          (eventually_atTop.mpr ⟨0, fun t ht ↦ by
            dsimp only; rw [(flow_bistableCubicField_of_nonneg 0 ht).2, zero_div, map_zero]⟩))
    · exact convergesToSet_bistable_of_ne_zero (Or.inl rfl) (Or.inr (Or.inr rfl)) hx₀

/-- The three-point equilibrium set $\Lambda_2 = \{-1, 0, 1\}$ is not Lyapunov stable for
$\dot{x} = -x^3 + x$, since trajectories starting arbitrarily close to the unstable equilibrium $0$
pass through $\pm 1/2$. -/
theorem not_isLyapunovStable_bistableCubicField_threePoint :
    ¬ IsLyapunovStable bistableCubicField {finOneEquiv (-1), 0, finOneEquiv 1} := by
  have hne : ({finOneEquiv (-1), 0, finOneEquiv 1} : Set (Euc 1)).Nonempty := ⟨0, by simp⟩
  rw [isLyapunovStable_iff_infDist hne]; rintro ⟨_, hstab⟩
  obtain ⟨δ, hδ, hδ_prop⟩ := hstab (1 / 4) (by norm_num); let x₀ : ℝ := min (δ / 2) (1 / 3)
  have hx₀_pos : 0 < x₀ := lt_min (by linarith) (by norm_num)
  have hx₀_le : x₀ ≤ 1 / 3 := min_le_right _ _; have h1sub : 0 < 1 - x₀ ^ 2 := by nlinarith
  have hdist0 : infDist (finOneEquiv x₀) {finOneEquiv (-1), 0, finOneEquiv 1} < δ :=
    (infDist_le_dist_of_mem (Or.inr (Or.inl rfl))).trans_lt (by
      rw [dist_zero_right, norm_finOneEquiv, abs_of_pos hx₀_pos]
      exact (min_le_left _ _).trans_lt (by linarith))
  let q : ℝ := 3 * x₀ ^ 2 / (1 - x₀ ^ 2); have hq_pos : 0 < q := div_pos (by positivity) h1sub
  let t : ℝ := -((1 / 2 : ℝ) * Real.log q)
  have hq_lt : q < 1 := (div_lt_one h1sub).mpr (by nlinarith)
  have ht0 : 0 ≤ t := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (Real.log_nonpos hq_pos.le hq_lt.le))
  have hft : flow bistableCubicField t (finOneEquiv x₀) = finOneEquiv (1 / 2) := by
    rw [(flow_bistableCubicField_of_nonneg x₀ ht0).2]; congr 1
    have hexp : Real.exp (-2 * t) = q := by
      rw [show -2 * t = Real.log q by dsimp [t]; ring, Real.exp_log hq_pos]
    rw [show (1 - x₀ ^ 2) * Real.exp (-2 * t) + x₀ ^ 2 = (2 * x₀) ^ 2 by
      rw [hexp]; dsimp [q]; field_simp [h1sub.ne']; ring, Real.sqrt_sq (by linarith)]
    field_simp [hx₀_pos.ne']
  have hge : (1 / 2 : ℝ) ≤
      infDist (finOneEquiv (1 / 2)) {finOneEquiv (-1), 0, finOneEquiv 1} := by
    refine (le_infDist hne).mpr ?_; rintro z (rfl | rfl | rfl) <;>
      [rw [dist_finOneEquiv]; rw [dist_zero_right, norm_finOneEquiv]; rw [dist_finOneEquiv]] <;>
      norm_num
  linarith [hft ▸ (hδ_prop (finOneEquiv x₀) hdist0 t ht0).2]

end Papers.arxiv_2607_07331
