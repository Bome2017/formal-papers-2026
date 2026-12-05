module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sambataro, Virginie Ehrlacher,
   "Model order reduction for parametrized variational inequalities: application to crowd
   motion", arXiv:2605.04037, https://arxiv.org/abs/2605.04037. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04037.HertzElliptic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hertz Greedy Step 2 Residual Analysis, Counterexample, and Sharp Aspect-Ratio Threshold

This module formalizes Step 2 of Appendix A.1 of `arXiv:2605.04037`,
together with a complete unimodality analysis resolving the boundary-regime discrepancy in the
unnumbered Proposition at `paper.tex:1169-1176`:

1. **Optimal cone projection and residual factorization**: exact non-negative ray projection
coefficient
   $k_1^\star(a,p) = \frac{3 p J(a, \overline{a})}{4 \overline{a} \overline{p}}$ and factored
   minimum squared $L^2(\mathbb{R})$ residual $\mathcal{F}(a,p) = p^2 G(a)$ with
   $G(a) = \frac{4a}{3} - \frac{3 J(a, \overline{a})^2}{4\overline{a}}$.
2. **mCPG Step 2 and two-mode insufficiency**: proof of the Remark at `paper.tex:1218-1227`
   ($k^\star = 0$ under $\lambda_{\sigma_2} - k \psi_1 \ge 0$ for $a_2 < \overline{a}$) and proof
   of `paper.tex:1228` that no linear combination of $(\psi_1, \psi_2)$ reproduces $\lambda_{a,p}$
   at any interior radius $a \in (\underline{a}, \overline{a})$.
3. **Unimodality of $G(a) = \overline{a} G_1(a/\overline{a})$, Case-1 counterexample, and sharp
   repaired theorem**: strict concavity of $\rho \mapsto J_1(\rho) J_1'(\rho)$ on $[0, 1]$, unique
   critical aspect ratio $\rho^\star \in (\frac{19}{50}, \frac{2}{5}) \subset (0, 1)$, explicit
   counterexample $\mathcal{F}(2/5, 1) > \mathcal{F}(3/10, 1)$ on $[3/10, 1] \times [1/2, 1]$,
   and sharp global maximization at $(\max(\underline{a}, \rho^\star \overline{a}), \overline{p})$
   (so $(\underline{a}, \overline{p})$ is optimal if and only if $\rho^\star \overline{a} \le
   \underline{a}$).

## Main declarations

* `Papers.arxiv_2605_04037.hertzOptimalK1`, `Papers.arxiv_2605_04037.hertzStep2ProfileG`,
  `Papers.arxiv_2605_04037.hertzStep2ResidualF`,
  `Papers.arxiv_2605_04037.hertzStep2ResidualF_eq_cone_min`.
* `Papers.arxiv_2605_04037.hertz_mCPG_step2_unique_coeff_zero`,
  `Papers.arxiv_2605_04037.hertz_two_mode_residual_pos`.
* `Papers.arxiv_2605_04037.hertzUnitJ`, `Papers.arxiv_2605_04037.hertzUnitJDeriv`,
  `Papers.arxiv_2605_04037.hertzUnitG`, `Papers.arxiv_2605_04037.hertzGreedyCriticalRatio`,
  `Papers.arxiv_2605_04037.hertzGreedyCriticalRatio_bounds`,
  `Papers.arxiv_2605_04037.strictMonoOn_hertzUnitG_le`,
  `Papers.arxiv_2605_04037.strictAntiOn_hertzUnitG_ge`.
* `Papers.arxiv_2605_04037.not_hertzGreedyStep2_always_lower_endpoint`,
  `Papers.arxiv_2605_04037.hertzGreedyStep2_unique_maximizer`,
  `Papers.arxiv_2605_04037.hertzGreedyStep2_lower_endpoint_iff`.

## Source correspondence

* `paper.tex`, lines 1109-1235 (`\label{eq:optimal_k_2d}`, unnumbered Proposition at lines
  1169-1176, Remark at
  lines 1218-1227, and two-mode observation at lines 1228-1229).

## Formalization Notes

* Unnumbered Proposition (`paper.tex:1169-1176`): because $G(0^+) = 0$ and $G(\overline{a}) = 0$
  with $G > 0$ on $(0, \overline{a})$, $G(a) = \overline{a} G_1(a / \overline{a})$ increases on
  $(0, \rho^\star \overline{a}]$ and decreases on $[\rho^\star \overline{a}, \overline{a}]$, where
  $\rho^\star \approx 0.3905 \in (\frac{19}{50}, \frac{2}{5})$. Thus $\sigma_2^\star =
  (\underline{a}, \overline{p})$ maximizes $\mathcal{F}(a,p)$ on $[\underline{a}, \overline{a}]
  \times [\underline{p}, \overline{p}]$ if and only if $\underline{a} \ge \rho^\star \overline{a}$
  (proved in `not_hertzGreedyStep2_always_lower_endpoint`, `hertzGreedyStep2_unique_maximizer`, and
  `hertzGreedyStep2_lower_endpoint_iff`). All Subsection A.2 results hold unconditionally for all
  $0 < \underline{a} < \overline{a}$.
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped BigOperators Topology

namespace Papers.arxiv_2605_04037

/-! ### Optimal 1-cone projection coefficient, factored residual, mCPG Remark, and 2-mode gap -/

/-- Optimal positive projection coefficient $k_1^\star(a,p) = \frac{3 p J(a, \overline{a})}
{4 \overline{a} \overline{p}}$ onto $\psi_1 = \lambda_{\overline{a}, \overline{p}}$. -/
noncomputable def hertzOptimalK1 (aMax pMax a p : ℝ) : ℝ :=
  3 * p * hertzOverlapJ a aMax / (4 * aMax * pMax)

/-- Shape residual factor $G_{\overline{a}}(a) := \frac{4a}{3} -
\frac{3 J(a, \overline{a})^2}{4\overline{a}}$. -/
noncomputable def hertzStep2ProfileG (aMax a : ℝ) : ℝ :=
  4 * a / 3 - 3 * hertzOverlapJ a aMax ^ 2 / (4 * aMax)

lemma hertzStep2ProfileG_def (aMax a : ℝ) :
    hertzStep2ProfileG aMax a = 4 * a / 3 - 3 * hertzOverlapJ a aMax ^ 2 / (4 * aMax) := by rfl

/-- Minimum squared $L^2(\mathbb{R})$ cone residual $\mathcal{F}_{\overline{a}}(a,p) :=
p^2 G_{\overline{a}}(a)$. -/
noncomputable def hertzStep2ResidualF (aMax a p : ℝ) : ℝ :=
  p ^ 2 * hertzStep2ProfileG aMax a

lemma hertzStep2ResidualF_def (aMax a p : ℝ) :
    hertzStep2ResidualF aMax a p = p ^ 2 * hertzStep2ProfileG aMax a := by rfl

/-- Exact ray-projection minimization: for $0 < a \le \overline{a}$, $p \ge 0$, and
$\overline{p} > 0$, $k_1^\star(a,p) \ge 0$ uniquely minimizes
$\|\lambda_{a,p} - k \lambda_{\overline{a}, \overline{p}}\|_{L^2(\mathbb{R})}^2$ over $k \ge 0$,
with minimum value $\mathcal{F}_{\overline{a}}(a,p) = p^2 G_{\overline{a}}(a)$. -/
theorem hertzStep2ResidualF_eq_cone_min {aMax pMax a p : ℝ}
    (ha : 0 < a) (haLe : a ≤ aMax) (hp : 0 ≤ p) (hpMax : 0 < pMax) :
    0 ≤ hertzOptimalK1 aMax pMax a p ∧
      (∫ r : ℝ, (hertzPressure a p r -
          hertzOptimalK1 aMax pMax a p * hertzPressure aMax pMax r) ^ 2) =
        hertzStep2ResidualF aMax a p ∧
      ∀ k : ℝ, 0 ≤ k →
        hertzStep2ResidualF aMax a p ≤
          (∫ r : ℝ, (hertzPressure a p r - k * hertzPressure aMax pMax r) ^ 2) ∧
          ((∫ r : ℝ, (hertzPressure a p r - k * hertzPressure aMax pMax r) ^ 2) =
            hertzStep2ResidualF aMax a p ↔ k = hertzOptimalK1 aMax pMax a p) := by
  have haMax : 0 < aMax := ha.trans_le haLe
  have hJ_nn : 0 ≤ hertzOverlapJ a aMax := by
    rw [hertzOverlapJ_def]
    exact integral_nonneg fun r ↦ mul_nonneg (hertzShape_nonneg a r) (hertzShape_nonneg aMax r)
  have hk1_nn : 0 ≤ hertzOptimalK1 aMax pMax a p := by
    unfold hertzOptimalK1
    positivity
  have hquad : ∀ k : ℝ,
      (∫ r : ℝ, (hertzPressure a p r - k * hertzPressure aMax pMax r) ^ 2) =
        hertzStep2ResidualF aMax a p +
          (4 * aMax * pMax ^ 2 / 3) * (k - hertzOptimalK1 aMax pMax a p) ^ 2 := by
    intro k
    have hint1 : Integrable (fun r ↦ hertzShape a r * hertzShape a r) volume :=
      (memLp_hertzShape ha).integrable_mul (memLp_hertzShape ha)
    have hint2 : Integrable (fun r ↦ hertzShape a r * hertzShape aMax r) volume :=
      (memLp_hertzShape ha).integrable_mul (memLp_hertzShape haMax)
    have hint3 : Integrable (fun r ↦ hertzShape aMax r * hertzShape aMax r) volume :=
      (memLp_hertzShape haMax).integrable_mul (memLp_hertzShape haMax)
    let f1 : ℝ → ℝ := fun r ↦ p ^ 2 * (hertzShape a r * hertzShape a r)
    let f2 : ℝ → ℝ := fun r ↦ (2 * k * p * pMax) * (hertzShape a r * hertzShape aMax r)
    let f3 : ℝ → ℝ := fun r ↦ (k ^ 2 * pMax ^ 2) * (hertzShape aMax r * hertzShape aMax r)
    have hf1 : Integrable f1 volume := hint1.const_mul _
    have hf2 : Integrable f2 volume := hint2.const_mul _
    have hf3 : Integrable f3 volume := hint3.const_mul _
    have hexp :
        (fun r : ℝ ↦ (hertzPressure a p r - k * hertzPressure aMax pMax r) ^ 2) =
        fun r ↦ ((f1 - f2) r) + f3 r := by
      ext r
      dsimp [f1, f2, f3]
      simp only [hertzPressure_apply]
      ring
    rw [hexp, MeasureTheory.integral_add (hf1.sub hf2) hf3]
    have hf12 : (∫ r : ℝ, (f1 - f2) r) = (∫ r : ℝ, f1 r) - ∫ r : ℝ, f2 r :=
      MeasureTheory.integral_sub hf1 hf2
    rw [hf12]
    dsimp [f1, f2, f3]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, ← hertzOverlapJ_def, ← hertzOverlapJ_def,
      ← hertzOverlapJ_def, hertzOverlapJ_self ha, hertzOverlapJ_self haMax,
      hertzStep2ResidualF_def, hertzStep2ProfileG_def]
    unfold hertzOptimalK1
    field_simp [haMax.ne', hpMax.ne']
    ring
  have hI2_pos : 0 < 4 * aMax * pMax ^ 2 / 3 := by positivity
  refine ⟨hk1_nn, ?_, fun k _ ↦ ⟨?_, ?_⟩⟩
  · rw [hquad]
    simp
  · rw [hquad]
    nlinarith [sq_nonneg (k - hertzOptimalK1 aMax pMax a p)]
  · rw [hquad]
    constructor
    · intro heq
      have hsq0 : (k - hertzOptimalK1 aMax pMax a p) ^ 2 = 0 := by nlinarith
      linarith [sq_eq_zero_iff.mp hsq0]
    · rintro rfl
      simp

/-- Pointwise residual non-negativity in Modified Cone Projected Greedy (mCPG) at Step 2: for any
$0 < a_2 < \overline{a}$, $p_2 \in \mathbb{R}$, and $\overline{p} > 0$, requiring
$\lambda_{a_2, p_2}(r) - k \lambda_{\overline{a}, \overline{p}}(r) \ge 0$ for all $r \in \mathbb{R}$
together with $k \ge 0$ forces $k = 0$. -/
theorem hertz_mCPG_step2_unique_coeff_zero {a2 aMax pMax k : ℝ} (p2 : ℝ)
    (ha2 : 0 < a2) (haLt : a2 < aMax) (hpMax : 0 < pMax)
    (hk_nn : 0 ≤ k)
    (hdom : ∀ r : ℝ, 0 ≤ hertzPressure a2 p2 r - k * hertzPressure aMax pMax r) :
    k = 0 := by
  let r₀ : ℝ := (a2 + aMax) / 2
  have hr₀_gt : a2 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < aMax := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := ha2.trans hr₀_gt
  have hzero : hertzShape a2 r₀ = 0 :=
    hertzShape_of_lt_abs (by rwa [abs_of_pos hr₀_pos])
  have hpos : 0 < hertzShape aMax r₀ :=
    hertzShape_pos_of_abs_lt (by rwa [abs_of_pos hr₀_pos])
  have hr₀_ineq := hdom r₀
  simp only [hertzPressure_apply, hzero, mul_zero, zero_sub, neg_nonneg] at hr₀_ineq
  have hp_pos : 0 < pMax * hertzShape aMax r₀ := mul_pos hpMax hpos
  have hk_le : k ≤ 0 := by nlinarith
  linarith

/-- Strict positivity of the two-mode $L^2(\mathbb{R})$ approximation error at every interior
contact radius $a \in (\underline{a}, \overline{a})$: no linear combination
$k_1 \psi_1 + k_2 \psi_2$ reproduces an intermediate arch $\lambda_{a,p}$ ($p > 0$). -/
theorem hertz_two_mode_residual_pos {aMin aMax a p pMax : ℝ}
    (haMin : 0 < aMin) (ha_gt : aMin < a) (ha_lt : a < aMax) (hp : 0 < p) (hpMax : 0 < pMax)
    (k₁ k₂ : ℝ) :
    0 < ∫ r : ℝ, (hertzPressure a p r -
      k₁ * hertzPressure aMax pMax r - k₂ * hertzPressure aMin pMax r) ^ 2 := by
  have ha : 0 < a := haMin.trans ha_gt
  have haMax : 0 < aMax := ha.trans ha_lt
  let g : ℝ → ℝ := fun r ↦
    (hertzPressure a p r - k₁ * hertzPressure aMax pMax r - k₂ * hertzPressure aMin pMax r) ^ 2
  have hg_cont : Continuous g := by
    dsimp [g]
    exact (((continuous_hertzPressure ha p).sub
      (continuous_const.mul (continuous_hertzPressure haMax pMax))).sub
      (continuous_const.mul (continuous_hertzPressure haMin pMax))).pow 2
  have hg_int : Integrable g volume := by
    have h1 := memLp_hertzPressure ha p
    have h2 := (memLp_hertzPressure haMax pMax).const_mul k₁
    have h3 := (memLp_hertzPressure haMin pMax).const_mul k₂
    simpa [g, sq] using ((h1.sub h2).sub h3).integrable_sq
  have hex : ∃ r₀ : ℝ, 0 < g r₀ := by
    by_cases hk₁ : k₁ = 0
    · let r₁ : ℝ := (aMin + a) / 2
      have hr₁_gt : aMin < r₁ := by dsimp [r₁]; linarith
      have hr₁_lt : r₁ < a := by dsimp [r₁]; linarith
      have hr₁_pos : 0 < r₁ := haMin.trans hr₁_gt
      have hmin0 : hertzShape aMin r₁ = 0 := hertzShape_of_lt_abs (by rwa [abs_of_pos hr₁_pos])
      have hapos : 0 < hertzShape a r₁ := hertzShape_pos_of_abs_lt (by rwa [abs_of_pos hr₁_pos])
      refine ⟨r₁, sq_pos_of_ne_zero ?_⟩
      simp only [hertzPressure_apply, hk₁, zero_mul, sub_zero, hmin0, mul_zero]
      exact mul_ne_zero hp.ne' hapos.ne'
    · let r₂ : ℝ := (a + aMax) / 2
      have hr₂_gt : a < r₂ := by dsimp [r₂]; linarith
      have hr₂_lt : r₂ < aMax := by dsimp [r₂]; linarith
      have hr₂_pos : 0 < r₂ := ha.trans hr₂_gt
      have ha0 : hertzShape a r₂ = 0 := hertzShape_of_lt_abs (by rwa [abs_of_pos hr₂_pos])
      have hmin0 : hertzShape aMin r₂ = 0 :=
        hertzShape_of_lt_abs (by rw [abs_of_pos hr₂_pos]; linarith)
      have hmax_pos : 0 < hertzShape aMax r₂ :=
        hertzShape_pos_of_abs_lt (by rwa [abs_of_pos hr₂_pos])
      refine ⟨r₂, sq_pos_of_ne_zero ?_⟩
      simp only [hertzPressure_apply, ha0, hmin0, mul_zero, zero_sub, sub_zero, neg_ne_zero]
      exact mul_ne_zero hk₁ (mul_ne_zero hpMax.ne' hmax_pos.ne')
  obtain ⟨r₀, hr₀⟩ := hex
  exact (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hg_int).mpr
    ((hg_cont.isOpen_support).measure_pos volume ⟨r₀, ne_of_gt hr₀⟩)

/-! ### Dimensionless overlap calculus, strict concavity of $J_1 J_1'$, and unimodality of $G_1$ -/

/-- Dimensionless overlap integral $J_1(\rho) := 2\rho \int_0^{\pi/2} \cos^2\theta
\sqrt{1 - \rho^2 \sin^2\theta}\,\mathrm{d}\theta$ for $\rho \in [0, 1]$. -/
noncomputable def hertzUnitJ (ρ : ℝ) : ℝ :=
  2 * ρ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
    Real.cos θ ^ 2 * Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2)

lemma hertzUnitJ_def (ρ : ℝ) :
    hertzUnitJ ρ =
      2 * ρ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos θ ^ 2 * Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2) := by rfl

/-- Derivative integral $J_1'(\rho) := 2 \int_0^{\pi/2} \sin^2\theta
\sqrt{1 - \rho^2 \sin^2\theta}\,\mathrm{d}\theta$ for $\rho \in [0, 1]$. -/
noncomputable def hertzUnitJDeriv (ρ : ℝ) : ℝ :=
  2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
    Real.sin θ ^ 2 * Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2)

lemma hertzUnitJDeriv_def (ρ : ℝ) :
    hertzUnitJDeriv ρ =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ 2 * Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2) := by rfl

/-- Dimensionless residual profile $G_1(\rho) := \frac{4\rho}{3} - \frac{3}{4} J_1(\rho)^2$. -/
noncomputable def hertzUnitG (ρ : ℝ) : ℝ :=
  4 * ρ / 3 - (3 / 4) * hertzUnitJ ρ ^ 2

/-- Critical aspect ratio $\rho^\star \in (0, 1)$ where $G_1'(\rho) = \frac{4}{3} -
\frac{3}{2} J_1(\rho) J_1'(\rho)$ changes sign from positive to negative, defined canonically via
`sSup` without choice. -/
noncomputable def hertzGreedyCriticalRatio : ℝ :=
  sSup {ρ ∈ Set.Ico (0 : ℝ) 1 | 0 < 4 / 3 - (3 / 2) * (hertzUnitJ ρ * hertzUnitJDeriv ρ)}

/-- Scale covariance of $G_{\overline{a}}(a) = \overline{a}\, G_1(a / \overline{a})$ for
$0 < a \le \overline{a}$. -/
theorem hertzStep2ProfileG_eq_mul_hertzUnitG {aMax a : ℝ} (ha : 0 < a) (haLe : a ≤ aMax) :
    hertzStep2ProfileG aMax a = aMax * hertzUnitG (a / aMax) := by
  have haMax : 0 < aMax := ha.trans_le haLe
  have hJ : hertzOverlapJ a aMax = aMax * hertzUnitJ (a / aMax) := by
    rw [hertzOverlapJ_eq_trigIntegral ha haLe]
    unfold hertzUnitJ
    have ha_eq : 2 * a = aMax * (2 * (a / aMax)) := by field_simp [haMax.ne']
    rw [ha_eq, mul_assoc]
  rw [hertzStep2ProfileG_def, hJ]
  unfold hertzUnitG
  field_simp [haMax.ne']

lemma hasDerivAt_intervalIntegral_of_continuousOn
    {F F' : ℝ → ℝ → ℝ} {A B l u x₀ : ℝ} (hAB : A ≤ B) (hlu : x₀ ∈ Set.Ioo l u)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc l u ×ˢ Set.Icc A B))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Set.Icc l u ×ˢ Set.Icc A B))
    (hderiv : ∀ x ∈ Set.Ioo l u, ∀ θ ∈ Set.Icc A B, HasDerivAt (fun y ↦ F y θ) (F' x θ) x) :
    HasDerivAt (fun x ↦ ∫ θ in A..B, F x θ) (∫ θ in A..B, F' x₀ θ) x₀ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc A B)
  have hK : IsCompact (Set.Icc l u ×ˢ Set.Icc A B) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'_cont
  have hs : Set.Ioo l u ∈ nhds x₀ := Ioo_mem_nhds hlu.1 hlu.2
  have hF_meas : ∀ᶠ x in nhds x₀, AEStronglyMeasurable (F x) μ := by
    filter_upwards [hs] with x hx
    have hcx : ContinuousOn (F x) (Set.Icc A B) :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ hθ ↦ ⟨Ioo_subset_Icc_self hx, hθ⟩)
    exact (hcx.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hx₀_cc : x₀ ∈ Set.Icc l u := Ioo_subset_Icc_self hlu
  have hF0_cont : ContinuousOn (F x₀) (Set.Icc A B) :=
    hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ ↦ ⟨hx₀_cc, hθ⟩)
  have hF_int : Integrable (F x₀) μ := hF0_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hF'0_cont : ContinuousOn (F' x₀) (Set.Icc A B) :=
    hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ ↦ ⟨hx₀_cc, hθ⟩)
  have hF'_meas : AEStronglyMeasurable (F' x₀) μ :=
    (hF'0_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hae_Icc : ∀ᵐ θ : ℝ ∂μ, θ ∈ Set.Icc A B :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hθ ↦ Set.Ioc_subset_Icc_self hθ
  have h_bound : ∀ᵐ θ : ℝ ∂μ, ∀ x ∈ Set.Ioo l u, ‖F' x θ‖ ≤ M :=
    hae_Icc.mono fun θ hθ x hx ↦ hM (x, θ) ⟨Ioo_subset_Icc_self hx, hθ⟩
  have h_diff : ∀ᵐ θ : ℝ ∂μ, ∀ x ∈ Set.Ioo l u, HasDerivAt (fun y ↦ F y θ) (F' x θ) x :=
    hae_Icc.mono fun θ hθ x hx ↦ hderiv x hx θ hθ
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound (integrable_const M) h_diff).2
  simpa only [μ, ← intervalIntegral.integral_of_le hAB] using hres

lemma continuousOn_hertzUnitJ : ContinuousOn hertzUnitJ (Set.Icc 0 1) := by
  have hcont_int : Continuous fun ρ : ℝ ↦
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop) 0 (Real.pi / 2)
  exact ((continuous_const.mul continuous_id).mul hcont_int).continuousOn

private lemma continuousOn_hertzUnitJDeriv : ContinuousOn hertzUnitJDeriv (Set.Icc 0 1) := by
  have hcont_int : Continuous fun ρ : ℝ ↦
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop) 0 (Real.pi / 2)
  exact (continuous_const.mul hcont_int).continuousOn

lemma hasDerivAt_hertzUnitJ {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt hertzUnitJ (hertzUnitJDeriv ρ) ρ := by
  let l : ℝ := ρ / 2
  let u : ℝ := (ρ + 1) / 2
  have hlu : ρ ∈ Set.Ioo l u := ⟨by dsimp [l]; linarith [hρ.1], by dsimp [u]; linarith [hρ.2]⟩
  have hpos_den : ∀ p : ℝ × ℝ, p ∈ Set.Icc l u ×ˢ Set.Icc 0 (Real.pi / 2) →
      0 < 1 - p.1 ^ 2 * Real.sin p.2 ^ 2 := by
    rintro ⟨x, θ⟩ ⟨hx, _⟩
    have hx_nn : 0 ≤ x := by dsimp [l] at hx; linarith [hρ.1, hx.1]
    have hx_lt : x < 1 := by dsimp [u] at hx; linarith [hρ.2, hx.2]
    have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    have hx2 : x ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg x]
  let F : ℝ → ℝ → ℝ := fun x θ ↦
    2 * x * Real.cos θ ^ 2 * Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2)
  let F' : ℝ → ℝ → ℝ := fun x θ ↦
    2 * Real.cos θ ^ 2 * Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2) -
      2 * x ^ 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2 / Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2)
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc l u ×ˢ Set.Icc 0 (Real.pi / 2)) := by
    dsimp [Function.uncurry, F]
    fun_prop
  have hF'_cont : ContinuousOn (Function.uncurry F') (Set.Icc l u ×ˢ Set.Icc 0 (Real.pi / 2)) := by
    dsimp [Function.uncurry, F']
    refine ContinuousOn.sub (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro p hp
    exact (Real.sqrt_pos.mpr (hpos_den p hp)).ne'
  have hderiv_pt : ∀ x ∈ Set.Ioo l u, ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun y ↦ F y θ) (F' x θ) x := by
    intro x hx θ hθ
    have hw_pos : 0 < 1 - x ^ 2 * Real.sin θ ^ 2 :=
      hpos_den (x, θ) ⟨Ioo_subset_Icc_self hx, hθ⟩
    have hd1 : HasDerivAt (fun y : ℝ ↦ 2 * y * Real.cos θ ^ 2) (2 * Real.cos θ ^ 2) x :=
      (((hasDerivAt_id x).const_mul 2).mul_const (Real.cos θ ^ 2)).congr_deriv (by ring)
    have hd_in : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2 * Real.sin θ ^ 2)
        (-(2 * x * Real.sin θ ^ 2)) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub
        ((hasDerivAt_pow 2 x).mul_const (Real.sin θ ^ 2))).congr_deriv (by
          simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]; ring)
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 - y ^ 2 * Real.sin θ ^ 2))
        ((1 / (2 * Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2))) * (-(2 * x * Real.sin θ ^ 2))) x :=
      (Real.hasDerivAt_sqrt hw_pos.ne').comp x hd_in
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp [F']
    have hs_ne : Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
    field_simp [hs_ne]
    ring
  have hint_deriv := hasDerivAt_intervalIntegral_of_continuousOn (by positivity) hlu hF_cont
    hF'_cont hderiv_pt
  have hfun_eq : (fun x ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), F x θ) = hertzUnitJ := by
    ext x
    unfold hertzUnitJ
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp [F]; ring
  rw [hfun_eq] at hint_deriv
  have hval_eq : (∫ θ in (0 : ℝ)..(Real.pi / 2), F' ρ θ) = hertzUnitJDeriv ρ := by
    have hρ_abs : |ρ| < 1 := by rw [abs_of_pos hρ.1]; exact hρ.2
    have haux := integral_ellipticAux_deriv_eq_zero hρ_abs
    have hw_pos : ∀ θ : ℝ, 0 < 1 - ρ ^ 2 * Real.sin θ ^ 2 := fun θ ↦ by
      have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      nlinarith [sq_nonneg ρ, hρ.1, hρ.2]
    let gAux : ℝ → ℝ := fun θ ↦
      (((Real.cos θ ^ 2 - Real.sin θ ^ 2) * (1 - ρ ^ 2 * Real.sin θ ^ 2) -
          ρ ^ 2 * Real.sin θ ^ 2 * Real.cos θ ^ 2) /
        Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2))
    let gSin : ℝ → ℝ := fun θ ↦ 2 * Real.sin θ ^ 2 * Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2)
    have hpt : ∀ θ : ℝ, F' ρ θ = gSin θ + 2 * gAux θ := by
      intro θ
      dsimp [F', gSin, gAux]
      set S := Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2)
      have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr (hw_pos θ)).ne'
      have hS2 : S ^ 2 = 1 - ρ ^ 2 * Real.sin θ ^ 2 := Real.sq_sqrt (hw_pos θ).le
      field_simp [hS_ne]
      rw [hS2]
      ring
    have hgSin_int : IntervalIntegrable gSin volume 0 (Real.pi / 2) :=
      (by fun_prop : Continuous gSin).intervalIntegrable 0 (Real.pi / 2)
    have hgAux_int : IntervalIntegrable gAux volume 0 (Real.pi / 2) :=
      (Continuous.div (by fun_prop) (by fun_prop)
        fun θ ↦ (Real.sqrt_pos.mpr (hw_pos θ)).ne').intervalIntegrable 0 (Real.pi / 2)
    simp_rw [hpt]
    rw [intervalIntegral.integral_add hgSin_int (hgAux_int.const_mul 2),
      intervalIntegral.integral_const_mul, haux, mul_zero, add_zero]
    unfold hertzUnitJDeriv
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp [gSin]; ring
  rwa [hval_eq] at hint_deriv

private noncomputable def hertzUnitJNegSecondDeriv (ρ : ℝ) : ℝ :=
  2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
    (ρ * Real.sin θ ^ 4) / Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2)

private lemma hasDerivAt_hertzUnitJDeriv {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt hertzUnitJDeriv (-hertzUnitJNegSecondDeriv ρ) ρ := by
  let l : ℝ := ρ / 2
  let u : ℝ := (ρ + 1) / 2
  have hlu : ρ ∈ Set.Ioo l u := ⟨by dsimp [l]; linarith [hρ.1], by dsimp [u]; linarith [hρ.2]⟩
  have hpos_den : ∀ p : ℝ × ℝ, p ∈ Set.Icc l u ×ˢ Set.Icc 0 (Real.pi / 2) →
      0 < 1 - p.1 ^ 2 * Real.sin p.2 ^ 2 := by
    rintro ⟨x, θ⟩ ⟨hx, _⟩
    have hx_nn : 0 ≤ x := by dsimp [l] at hx; linarith [hρ.1, hx.1]
    have hx_lt : x < 1 := by dsimp [u] at hx; linarith [hρ.2, hx.2]
    have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    nlinarith [sq_nonneg x]
  let F : ℝ → ℝ → ℝ := fun x θ ↦
    2 * Real.sin θ ^ 2 * Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2)
  let F' : ℝ → ℝ → ℝ := fun x θ ↦
    -(2 * (x * Real.sin θ ^ 4) / Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2))
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc l u ×ˢ Set.Icc 0 (Real.pi / 2)) := by
    dsimp [Function.uncurry, F]; fun_prop
  have hF'_cont : ContinuousOn (Function.uncurry F') (Set.Icc l u ×ˢ Set.Icc 0 (Real.pi / 2)) := by
    dsimp [Function.uncurry, F']
    refine (ContinuousOn.div (by fun_prop) (by fun_prop) ?_).neg
    intro p hp
    exact (Real.sqrt_pos.mpr (hpos_den p hp)).ne'
  have hderiv_pt : ∀ x ∈ Set.Ioo l u, ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun y ↦ F y θ) (F' x θ) x := by
    intro x hx θ hθ
    have hw_pos : 0 < 1 - x ^ 2 * Real.sin θ ^ 2 :=
      hpos_den (x, θ) ⟨Ioo_subset_Icc_self hx, hθ⟩
    have hd_in : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2 * Real.sin θ ^ 2)
        (-(2 * x * Real.sin θ ^ 2)) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub
        ((hasDerivAt_pow 2 x).mul_const (Real.sin θ ^ 2))).congr_deriv (by
          simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]; ring)
    have hd_sq := ((Real.hasDerivAt_sqrt hw_pos.ne').comp x hd_in).const_mul (2 * Real.sin θ ^ 2)
    refine hd_sq.congr_deriv ?_
    dsimp [F']
    have hs_ne : Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
    field_simp [hs_ne]
  have hint := hasDerivAt_intervalIntegral_of_continuousOn (by positivity) hlu hF_cont hF'_cont
    hderiv_pt
  have hfun_eq : (fun x ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), F x θ) = hertzUnitJDeriv := by
    ext x
    unfold hertzUnitJDeriv
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp [F]; ring
  rw [hfun_eq] at hint
  have hval_eq : (∫ θ in (0 : ℝ)..(Real.pi / 2), F' ρ θ) = -hertzUnitJNegSecondDeriv ρ := by
    unfold hertzUnitJNegSecondDeriv
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp [F']; ring
  rwa [hval_eq] at hint

private lemma hertzUnitJDeriv_pos_and_strictAnti {a b : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hab : a < b) :
    0 < hertzUnitJDeriv b ∧ hertzUnitJDeriv b < hertzUnitJDeriv a := by
  have hJd_pos_b : 0 < hertzUnitJDeriv b := by
    have hb_pos : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
    have hθ0 : 0 < Real.sin (Real.pi / 4) ^ 2 *
        Real.sqrt (1 - b ^ 2 * Real.sin (Real.pi / 4) ^ 2) := by
      have hsin : 0 < Real.sin (Real.pi / 4) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      have hw : 0 < 1 - b ^ 2 * Real.sin (Real.pi / 4) ^ 2 := by
        have hs1 : Real.sin (Real.pi / 4) ^ 2 ≤ 1 := Real.sin_sq_le_one _
        nlinarith [sq_nonneg b]
      exact mul_pos (sq_pos_of_pos hsin) (Real.sqrt_pos.mpr hw)
    have hint_pos : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ 2 * Real.sqrt (1 - b ^ 2 * Real.sin θ ^ 2) := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      have hcont : Continuous fun θ : ℝ ↦
          Real.sin θ ^ 2 * Real.sqrt (1 - b ^ 2 * Real.sin θ ^ 2) := by fun_prop
      have h_int : IntegrableOn (fun θ : ℝ ↦
          Real.sin θ ^ 2 * Real.sqrt (1 - b ^ 2 * Real.sin θ ^ 2)) (Set.Ioc 0 (Real.pi / 2)) :=
        hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg
        (fun θ ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) h_int]
      have hopen : IsOpen (Function.support fun θ : ℝ ↦
          Real.sin θ ^ 2 * Real.sqrt (1 - b ^ 2 * Real.sin θ ^ 2)) := hcont.isOpen_support
      have hmem : Real.pi / 4 ∈ (Function.support fun θ : ℝ ↦
          Real.sin θ ^ 2 * Real.sqrt (1 - b ^ 2 * Real.sin θ ^ 2)) ∩ Set.Ioo 0 (Real.pi / 2) :=
        ⟨ne_of_gt hθ0, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hpos_ioo : 0 < volume ((Function.support fun θ : ℝ ↦
          Real.sin θ ^ 2 * Real.sqrt (1 - b ^ 2 * Real.sin θ ^ 2)) ∩ Set.Ioo 0 (Real.pi / 2)) :=
        (hopen.inter isOpen_Ioo).measure_pos volume ⟨Real.pi / 4, hmem⟩
      rw [Measure.restrict_apply' measurableSet_Ioc]
      exact hpos_ioo.trans_le
        (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self))
    unfold hertzUnitJDeriv
    linarith
  refine ⟨hJd_pos_b, ?_⟩
  unfold hertzUnitJDeriv
  have hdiff_pos : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ ^ 2 * (Real.sqrt (1 - a ^ 2 * Real.sin θ ^ 2) -
        Real.sqrt (1 - b ^ 2 * Real.sin θ ^ 2)) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    let g : ℝ → ℝ := fun θ ↦ Real.sin θ ^ 2 *
      (Real.sqrt (1 - a ^ 2 * Real.sin θ ^ 2) - Real.sqrt (1 - b ^ 2 * Real.sin θ ^ 2))
    have hg_cont : Continuous g := by dsimp [g]; fun_prop
    have hg_nn : ∀ θ : ℝ, 0 ≤ g θ := fun θ ↦ by
      refine mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.sqrt_le_sqrt ?_))
      have hab2 : a ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith [ha.1, hb.1]) hab.le
      nlinarith [sq_nonneg (Real.sin θ)]
    have hg_pos_pt : 0 < g (Real.pi / 4) := by
      have hsin : 0 < Real.sin (Real.pi / 4) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      have hsin2 : 0 < Real.sin (Real.pi / 4) ^ 2 := sq_pos_of_pos hsin
      have hw_b : 0 ≤ 1 - b ^ 2 * Real.sin (Real.pi / 4) ^ 2 := by
        have hs1 : Real.sin (Real.pi / 4) ^ 2 ≤ 1 := Real.sin_sq_le_one _
        nlinarith [hb.1, hb.2]
      have hab2 : a ^ 2 < b ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos ha.1, abs_of_pos hb.1])
      have hlt_w : 1 - b ^ 2 * Real.sin (Real.pi / 4) ^ 2 <
          1 - a ^ 2 * Real.sin (Real.pi / 4) ^ 2 := by nlinarith
      exact mul_pos hsin2 (sub_pos.mpr (Real.sqrt_lt_sqrt hw_b hlt_w))
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hg_nn
      (hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self),
      Measure.restrict_apply' measurableSet_Ioc]
    exact ((hg_cont.isOpen_support.inter isOpen_Ioo).measure_pos volume
      ⟨Real.pi / 4, ne_of_gt hg_pos_pt, by linarith [Real.pi_pos],
        by linarith [Real.pi_pos]⟩).trans_le
      (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self))
  have hint_a : IntervalIntegrable
      (fun θ ↦ Real.sin θ ^ 2 * Real.sqrt (1 - a ^ 2 * Real.sin θ ^ 2))
      volume 0 (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2)
  have hint_b : IntervalIntegrable
      (fun θ ↦ Real.sin θ ^ 2 * Real.sqrt (1 - b ^ 2 * Real.sin θ ^ 2))
      volume 0 (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2)
  have hsub : (∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ ^ 2 * (Real.sqrt (1 - a ^ 2 * Real.sin θ ^ 2) -
        Real.sqrt (1 - b ^ 2 * Real.sin θ ^ 2))) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ 2 * Real.sqrt (1 - a ^ 2 * Real.sin θ ^ 2)) -
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ 2 * Real.sqrt (1 - b ^ 2 * Real.sin θ ^ 2)) := by
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub hint_a hint_b
  linarith

private lemma strictConcaveOn_unitJ_mul_deriv :
    StrictConcaveOn ℝ (Set.Icc 0 1) (fun ρ ↦ hertzUnitJ ρ * hertzUnitJDeriv ρ) := by
  let P : ℝ → ℝ := fun ρ ↦ hertzUnitJ ρ * hertzUnitJDeriv ρ
  have hP_cont : ContinuousOn P (Set.Icc 0 1) :=
    continuousOn_hertzUnitJ.mul continuousOn_hertzUnitJDeriv
  have hderiv_P : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      deriv P ρ = hertzUnitJDeriv ρ ^ 2 - hertzUnitJ ρ * hertzUnitJNegSecondDeriv ρ := by
    intro ρ hρ
    have hd : HasDerivAt P
        (hertzUnitJDeriv ρ * hertzUnitJDeriv ρ +
          hertzUnitJ ρ * (-hertzUnitJNegSecondDeriv ρ)) ρ :=
      (hasDerivAt_hertzUnitJ hρ).mul (hasDerivAt_hertzUnitJDeriv hρ)
    rw [hd.deriv]
    ring
  have h_anti : StrictAntiOn (deriv P) (interior (Set.Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    intro a ha b hb hab
    rw [hderiv_P a ha, hderiv_P b hb]
    obtain ⟨hJd_pos_b, hJd_lt⟩ := hertzUnitJDeriv_pos_and_strictAnti ha hb hab
    have hJd_sq_lt : hertzUnitJDeriv b ^ 2 < hertzUnitJDeriv a ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hJd_pos_b, abs_of_pos (hJd_pos_b.trans hJd_lt)]; exact hJd_lt)
    have hJ_le : hertzUnitJ a ≤ hertzUnitJ b := by
      have hdiff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ hertzUnitJ x := fun x hx ↦
        (hasDerivAt_hertzUnitJ ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩).differentiableAt
      have hder_nn : ∀ x ∈ Set.Ioo a b, 0 ≤ deriv hertzUnitJ x := fun x hx ↦ by
        rw [(hasDerivAt_hertzUnitJ ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩).deriv]
        unfold hertzUnitJDeriv
        exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by positivity)
          fun θ _ ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
      exact monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (continuousOn_hertzUnitJ.mono (Set.Icc_subset_Icc ha.1.le hb.2.le))
        (fun x hx ↦
          (hdiff x (Ioo_subset_Icc_self (by rwa [interior_Icc] at hx))).differentiableWithinAt)
        (by rwa [interior_Icc]) (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab.le
    have hJ_nn : 0 ≤ hertzUnitJ a := by
      unfold hertzUnitJ
      exact mul_nonneg (by linarith [ha.1]) (intervalIntegral.integral_nonneg (by positivity)
        fun θ _ ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    have hJ2_nn : 0 ≤ hertzUnitJNegSecondDeriv a := by
      unfold hertzUnitJNegSecondDeriv
      exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by positivity)
        fun θ _ ↦ div_nonneg (mul_nonneg ha.1.le ( by positivity )) (Real.sqrt_nonneg _))
    have hJ2_le : hertzUnitJNegSecondDeriv a ≤ hertzUnitJNegSecondDeriv b := by
      unfold hertzUnitJNegSecondDeriv
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hint_a : IntervalIntegrable
          (fun θ ↦ (a * Real.sin θ ^ 4) / Real.sqrt (1 - a ^ 2 * Real.sin θ ^ 2))
          volume 0 (Real.pi / 2) := by
        refine (Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ ?_).intervalIntegrable
          0 (Real.pi / 2)
        have hs1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
        exact (Real.sqrt_pos.mpr (by nlinarith [ha.1, ha.2, sq_nonneg a])).ne'
      have hint_b : IntervalIntegrable
          (fun θ ↦ (b * Real.sin θ ^ 4) / Real.sqrt (1 - b ^ 2 * Real.sin θ ^ 2))
          volume 0 (Real.pi / 2) := by
        refine (Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ ?_).intervalIntegrable
          0 (Real.pi / 2)
        have hs1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
        exact (Real.sqrt_pos.mpr (by nlinarith [hb.1, hb.2, sq_nonneg b])).ne'
      refine intervalIntegral.integral_mono_on (by positivity) hint_a hint_b fun θ _ ↦ ?_
      have hs1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      have hwb_pos : 0 < Real.sqrt (1 - b ^ 2 * Real.sin θ ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [hb.1, hb.2, sq_nonneg b])
      have hwa_pos : 0 < Real.sqrt (1 - a ^ 2 * Real.sin θ ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [ha.1, ha.2, sq_nonneg a])
      have hsqrt_le : Real.sqrt (1 - b ^ 2 * Real.sin θ ^ 2) ≤
          Real.sqrt (1 - a ^ 2 * Real.sin θ ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        have hab2 : a ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith [ha.1, hb.1]) hab.le
        nlinarith [sq_nonneg (Real.sin θ)]
      rw [div_le_div_iff₀ hwa_pos hwb_pos]
      have hnum : a * Real.sin θ ^ 4 ≤ b * Real.sin θ ^ 4 :=
        mul_le_mul_of_nonneg_right hab.le (by positivity)
      exact mul_le_mul hnum hsqrt_le hwb_pos.le (mul_nonneg hb.1.le (by positivity))
    have hprod_le : hertzUnitJ a * hertzUnitJNegSecondDeriv a ≤
        hertzUnitJ b * hertzUnitJNegSecondDeriv b :=
      mul_le_mul hJ_le hJ2_le hJ2_nn (hJ_nn.trans hJ_le)
    linarith
  exact StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1) hP_cont h_anti

/-! ### Elementary trigonometric integrals and numerical enclosure of $\rho^\star$ -/

private lemma integral_cos_sq_half_pi :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2) = Real.pi / 4 := by
  let F : ℝ → ℝ := fun θ ↦ θ / 2 + Real.sin θ * Real.cos θ / 2
  have hd : ∀ θ ∈ Set.uIcc 0 (Real.pi / 2), HasDerivAt F (Real.cos θ ^ 2) θ := by
    intro θ _
    have hsc : HasDerivAt (fun t ↦ Real.sin t * Real.cos t)
        (Real.cos θ ^ 2 - Real.sin θ ^ 2) θ :=
      ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).congr_deriv (by ring)
    refine (((hasDerivAt_id θ).div_const 2).add (hsc.div_const 2)).congr_deriv ?_
    have h1 := Real.sin_sq_add_cos_sq θ
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 2).intervalIntegrable 0 (Real.pi / 2))]
  simp [F]
  ring

private lemma integral_sin_sq_half_pi :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2) = Real.pi / 4 := by
  have hsum : (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ ^ 2 + Real.cos θ ^ 2)) =
      Real.pi / 2 := by
    simp [Real.sin_sq_add_cos_sq]
  have hsplit := intervalIntegral.integral_add
    ((by fun_prop : Continuous fun θ ↦ Real.sin θ ^ 2).intervalIntegrable
      (μ := volume) 0 (Real.pi / 2))
    ((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 2).intervalIntegrable
      (μ := volume) 0 (Real.pi / 2))
  linarith [integral_cos_sq_half_pi, hsum, hsplit]

private lemma integral_cos_sq_mul_sin_sq_half_pi :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * Real.sin θ ^ 2) = Real.pi / 16 := by
  let F : ℝ → ℝ := fun θ ↦ θ / 8 - Real.sin (4 * θ) / 32
  have hd : ∀ θ ∈ Set.uIcc 0 (Real.pi / 2), HasDerivAt F (Real.cos θ ^ 2 * Real.sin θ ^ 2) θ := by
    intro θ _
    have h4 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 θ :=
      ((hasDerivAt_id θ).const_mul (4 : ℝ)).congr_deriv (by ring)
    have hsin4 : HasDerivAt (fun t ↦ Real.sin (4 * t)) (Real.cos (4 * θ) * 4) θ :=
      (Real.hasDerivAt_sin (4 * θ)).comp θ h4
    refine (((hasDerivAt_id θ).div_const 8).sub (hsin4.div_const 32)).congr_deriv ?_
    have hc4 : Real.cos (4 * θ) = Real.cos (2 * (2 * θ)) := by ring_nf
    rw [hc4, Real.cos_two_mul, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (Real.cos θ ^ 2 - Real.sin θ ^ 2)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 2 * Real.sin θ ^ 2).intervalIntegrable
      0 (Real.pi / 2))]
  have h4pi : 4 * (Real.pi / 2) = 2 * Real.pi := by ring
  simp [F, h4pi, Real.sin_two_pi]
  ring

private lemma integral_sin_pow_four_half_pi :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 4) = 3 * Real.pi / 16 := by
  have hpt : (fun θ : ℝ ↦ Real.sin θ ^ 4) =
      fun θ : ℝ ↦ Real.sin θ ^ 2 - Real.cos θ ^ 2 * Real.sin θ ^ 2 := by
    ext θ
    have h := Real.sin_sq_add_cos_sq θ
    nlinarith
  rw [hpt, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun θ ↦ Real.sin θ ^ 2).intervalIntegrable 0 (Real.pi / 2))
    ((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 2 * Real.sin θ ^ 2).intervalIntegrable
      0 (Real.pi / 2)),
    integral_sin_sq_half_pi, integral_cos_sq_mul_sin_sq_half_pi]
  ring

private lemma hertzUnitJ_bounds_of_le_two_fifths {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_le : ρ ≤ 2 / 5) :
    2 * ρ * (Real.pi / 4 - (11 / 20) * ρ ^ 2 * (Real.pi / 16)) ≤ hertzUnitJ ρ ∧
      hertzUnitJ ρ ≤ 2 * ρ * (Real.pi / 4 - (1 / 2) * ρ ^ 2 * (Real.pi / 16)) := by
  have hsqrt_bounds : ∀ θ : ℝ,
      1 - (11 / 20) * (ρ ^ 2 * Real.sin θ ^ 2) ≤ Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2) ∧
        Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2) ≤ 1 - (1 / 2) * (ρ ^ 2 * Real.sin θ ^ 2) := by
    intro θ
    set x := ρ ^ 2 * Real.sin θ ^ 2
    have hx_nn : 0 ≤ x := mul_nonneg (sq_nonneg ρ) (sq_nonneg _)
    have hx_le : x ≤ 4 / 25 := by
      have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      have hr2 : ρ ^ 2 ≤ 4 / 25 := by nlinarith
      nlinarith
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - (11 / 20) * x)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    · rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
  have hint_mid : IntervalIntegrable
      (fun θ ↦ Real.cos θ ^ 2 * Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2))
      volume 0 (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2)
  have hint_lo : IntervalIntegrable
      (fun θ ↦ Real.cos θ ^ 2 * (1 - (11 / 20) * (ρ ^ 2 * Real.sin θ ^ 2)))
      volume 0 (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2)
  have hint_hi : IntervalIntegrable
      (fun θ ↦ Real.cos θ ^ 2 * (1 - (1 / 2) * (ρ ^ 2 * Real.sin θ ^ 2)))
      volume 0 (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2)
  have hlo := intervalIntegral.integral_mono_on (by positivity) hint_lo hint_mid fun θ _ ↦
    mul_le_mul_of_nonneg_left (hsqrt_bounds θ).1 (sq_nonneg _)
  have hhi := intervalIntegral.integral_mono_on (by positivity) hint_mid hint_hi fun θ _ ↦
    mul_le_mul_of_nonneg_left (hsqrt_bounds θ).2 (sq_nonneg _)
  have heval : ∀ c : ℝ,
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * (1 - c * (ρ ^ 2 * Real.sin θ ^ 2))) =
        Real.pi / 4 - c * ρ ^ 2 * (Real.pi / 16) := by
    intro c
    have hpt : (fun θ : ℝ ↦ Real.cos θ ^ 2 * (1 - c * (ρ ^ 2 * Real.sin θ ^ 2))) =
        fun θ : ℝ ↦ Real.cos θ ^ 2 - (c * ρ ^ 2) * (Real.cos θ ^ 2 * Real.sin θ ^ 2) := by
      ext θ; ring
    rw [hpt, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 2).intervalIntegrable 0 (Real.pi / 2))
      (((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 2 * Real.sin θ ^ 2).intervalIntegrable
        0 (Real.pi / 2)).const_mul _),
      intervalIntegral.integral_const_mul, integral_cos_sq_half_pi,
      integral_cos_sq_mul_sin_sq_half_pi]
  rw [heval (11 / 20)] at hlo
  rw [heval (1 / 2)] at hhi
  unfold hertzUnitJ
  exact ⟨mul_le_mul_of_nonneg_left hlo (by linarith),
    mul_le_mul_of_nonneg_left hhi (by linarith)⟩

private lemma hertzUnitJDeriv_bounds_of_le_two_fifths {ρ : ℝ} (hρ_nn : 0 ≤ ρ)
    (hρ_le : ρ ≤ 2 / 5) :
    2 * (Real.pi / 4 - (11 / 20) * ρ ^ 2 * (3 * Real.pi / 16)) ≤ hertzUnitJDeriv ρ ∧
      hertzUnitJDeriv ρ ≤ 2 * (Real.pi / 4 - (1 / 2) * ρ ^ 2 * (3 * Real.pi / 16)) := by
  have hsqrt_bounds : ∀ θ : ℝ,
      1 - (11 / 20) * (ρ ^ 2 * Real.sin θ ^ 2) ≤ Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2) ∧
        Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2) ≤ 1 - (1 / 2) * (ρ ^ 2 * Real.sin θ ^ 2) := by
    intro θ
    set x := ρ ^ 2 * Real.sin θ ^ 2
    have hx_nn : 0 ≤ x := mul_nonneg (sq_nonneg ρ) (sq_nonneg _)
    have hx_le : x ≤ 4 / 25 := by
      have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      have hr2 : ρ ^ 2 ≤ 4 / 25 := by nlinarith
      nlinarith
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - (11 / 20) * x)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    · rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
  have hint_mid : IntervalIntegrable
      (fun θ ↦ Real.sin θ ^ 2 * Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2))
      volume 0 (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2)
  have hint_lo : IntervalIntegrable
      (fun θ ↦ Real.sin θ ^ 2 * (1 - (11 / 20) * (ρ ^ 2 * Real.sin θ ^ 2)))
      volume 0 (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2)
  have hint_hi : IntervalIntegrable
      (fun θ ↦ Real.sin θ ^ 2 * (1 - (1 / 2) * (ρ ^ 2 * Real.sin θ ^ 2)))
      volume 0 (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2)
  have hlo := intervalIntegral.integral_mono_on (by positivity) hint_lo hint_mid fun θ _ ↦
    mul_le_mul_of_nonneg_left (hsqrt_bounds θ).1 (sq_nonneg _)
  have hhi := intervalIntegral.integral_mono_on (by positivity) hint_mid hint_hi fun θ _ ↦
    mul_le_mul_of_nonneg_left (hsqrt_bounds θ).2 (sq_nonneg _)
  have heval : ∀ c : ℝ,
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * (1 - c * (ρ ^ 2 * Real.sin θ ^ 2))) =
        Real.pi / 4 - c * ρ ^ 2 * (3 * Real.pi / 16) := by
    intro c
    have hpt : (fun θ : ℝ ↦ Real.sin θ ^ 2 * (1 - c * (ρ ^ 2 * Real.sin θ ^ 2))) =
        fun θ : ℝ ↦ Real.sin θ ^ 2 - (c * ρ ^ 2) * Real.sin θ ^ 4 := by
      ext θ; ring
    rw [hpt, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun θ ↦ Real.sin θ ^ 2).intervalIntegrable 0 (Real.pi / 2))
      (((by fun_prop : Continuous fun θ ↦ Real.sin θ ^ 4).intervalIntegrable
        0 (Real.pi / 2)).const_mul _),
      intervalIntegral.integral_const_mul, integral_sin_sq_half_pi,
      integral_sin_pow_four_half_pi]
  rw [heval (11 / 20)] at hlo
  rw [heval (1 / 2)] at hhi
  unfold hertzUnitJDeriv
  exact ⟨by linarith, by linarith⟩

/-- Explicit inequality $G_1(2/5) > G_1(3/10)$ on the dimensionless residual profile. -/
theorem hertzUnitG_three_tenths_lt_two_fifths :
    hertzUnitG (3 / 10) < hertzUnitG (2 / 5) := by
  have hj04 := (hertzUnitJ_bounds_of_le_two_fifths (ρ := 2 / 5) (by norm_num) le_rfl).2
  have hj03 := (hertzUnitJ_bounds_of_le_two_fifths (ρ := 3 / 10) (by norm_num) (by norm_num)).1
  have hpi_lo := Real.pi_gt_d4
  have hpi_hi := Real.pi_lt_d4
  have hj04_nn : 0 ≤ hertzUnitJ (2 / 5) := by
    have h := (hertzUnitJ_bounds_of_le_two_fifths (ρ := 2 / 5) (by norm_num) le_rfl).1
    linarith
  have hj03_pos :
      0 < 2 * (3 / 10 : ℝ) * (Real.pi / 4 - (11 / 20) * (3 / 10) ^ 2 * (Real.pi / 16)) := by
    linarith
  have hsq04 : hertzUnitJ (2 / 5) ^ 2 ≤
      (2 * (2 / 5 : ℝ) * (Real.pi / 4 - (1 / 2) * (2 / 5) ^ 2 * (Real.pi / 16))) ^ 2 :=
    sq_le_sq' (by linarith) hj04
  have hsq03 : (2 * (3 / 10 : ℝ) * (Real.pi / 4 - (11 / 20) * (3 / 10) ^ 2 * (Real.pi / 16))) ^ 2 ≤
      hertzUnitJ (3 / 10) ^ 2 :=
    sq_le_sq' (by linarith) hj03
  unfold hertzUnitG
  nlinarith

private lemma hertzUnitJ_mul_deriv_bounds_aux :
    hertzUnitJ (19 / 50) * hertzUnitJDeriv (19 / 50) < 8 / 9 ∧
      8 / 9 < hertzUnitJ (2 / 5) * hertzUnitJDeriv (2 / 5) ∧
      hertzUnitJ 1 * hertzUnitJDeriv 1 = 8 / 9 := by
  have hpi_lo := Real.pi_gt_d4
  have hpi_hi := Real.pi_lt_d4
  refine ⟨?_, ?_, ?_⟩
  · have hj := (hertzUnitJ_bounds_of_le_two_fifths (ρ := 19 / 50) (by norm_num) (by norm_num)).2
    have hjd := (hertzUnitJDeriv_bounds_of_le_two_fifths (ρ := 19 / 50)
      (by norm_num) (by norm_num)).2
    have hj_nn : 0 ≤ hertzUnitJ (19 / 50) := by
      have h := (hertzUnitJ_bounds_of_le_two_fifths (ρ := 19 / 50) (by norm_num) (by norm_num)).1
      linarith
    have hjd_nn : 0 ≤ hertzUnitJDeriv (19 / 50) := by
      have h := (hertzUnitJDeriv_bounds_of_le_two_fifths (ρ := 19 / 50)
        (by norm_num) (by norm_num)).1
      linarith
    nlinarith
  · have hj := (hertzUnitJ_bounds_of_le_two_fifths (ρ := 2 / 5) (by norm_num) le_rfl).1
    have hjd := (hertzUnitJDeriv_bounds_of_le_two_fifths (ρ := 2 / 5) (by norm_num) le_rfl).1
    nlinarith
  · have hJ1 : hertzUnitJ 1 = 4 / 3 := by
      have h := hertzOverlapJ_eq_trigIntegral one_pos le_rfl
      rw [hertzOverlapJ_self one_pos, div_self one_ne_zero] at h
      simpa [hertzUnitJ] using h.symm
    have hJd1 : hertzUnitJDeriv 1 = 2 / 3 := by
      unfold hertzUnitJDeriv
      have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ ^ 2 * Real.sqrt (1 - 1 ^ 2 * Real.sin θ ^ 2)) =
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * Real.cos θ := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le (by positivity), Set.mem_Icc] at hθ
        have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ.2⟩
        rw [one_pow, one_mul, ← Real.cos_sq', Real.sqrt_sq hcos]
      rw [hcongr]
      let F : ℝ → ℝ := fun θ ↦ Real.sin θ ^ 3 / 3
      have hd : ∀ θ ∈ Set.uIcc 0 (Real.pi / 2), HasDerivAt F (Real.sin θ ^ 2 * Real.cos θ) θ := by
        intro θ _
        exact ((HasDerivAt.pow (Real.hasDerivAt_sin θ) 3).div_const 3).congr_deriv (by
          simp only [Nat.reduceSub, Nat.cast_ofNat]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2))]
      simp [F]
      ring
    rw [hJ1, hJd1]
    norm_num

/-- Rational enclosure $\frac{19}{50} < \rho^\star < \frac{2}{5}$ and exact stationary equation
$\frac{4}{3} - \frac{3}{2} J_1(\rho^\star) J_1'(\rho^\star) = 0$ at `hertzGreedyCriticalRatio`. -/
theorem hertzGreedyCriticalRatio_bounds :
    19 / 50 < hertzGreedyCriticalRatio ∧
      hertzGreedyCriticalRatio < 2 / 5 ∧
      4 / 3 - (3 / 2) *
        (hertzUnitJ hertzGreedyCriticalRatio * hertzUnitJDeriv hertzGreedyCriticalRatio) = 0 := by
  let P : ℝ → ℝ := fun ρ ↦ hertzUnitJ ρ * hertzUnitJDeriv ρ
  let S : Set ℝ := {ρ ∈ Set.Ico (0 : ℝ) 1 | 0 < 4 / 3 - (3 / 2) * P ρ}
  obtain ⟨hP_038, hP_040, hP_1⟩ := hertzUnitJ_mul_deriv_bounds_aux
  have hP_above_after_040 : ∀ ρ ∈ Set.Ico (2 / 5 : ℝ) 1, 8 / 9 < P ρ := by
    intro ρ hρ
    rcases eq_or_lt_of_le hρ.1 with rfl | hgt
    · exact hP_040
    · have hconc := strictConcaveOn_unitJ_mul_deriv
      let t : ℝ := (ρ - 2 / 5) / (1 - 2 / 5)
      have ht0 : 0 < t := div_pos (by linarith) (by norm_num)
      have ht1 : 0 < 1 - t := by
        have : 1 - t = (1 - ρ) / (1 - 2 / 5) := by dsimp [t]; ring
        rw [this]
        exact div_pos (by linarith [hρ.2]) (by norm_num)
      have hcomb : (1 - t) • (2 / 5 : ℝ) + t • (1 : ℝ) = ρ := by
        dsimp [t]; ring
      have hstrict := hconc.2 (by norm_num : (2 / 5 : ℝ) ∈ Set.Icc 0 1)
        (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) (by norm_num) ht1 ht0 (by ring)
      rw [hcomb] at hstrict
      dsimp only at hstrict
      dsimp [P] at hP_040 hP_1 ⊢
      rw [hP_1, smul_eq_mul, smul_eq_mul] at hstrict
      nlinarith
  have hS_bdd : BddAbove S := ⟨1, fun x hx ↦ hx.1.2.le⟩
  have hP_cont : ContinuousOn P (Set.Icc 0 1) :=
    continuousOn_hertzUnitJ.mul continuousOn_hertzUnitJDeriv
  have hnhds1 : ∀ᶠ x in nhdsWithin (19 / 50 : ℝ) (Set.Icc 0 1), P x < 8 / 9 :=
    (hP_cont (19 / 50) (by norm_num)).eventually (gt_mem_nhds hP_038)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds1
  obtain ⟨δ₁, hδ₁, hball₁⟩ := hnhds1
  let x₁ : ℝ := min (2 / 5) (19 / 50 + δ₁ / 2)
  have hx₁_gt : 19 / 50 < x₁ := lt_min (by norm_num) (by linarith)
  have hx₁_Icc : x₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith, (min_le_left _ _).trans (by norm_num)⟩
  have hx₁_dist : dist x₁ (19 / 50) < δ₁ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    have hle : x₁ ≤ 19 / 50 + δ₁ / 2 := min_le_right _ _
    linarith
  have hx₁_mem : x₁ ∈ S :=
    ⟨⟨hx₁_Icc.1, (min_le_left _ _).trans_lt (by norm_num)⟩,
      by linarith [hball₁ hx₁_dist hx₁_Icc]⟩
  have hcrit_gt : 19 / 50 < hertzGreedyCriticalRatio :=
    hx₁_gt.trans_le (le_csSup hS_bdd hx₁_mem)
  have hnhds2 : ∀ᶠ x in nhdsWithin (2 / 5 : ℝ) (Set.Icc 0 1), 8 / 9 < P x :=
    (hP_cont (2 / 5) (by norm_num)).eventually (lt_mem_nhds hP_040)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds2
  obtain ⟨δ₂, hδ₂, hball₂⟩ := hnhds2
  let x₂ : ℝ := max (19 / 50) (2 / 5 - δ₂ / 2)
  have hx₂_lt : x₂ < 2 / 5 := max_lt (by norm_num) (by linarith)
  have hS_le_x₂ : ∀ x ∈ S, x ≤ x₂ := by
    intro x hx
    by_contra hgt
    push Not at hgt
    by_cases hx_ge : 2 / 5 ≤ x
    · have h89 := hP_above_after_040 x ⟨hx_ge, hx.1.2⟩
      linarith [hx.2]
    · push Not at hx_ge
      have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.1, hx.1.2.le⟩
      have hdist : dist x (2 / 5) < δ₂ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have hle : 2 / 5 - δ₂ / 2 ≤ x₂ := le_max_right _ _
        linarith
      have h89 := hball₂ hdist hx_Icc
      linarith [hx.2]
  have hcrit_lt : hertzGreedyCriticalRatio < 2 / 5 :=
    (csSup_le ⟨x₁, hx₁_mem⟩ hS_le_x₂).trans_lt hx₂_lt
  have hcrit_Icc : hertzGreedyCriticalRatio ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith⟩
  have hP_crit : P hertzGreedyCriticalRatio = 8 / 9 := by
    rcases lt_trichotomy (P hertzGreedyCriticalRatio) (8 / 9) with hlt | heq | hgt
    · have hnhds3 : ∀ᶠ x in nhdsWithin hertzGreedyCriticalRatio (Set.Icc 0 1), P x < 8 / 9 :=
        (hP_cont hertzGreedyCriticalRatio hcrit_Icc).eventually (gt_mem_nhds hlt)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds3
      obtain ⟨δ₃, hδ₃, hball₃⟩ := hnhds3
      let x₃ : ℝ := min (2 / 5) (hertzGreedyCriticalRatio + δ₃ / 2)
      have hx₃_gt : hertzGreedyCriticalRatio < x₃ := lt_min hcrit_lt (by linarith)
      have hx₃_Icc : x₃ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith, (min_le_left _ _).trans (by norm_num)⟩
      have hx₃_dist : dist x₃ hertzGreedyCriticalRatio < δ₃ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have hle : x₃ ≤ hertzGreedyCriticalRatio + δ₃ / 2 := min_le_right _ _
        linarith
      have hx₃_mem : x₃ ∈ S :=
        ⟨⟨hx₃_Icc.1, (min_le_left _ _).trans_lt (by norm_num)⟩,
          by linarith [hball₃ hx₃_dist hx₃_Icc]⟩
      have hle3 : x₃ ≤ hertzGreedyCriticalRatio := le_csSup hS_bdd hx₃_mem
      linarith
    · exact heq
    · have hnhds4 : ∀ᶠ x in nhdsWithin hertzGreedyCriticalRatio (Set.Icc 0 1), 8 / 9 < P x :=
        (hP_cont hertzGreedyCriticalRatio hcrit_Icc).eventually (lt_mem_nhds hgt)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds4
      obtain ⟨δ₄, hδ₄, hball₄⟩ := hnhds4
      let x₄ : ℝ := max (19 / 50) (hertzGreedyCriticalRatio - δ₄ / 2)
      have hx₄_lt : x₄ < hertzGreedyCriticalRatio := max_lt hcrit_gt (by linarith)
      have hS_le_x₄ : ∀ x ∈ S, x ≤ x₄ := by
        intro x hx
        have hx_le_crit : x ≤ hertzGreedyCriticalRatio := le_csSup hS_bdd hx
        by_contra hgt_x
        push Not at hgt_x
        have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.1, hx.1.2.le⟩
        have hdist : dist x hertzGreedyCriticalRatio < δ₄ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith)]
          have hle : hertzGreedyCriticalRatio - δ₄ / 2 ≤ x₄ := le_max_right _ _
          linarith
        have h89 := hball₄ hdist hx_Icc
        linarith [hx.2]
      have hle4 : hertzGreedyCriticalRatio ≤ x₄ := csSup_le ⟨x₁, hx₁_mem⟩ hS_le_x₄
      linarith
  exact ⟨hcrit_gt, hcrit_lt, by dsimp [P] at hP_crit; linarith⟩

private lemma hasDerivAt_hertzUnitG {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt hertzUnitG
      (4 / 3 - (3 / 2) * (hertzUnitJ ρ * hertzUnitJDeriv ρ)) ρ := by
  unfold hertzUnitG
  have hd1 : HasDerivAt (fun x : ℝ ↦ 4 * x / 3) (4 / 3) ρ :=
    (((hasDerivAt_id ρ).const_mul 4).div_const 3).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ ↦ (3 / 4) * hertzUnitJ x ^ 2)
      ((3 / 2) * (hertzUnitJ ρ * hertzUnitJDeriv ρ)) ρ := by
    simp_rw [sq]
    exact (((hasDerivAt_hertzUnitJ hρ).mul (hasDerivAt_hertzUnitJ hρ)).const_mul
      (3 / 4)).congr_deriv (by ring)
  exact hd1.sub hd2

private lemma continuousOn_hertzUnitG : ContinuousOn hertzUnitG (Set.Icc 0 1) := by
  unfold hertzUnitG
  exact ((continuousOn_const.mul continuousOn_id).div_const 3).sub
    (continuousOn_const.mul (continuousOn_hertzUnitJ.pow 2))

/-- Strict monotone increase of $G_1$ on $[0, \rho^\star]$. -/
theorem strictMonoOn_hertzUnitG_le :
    StrictMonoOn hertzUnitG (Set.Icc 0 hertzGreedyCriticalRatio) := by
  obtain ⟨hgt, hlt, hroot⟩ := hertzGreedyCriticalRatio_bounds
  have hcrit_pos : 0 < hertzGreedyCriticalRatio := by linarith
  have hcrit_lt1 : hertzGreedyCriticalRatio < 1 := by linarith
  have hP_1 : hertzUnitJ 1 * hertzUnitJDeriv 1 = 8 / 9 := hertzUnitJ_mul_deriv_bounds_aux.2.2
  have hP_crit : hertzUnitJ hertzGreedyCriticalRatio *
      hertzUnitJDeriv hertzGreedyCriticalRatio = 8 / 9 := by linarith
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 hertzGreedyCriticalRatio)
    (continuousOn_hertzUnitG.mono (Set.Icc_subset_Icc_right hcrit_lt1.le)) fun ρ hρ ↦ ?_
  rw [interior_Icc] at hρ
  have hρ_ioo : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hρ.1, hρ.2.trans hcrit_lt1⟩
  rw [(hasDerivAt_hertzUnitG hρ_ioo).deriv]
  by_contra hle
  push Not at hle
  have hge_89 : 8 / 9 ≤ hertzUnitJ ρ * hertzUnitJDeriv ρ := by linarith
  let t : ℝ := (hertzGreedyCriticalRatio - ρ) / (1 - ρ)
  have h1ρ : 1 - ρ ≠ 0 := by linarith [hρ_ioo.2]
  have ht0 : 0 < t := div_pos (by linarith [hρ.2]) (by linarith [hρ_ioo.2])
  have ht1 : 0 < 1 - t := by
    have : 1 - t = (1 - hertzGreedyCriticalRatio) / (1 - ρ) := by
      dsimp [t]; field_simp [h1ρ]; ring
    rw [this]
    exact div_pos (by linarith) (by linarith [hρ_ioo.2])
  have hcomb : (1 - t) • ρ + t • (1 : ℝ) = hertzGreedyCriticalRatio := by
    dsimp [t]; field_simp [h1ρ]; ring
  have hstrict := strictConcaveOn_unitJ_mul_deriv.2 ⟨hρ.1.le, hρ_ioo.2.le⟩
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) (ne_of_lt hρ_ioo.2) ht1 ht0 (by ring)
  rw [hcomb] at hstrict
  dsimp only at hstrict
  rw [hP_crit, hP_1, smul_eq_mul, smul_eq_mul] at hstrict
  nlinarith

/-- Strict monotone decrease of $G_1$ on $[\rho^\star, 1]$. -/
theorem strictAntiOn_hertzUnitG_ge :
    StrictAntiOn hertzUnitG (Set.Icc hertzGreedyCriticalRatio 1) := by
  obtain ⟨hgt, hlt, hroot⟩ := hertzGreedyCriticalRatio_bounds
  have hcrit_pos : 0 < hertzGreedyCriticalRatio := by linarith
  have hcrit_lt1 : hertzGreedyCriticalRatio < 1 := by linarith
  have hP_1 : hertzUnitJ 1 * hertzUnitJDeriv 1 = 8 / 9 := hertzUnitJ_mul_deriv_bounds_aux.2.2
  have hP_crit : hertzUnitJ hertzGreedyCriticalRatio *
      hertzUnitJDeriv hertzGreedyCriticalRatio = 8 / 9 := by linarith
  refine strictAntiOn_of_deriv_neg (convex_Icc hertzGreedyCriticalRatio 1)
    (continuousOn_hertzUnitG.mono (Set.Icc_subset_Icc_left hcrit_pos.le)) fun ρ hρ ↦ ?_
  rw [interior_Icc] at hρ
  have hρ_ioo : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hcrit_pos.trans hρ.1, hρ.2⟩
  rw [(hasDerivAt_hertzUnitG hρ_ioo).deriv]
  let t : ℝ := (ρ - hertzGreedyCriticalRatio) / (1 - hertzGreedyCriticalRatio)
  have h1c : 1 - hertzGreedyCriticalRatio ≠ 0 := by linarith
  have ht0 : 0 < t := div_pos (by linarith [hρ.1]) (by linarith)
  have ht1 : 0 < 1 - t := by
    have : 1 - t = (1 - ρ) / (1 - hertzGreedyCriticalRatio) := by
      dsimp [t]; field_simp [h1c]; ring
    rw [this]
    exact div_pos (by linarith [hρ.2]) (by linarith)
  have hcomb : (1 - t) • hertzGreedyCriticalRatio + t • (1 : ℝ) = ρ := by
    dsimp [t]; field_simp [h1c]; ring
  have hstrict := strictConcaveOn_unitJ_mul_deriv.2 ⟨hcrit_pos.le, hcrit_lt1.le⟩
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) (ne_of_lt hcrit_lt1) ht1 ht0 (by ring)
  rw [hcomb] at hstrict
  dsimp only at hstrict
  rw [hP_crit, hP_1, smul_eq_mul, smul_eq_mul] at hstrict
  nlinarith

/-! ### Case-1 Counterexample and Sharp Repaired Global Maximization Theorem -/

/-- Counterexample to unconditional lower-endpoint maximization of the Step-2 cone residual: on the
parameter rectangle $[\underline{a}, \overline{a}] \times [\underline{p}, \overline{p}] =
[3/10, 1] \times [1/2, 1]$ (satisfying $0 < \underline{a} < \overline{a}$ and
$0 < \underline{p} < \overline{p}$), the interior point $(2/5, 1)$ achieves a strictly larger
Step-2 squared residual $\mathcal{F}$ than $(\underline{a}, \overline{p}) = (3/10, 1)$. -/
theorem not_hertzGreedyStep2_always_lower_endpoint :
    ∃ (aMin aMax pMin pMax aInt : ℝ),
      0 < aMin ∧ aMin < aMax ∧ 0 < pMin ∧ pMin < pMax ∧
      aInt ∈ Set.Icc aMin aMax ∧
      hertzStep2ResidualF aMax aMin pMax < hertzStep2ResidualF aMax aInt pMax := by
  refine ⟨3 / 10, 1, 1 / 2, 1, 2 / 5, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [hertzStep2ResidualF_def, hertzStep2ResidualF_def,
    hertzStep2ProfileG_eq_mul_hertzUnitG (by norm_num) (by norm_num),
    hertzStep2ProfileG_eq_mul_hertzUnitG (by norm_num) (by norm_num)]
  simpa using hertzUnitG_three_tenths_lt_two_fifths

/-- Sharp Step-2 maximization theorem: for all $0 < \underline{a} < \overline{a}$,
$0 \le \underline{p} \le \overline{p}$, and $0 < \overline{p}$, the Step-2 squared $L^2(\mathbb{R})$
residual $\mathcal{F}_{\overline{a}}(a,p)$ on $[\underline{a}, \overline{a}] \times
[\underline{p}, \overline{p}]$ attains its unique global maximum at
$(a^\star, \overline{p}) \in [\underline{a}, \overline{a}) \times [\underline{p}, \overline{p}]$
where $a^\star = \max(\underline{a}, \rho^\star \overline{a})$. -/
theorem hertzGreedyStep2_unique_maximizer {aMin aMax pMin pMax : ℝ}
    (haMin : 0 < aMin) (haLt : aMin < aMax) (hpMin : 0 ≤ pMin) (hpLe : pMin ≤ pMax)
    (hpMax : 0 < pMax) :
    let aStar : ℝ := max aMin (hertzGreedyCriticalRatio * aMax)
    (aStar, pMax) ∈ Set.Ico aMin aMax ×ˢ Set.Icc pMin pMax ∧
      ∀ a ∈ Set.Icc aMin aMax, ∀ p ∈ Set.Icc pMin pMax,
        hertzStep2ResidualF aMax a p ≤ hertzStep2ResidualF aMax aStar pMax ∧
          (hertzStep2ResidualF aMax a p = hertzStep2ResidualF aMax aStar pMax ↔
            (a, p) = (aStar, pMax)) := by
  intro aStar
  obtain ⟨hcrit_gt, hcrit_lt, _⟩ := hertzGreedyCriticalRatio_bounds
  have haMax : 0 < aMax := haMin.trans haLt
  have haStar_ge : aMin ≤ aStar := le_max_left _ _
  have haStar_lt : aStar < aMax := max_lt haLt (by nlinarith)
  have haStar_pos : 0 < aStar := haMin.trans_le haStar_ge
  let ρStar : ℝ := aStar / aMax
  have hρStar_eq : ρStar = max (aMin / aMax) hertzGreedyCriticalRatio := by
    dsimp [ρStar, aStar]
    rcases le_total aMin (hertzGreedyCriticalRatio * aMax) with h | h
    · have hdiv : aMin / aMax ≤ hertzGreedyCriticalRatio := (div_le_iff₀ haMax).mpr h
      rw [max_eq_right h, max_eq_right hdiv, mul_div_cancel_right₀ _ haMax.ne']
    · have hdiv : hertzGreedyCriticalRatio ≤ aMin / aMax := (le_div_iff₀ haMax).mpr h
      rw [max_eq_left h, max_eq_left hdiv]
  have hρStar_ge_crit : hertzGreedyCriticalRatio ≤ ρStar := by
    rw [hρStar_eq]; exact le_max_right _ _
  have hρStar_lt1 : ρStar < 1 := (div_lt_one haMax).mpr haStar_lt
  have hG1_1 : hertzUnitG 1 = 0 := by
    have hJ1 : hertzUnitJ 1 = 4 / 3 := by
      have h := hertzOverlapJ_eq_trigIntegral one_pos le_rfl
      rw [hertzOverlapJ_self one_pos, div_self one_ne_zero] at h
      simpa [hertzUnitJ] using h.symm
    unfold hertzUnitG
    rw [hJ1]
    ring
  have hG1_pos : 0 < hertzUnitG ρStar := by
    rw [← hG1_1]
    exact strictAntiOn_hertzUnitG_ge ⟨hρStar_ge_crit, hρStar_lt1.le⟩ ⟨by linarith, le_rfl⟩
      hρStar_lt1
  refine ⟨⟨⟨haStar_ge, haStar_lt⟩, ⟨hpLe, le_rfl⟩⟩, fun a ha p hp ↦ ?_⟩
  have ha_pos : 0 < a := haMin.trans_le ha.1
  let ρ : ℝ := a / aMax
  have hρ_le1 : ρ ≤ 1 := (div_le_one haMax).mpr ha.2
  have hρ_ge_min : aMin / aMax ≤ ρ := div_le_div_of_nonneg_right ha.1 haMax.le
  have hG1_cmp :
      hertzUnitG ρ ≤ hertzUnitG ρStar ∧ (hertzUnitG ρ = hertzUnitG ρStar ↔ ρ = ρStar) := by
    by_cases hcase : aMin / aMax ≤ hertzGreedyCriticalRatio
    · have hρStar_crit : ρStar = hertzGreedyCriticalRatio := by
        rw [hρStar_eq, max_eq_right hcase]
      rw [hρStar_crit]
      by_cases hρ_le_crit : ρ ≤ hertzGreedyCriticalRatio
      · have hmem1 : ρ ∈ Set.Icc 0 hertzGreedyCriticalRatio :=
          ⟨(div_pos ha_pos haMax).le, hρ_le_crit⟩
        have hmem2 : hertzGreedyCriticalRatio ∈ Set.Icc 0 hertzGreedyCriticalRatio :=
          ⟨by linarith, le_rfl⟩
        refine ⟨strictMonoOn_hertzUnitG_le.monotoneOn hmem1 hmem2 hρ_le_crit, ?_⟩
        constructor
        · intro heq
          by_contra hne
          exact ne_of_lt (strictMonoOn_hertzUnitG_le hmem1 hmem2
            (lt_of_le_of_ne hρ_le_crit hne)) heq
        · intro h
          rw [h]
      · push Not at hρ_le_crit
        have hmem1 : hertzGreedyCriticalRatio ∈ Set.Icc hertzGreedyCriticalRatio 1 :=
          ⟨le_rfl, by linarith⟩
        have hmem2 : ρ ∈ Set.Icc hertzGreedyCriticalRatio 1 := ⟨hρ_le_crit.le, hρ_le1⟩
        have hlt_G := strictAntiOn_hertzUnitG_ge hmem1 hmem2 hρ_le_crit
        exact ⟨hlt_G.le, ⟨fun heq ↦ (ne_of_lt hlt_G heq).elim, fun h ↦ by linarith⟩⟩
    · push Not at hcase
      have hρStar_min : ρStar = aMin / aMax := by
        rw [hρStar_eq, max_eq_left hcase.le]
      rw [hρStar_min]
      have hmem1 : aMin / aMax ∈ Set.Icc hertzGreedyCriticalRatio 1 :=
        ⟨hcase.le, (div_lt_one haMax).mpr haLt |>.le⟩
      have hmem2 : ρ ∈ Set.Icc hertzGreedyCriticalRatio 1 :=
        ⟨hcase.le.trans hρ_ge_min, hρ_le1⟩
      rcases eq_or_lt_of_le hρ_ge_min with heq_ρ | hlt_ρ
      · exact ⟨by rw [heq_ρ], by simp [heq_ρ.symm]⟩
      · have hlt_G := strictAntiOn_hertzUnitG_ge hmem1 hmem2 hlt_ρ
        exact ⟨hlt_G.le, ⟨fun heq ↦ (ne_of_lt hlt_G heq).elim, fun h ↦ by linarith⟩⟩
  rw [hertzStep2ResidualF_def, hertzStep2ResidualF_def,
    hertzStep2ProfileG_eq_mul_hertzUnitG ha_pos ha.2,
    hertzStep2ProfileG_eq_mul_hertzUnitG haStar_pos haStar_lt.le]
  change p ^ 2 * (aMax * hertzUnitG ρ) ≤ pMax ^ 2 * (aMax * hertzUnitG ρStar) ∧ _
  have hp_nn : 0 ≤ p := hpMin.trans hp.1
  have hp_sq_le : p ^ 2 ≤ pMax ^ 2 := sq_le_sq' (by linarith) hp.2
  have hG_nn : 0 ≤ aMax * hertzUnitG ρ := by
    rcases eq_or_lt_of_le hρ_le1 with hρ1 | hρ_lt1
    · rw [hρ1, hG1_1, mul_zero]
    · by_cases hρ_le_crit : ρ ≤ hertzGreedyCriticalRatio
      · have hG0 : hertzUnitG 0 = 0 := by simp [hertzUnitG, hertzUnitJ]
        have hpos : 0 < hertzUnitG ρ := by
          rw [← hG0]
          exact strictMonoOn_hertzUnitG_le ⟨le_rfl, by linarith⟩
            ⟨(div_pos ha_pos haMax).le, hρ_le_crit⟩ (div_pos ha_pos haMax)
        exact mul_nonneg haMax.le hpos.le
      · push Not at hρ_le_crit
        have hpos : 0 < hertzUnitG ρ := by
          rw [← hG1_1]
          exact strictAntiOn_hertzUnitG_ge ⟨hρ_le_crit.le, hρ_lt1.le⟩ ⟨by linarith, le_rfl⟩ hρ_lt1
        exact mul_nonneg haMax.le hpos.le
  have hle_tot : p ^ 2 * (aMax * hertzUnitG ρ) ≤ pMax ^ 2 * (aMax * hertzUnitG ρStar) :=
    mul_le_mul hp_sq_le (mul_le_mul_of_nonneg_left hG1_cmp.1 haMax.le) hG_nn (sq_nonneg pMax)
  refine ⟨hle_tot, ?_⟩
  constructor
  · intro heq
    have hp_eq : p = pMax := by
      by_contra hne
      have hp_lt : p < pMax := lt_of_le_of_ne hp.2 hne
      have hp_sq_lt : p ^ 2 < pMax ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_nonneg hp_nn, abs_of_pos hpMax])
      have h1 : p ^ 2 * (aMax * hertzUnitG ρ) ≤ p ^ 2 * (aMax * hertzUnitG ρStar) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG1_cmp.1 haMax.le) (sq_nonneg p)
      have h2 : p ^ 2 * (aMax * hertzUnitG ρStar) < pMax ^ 2 * (aMax * hertzUnitG ρStar) :=
        mul_lt_mul_of_pos_right hp_sq_lt (mul_pos haMax hG1_pos)
      linarith
    subst hp_eq
    have hG_eq : hertzUnitG ρ = hertzUnitG ρStar := by
      have hp2_pos : 0 < p ^ 2 * aMax := mul_pos (sq_pos_of_pos hpMax) haMax
      nlinarith
    have hρ_eq : a / aMax = aStar / aMax := hG1_cmp.2.mp hG_eq
    have ha_eq : a = aStar := (div_left_inj₀ haMax.ne').mp hρ_eq
    exact Prod.ext ha_eq rfl
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Necessary and sufficient regime condition for lower-endpoint selection at Step 2:
for $0 < \underline{a} < \overline{a}$ and $0 \le \underline{p} \le \overline{p}$ with
$0 < \overline{p}$, the lower-endpoint parameter $\sigma_2^\star = (\underline{a}, \overline{p})$
maximizes $\mathcal{F}_{\overline{a}}$ over $[\underline{a}, \overline{a}] \times
[\underline{p}, \overline{p}]$ if and only if $\rho^\star \overline{a} \le \underline{a}$. -/
theorem hertzGreedyStep2_lower_endpoint_iff {aMin aMax pMin pMax : ℝ}
    (haMin : 0 < aMin) (haLt : aMin < aMax) (hpMin : 0 ≤ pMin) (hpLe : pMin ≤ pMax)
    (hpMax : 0 < pMax) :
    (∀ a ∈ Set.Icc aMin aMax, ∀ p ∈ Set.Icc pMin pMax,
      hertzStep2ResidualF aMax a p ≤ hertzStep2ResidualF aMax aMin pMax) ↔
      hertzGreedyCriticalRatio * aMax ≤ aMin := by
  obtain ⟨⟨haStar_mem, hpMax_mem⟩, huniq⟩ :=
    hertzGreedyStep2_unique_maximizer haMin haLt hpMin hpLe hpMax
  set aStar := max aMin (hertzGreedyCriticalRatio * aMax)
  constructor
  · intro hmax
    have hle1 := hmax aStar ⟨haStar_mem.1, haStar_mem.2.le⟩ pMax hpMax_mem
    have hle2 := (huniq aMin ⟨le_rfl, haLt.le⟩ pMax hpMax_mem).1
    have heq := le_antisymm hle2 hle1
    have hpair := (huniq aMin ⟨le_rfl, haLt.le⟩ pMax hpMax_mem).2.mp heq
    have ha_eq : aMin = aStar := congr_arg Prod.fst hpair
    have hle_max : hertzGreedyCriticalRatio * aMax ≤ aStar := le_max_right _ _
    linarith
  · intro hcond a ha p hp
    have haStar_eq : aStar = aMin := max_eq_left hcond
    simpa [haStar_eq] using (huniq a ha p hp).1

end Papers.arxiv_2605_04037

