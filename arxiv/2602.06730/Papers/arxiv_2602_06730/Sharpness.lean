module

public import Papers.arxiv_2602_06730.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Hypothesis-Sharpness Witnesses (`arXiv:2602.06730v2`)

Constructive sharpness and necessity witnesses on genuine Euclidean, metric, and Borel
probability-measure carriers for the standing assumptions and threshold conditions in Siyi Wang,
Zifan Wang, and Karl H. Johansson, *Wasserstein Robust Performative Prediction via Lagrangian
Relaxation* (`arXiv:2602.06730v2`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Every witness uses nonempty compact convex sets
$\Theta, \Xi \subset \mathbb{R}$, genuine Borel probability measures in
`Papers.arxiv_2602_06730.supportedProbMeasures`, and explicitly verified regularity predicates
(`Performative.IsEpsilonSensitive`, `Papers.arxiv_2602_06730.IsLossSmoothOn`,
`Papers.arxiv_2602_06730.IsLossConcaveOn`, `Papers.arxiv_2602_06730.IsPenaltyRegularOn`, and
`Papers.arxiv_2602_06730.IsSurrogateConcaveOn`).

## Main declarations

- `Papers.arxiv_2602_06730.sharpness_without_loss_strongConvexity`: shows that dropping
  Assumption 2 ($m$-strong convexity of $l(\cdot, \zeta)$ in $\theta$) and replacing
  $m - H_\lambda D_\xi^2 > 0$ with $L_{\theta\theta} - H_\lambda D_\xi^2 > 0$ violates convexity
  and strong convexity of $\theta \mapsto \phi(\theta, \xi, \zeta)$, equilibrium uniqueness,
  Theorem 3's zero-drift suboptimality bound, and repeated gradient descent contraction, even when
  Assumptions 1, 3, 4 ($0 < \lambda_{\min}$), and 5 (`IsSurrogateConcaveOn`) all hold.
- `Papers.arxiv_2602_06730.sharpness_rrmRate_coupling_term`: shows that when Assumptions 1–5 all
  hold with zero distribution drift ($\varepsilon = 0$, so the drift-only ratio
  $L_{\theta\xi}^f \varepsilon / \gamma = 0 < 1$), the coupling term
  $L_{\theta\zeta}^\phi L_{\zeta\theta}^\phi / (\mu \gamma)$ in Theorem 1's contraction factor
  $\kappa_{\mathrm{rm}}$ is essential: here $\kappa_{\mathrm{rm}} = 9/2 \ge 1$ and the exact
  repeated risk minimization operator oscillates persistently between $-1$ and $1$ rather than
  converging to the unique robust performative stable point $0$.
- `Papers.arxiv_2602_06730.sharpness_zero_penalty_boundary`: shows that weakening strict
  positivity $0 < \lambda_{\min}$ (Assumption 4) and $0 < \mu$ (Assumption 5) to the boundary
  $\lambda_{\min} = 0$ ($\lambda \equiv 0$) destroys strong concavity of $\phi$ in $\zeta$, inner
  maximizer uniqueness, differentiability of $f(\cdot, 0)$ at $0$, and continuity and Lipschitz
  regularity of $\zeta^\ast(\cdot, 0)$.
- `Papers.arxiv_2602_06730.sharpness_rgd_stepsize_boundary`: shows that weakening Theorem 2's
  strict step-size bound $\eta < 2(\gamma - \varepsilon L_{\theta\xi}^f) / \beta^2$ to equality
  $\eta = 2(\gamma - \varepsilon L_{\theta\xi}^f) / \beta^2$ yields $\kappa_{\mathrm{gd}} = 1$
  (so $\neg(\kappa_{\mathrm{gd}} < 1)$) and persistent unit-distance oscillation of exact repeated
  gradient descent iterates around the unique robust performative stable point.

## Source correspondence

Anchored to compiled source locations in
`{3algorithm,3analysis,6appendix}.tex`:

- `3algorithm.tex`
  and `3analysis.tex`: `sharpness_without_loss_strongConvexity`.
- `3algorithm.tex` and
  `6appendix.tex`: `sharpness_rrmRate_coupling_term`.
- `3algorithm.tex` and `6appendix.tex`:
  `sharpness_zero_penalty_boundary`.
- `3algorithm.tex` and `6appendix.tex`: `sharpness_rgd_stepsize_boundary`.
-/

public section

namespace Papers.arxiv_2602_06730

open Filter MeasureTheory Set
open Performative (IsEpsilonSensitive isEpsilonSensitive_const)
open scoped InnerProductSpace Topology

/-! ### Private regularity, projection, and calculus helpers on `ℝ` -/

section Helpers

private lemma projOn_Icc_of_le_left {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) :
    projOn (Set.Icc a b) x = a := by
  symm
  rw [eq_projOn_iff_inner_le_zero (nonempty_Icc.mpr hab) isClosed_Icc (convex_Icc a b)]
  refine ⟨left_mem_Icc.mpr hab, fun y hy ↦ ?_⟩
  rw [real_inner_eq_re_inner ℝ, RCLike.inner_apply, RCLike.conj_to_real, RCLike.re_to_real]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1) (sub_nonpos.mpr hx)

private lemma projOn_Icc_of_right_le {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    projOn (Set.Icc a b) x = b := by
  symm
  rw [eq_projOn_iff_inner_le_zero (nonempty_Icc.mpr hab) isClosed_Icc (convex_Icc a b)]
  refine ⟨right_mem_Icc.mpr hab, fun y hy ↦ ?_⟩
  rw [real_inner_eq_re_inner ℝ, RCLike.inner_apply, RCLike.conj_to_real, RCLike.re_to_real]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (sub_nonneg.mpr hx)

private lemma not_tendsto_zero_of_abs_eq_one {u : ℕ → ℝ} {N : ℕ}
    (hu : ∀ t ≥ N, |u t - 0| = 1) :
    ¬ Tendsto u atTop (𝓝 0) := by
  intro htend
  have habs : Tendsto (fun t ↦ |u (t + N) - 0|) atTop (𝓝 |(0 : ℝ) - 0|) :=
    ((htend.comp (tendsto_add_atTop_nat N)).sub tendsto_const_nhds).abs
  have hconst : (fun t ↦ |u (t + N) - 0|) = fun _ ↦ (1 : ℝ) :=
    funext fun t ↦ hu (t + N) (Nat.le_add_left N t)
  rw [hconst, sub_self, abs_zero] at habs
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds habs)

private lemma gradient_const_real (c θ : ℝ) :
    gradient (fun _ : ℝ ↦ c) θ = 0 := by
  have hd : HasGradientAt (fun _ : ℝ ↦ c) 0 θ := by
    simpa only [map_zero] using (hasDerivAt_const θ c).hasGradientAt
  exact hd.gradient

private lemma isPenaltyRegularOn_const {Θ : Set ℝ} {c : ℝ} (hc : 0 ≤ c) :
    IsPenaltyRegularOn Θ c c 0 0 (fun _ : ℝ ↦ c) := by
  rw [isPenaltyRegularOn_iff]
  refine ⟨contDiff_const, hc, le_rfl, le_rfl, le_rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    fun θ _ ↦ ?_, fun θ _ θ' _ ↦ ?_⟩
  · rw [gradient_const_real, norm_zero]
  · rw [gradient_const_real, gradient_const_real, sub_self, norm_zero, zero_mul]

private lemma gradient_quad_bilin_fst {a b : ℝ} {l : ℝ → ℝ → ℝ}
    (hl : ∀ θ ζ, l θ ζ = (a / 2) * θ ^ 2 + b * θ * ζ) (θ ζ : ℝ) :
    gradient (fun x ↦ l x ζ) θ = a * θ + b * ζ := by
  have hfun : (fun x ↦ l x ζ) = fun x : ℝ ↦ (a / 2) * x ^ 2 + b * x * ζ :=
    funext fun x ↦ hl x ζ
  rw [hfun]
  have hd : HasDerivAt (fun x : ℝ ↦ (a / 2) * x ^ 2 + b * x * ζ) (a * θ + b * ζ) θ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (a / 2) * x ^ 2) ((a / 2) * (2 * θ ^ (2 - 1))) θ :=
      (hasDerivAt_pow 2 θ).const_mul (a / 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ b * x * ζ) (b * 1 * ζ) θ :=
      ((hasDerivAt_id θ).const_mul b).mul_const ζ
    convert h1.add h2 using 1
    ring
  have hg : HasGradientAt (fun x : ℝ ↦ (a / 2) * x ^ 2 + b * x * ζ) (a * θ + b * ζ) θ := by
    simpa only [RCLike.conj_to_real] using hd.hasGradientAt
  exact hg.gradient

private lemma gradient_quad_bilin_snd {a b : ℝ} {l : ℝ → ℝ → ℝ}
    (hl : ∀ θ ζ, l θ ζ = (a / 2) * θ ^ 2 + b * θ * ζ) (θ ζ : ℝ) :
    gradient (fun z ↦ l θ z) ζ = b * θ := by
  have hfun : (fun z ↦ l θ z) = fun z : ℝ ↦ (a / 2) * θ ^ 2 + b * θ * z :=
    funext fun z ↦ hl θ z
  rw [hfun]
  have hd : HasDerivAt (fun z : ℝ ↦ (a / 2) * θ ^ 2 + b * θ * z) (b * θ) ζ := by
    have h1 : HasDerivAt (fun _ : ℝ ↦ (a / 2) * θ ^ 2) 0 ζ :=
      hasDerivAt_const ζ ((a / 2) * θ ^ 2)
    have h2 : HasDerivAt (fun z : ℝ ↦ b * θ * z) (b * θ * 1) ζ :=
      (hasDerivAt_id ζ).const_mul (b * θ)
    convert h1.add h2 using 1
    ring
  have hg : HasGradientAt (fun z : ℝ ↦ (a / 2) * θ ^ 2 + b * θ * z) (b * θ) ζ := by
    simpa only [RCLike.conj_to_real] using hd.hasGradientAt
  exact hg.gradient

private lemma isLossSmoothOn_quad_bilin {Θ Ξ : Set ℝ} {a b L_θθ L_θζ L_ζθ : ℝ}
    {l : ℝ → ℝ → ℝ} (hl : ∀ θ ζ, l θ ζ = (a / 2) * θ ^ 2 + b * θ * ζ)
    (ha : |a| ≤ L_θθ) (hb₁ : |b| ≤ L_θζ) (hb₂ : |b| ≤ L_ζθ) :
    IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l := by
  rw [isLossSmoothOn_iff]
  have hfun : (fun p : ℝ × ℝ ↦ l p.1 p.2) = fun p : ℝ × ℝ ↦ (a / 2) * p.1 ^ 2 + b * p.1 * p.2 :=
    funext fun p ↦ hl p.1 p.2
  have hcd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ l p.1 p.2) := by
    rw [hfun]
    exact (contDiff_const.mul (contDiff_fst.pow 2)).add
      ((contDiff_const.mul contDiff_fst).mul contDiff_snd)
  refine ⟨hcd, (abs_nonneg a).trans ha, (abs_nonneg b).trans hb₁, (abs_nonneg b).trans hb₂,
    fun θ _ θ' _ ζ _ ↦ ?_, fun θ _ ζ _ ζ' _ ↦ ?_, fun θ _ θ' _ ζ _ ↦ ?_⟩
  · rw [gradient_quad_bilin_fst hl, gradient_quad_bilin_fst hl,
      show a * θ + b * ζ - (a * θ' + b * ζ) = a * (θ - θ') by ring, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  · rw [gradient_quad_bilin_fst hl, gradient_quad_bilin_fst hl,
      show a * θ + b * ζ - (a * θ + b * ζ') = b * (ζ - ζ') by ring, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hb₁ (norm_nonneg _)
  · rw [gradient_quad_bilin_snd hl, gradient_quad_bilin_snd hl,
      show b * θ - b * θ' = b * (θ - θ') by ring, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hb₂ (norm_nonneg _)

private lemma isLossConcaveOn_quad_bilin {Θ : Set ℝ} {u v a b : ℝ} {l : ℝ → ℝ → ℝ}
    (hl : ∀ θ ζ, l θ ζ = (a / 2) * θ ^ 2 + b * θ * ζ) :
    IsLossConcaveOn Θ (Set.Icc u v) l := by
  rw [isLossConcaveOn_iff]
  intro θ _
  refine ⟨convex_Icc u v, fun x _ y _ p q _ _ hpq ↦ ?_⟩
  simp only [hl, smul_eq_mul]
  have heq : p * (a / 2 * θ ^ 2 + b * θ * x) + q * (a / 2 * θ ^ 2 + b * θ * y) =
      (p + q) * (a / 2 * θ ^ 2) + b * θ * (p * x + q * y) := by ring
  rw [heq, hpq, one_mul]

private lemma strongConvexOn_quad_bilin {u v a b : ℝ} {l : ℝ → ℝ → ℝ}
    (hl : ∀ θ ζ, l θ ζ = (a / 2) * θ ^ 2 + b * θ * ζ) (ζ : ℝ) :
    StrongConvexOn (Set.Icc u v) a (fun θ ↦ l θ ζ) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_Icc u v, fun x _ y _ p q _ _ hpq ↦ ?_⟩
  simp only [hl, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  nlinarith

private lemma isSurrogateConcaveOn_quad_bilin {Θ : Set ℝ} {u v a b c : ℝ}
    {l : ℝ → ℝ → ℝ} (hl : ∀ θ ζ, l θ ζ = (a / 2) * θ ^ 2 + b * θ * ζ) (hc : 0 < c) :
    IsSurrogateConcaveOn Θ (Set.Icc u v) l (fun _ ↦ c) sqDistCost (2 * c) := by
  rw [isSurrogateConcaveOn_iff]
  refine ⟨by positivity, fun θ _ ξ _ ↦ ?_⟩
  rw [strongConcaveOn_iff_convex]
  refine ⟨convex_Icc u v, fun x _ y _ p q _ _ hpq ↦ ?_⟩
  simp only [robustSurrogate_apply, sqDistCost_apply, hl, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hp : p = 1 - q := by linarith
  rw [hp]
  exact le_of_eq (by ring)

private lemma isLossAndPenaltyRegular_quad_bilin {Θ : Set ℝ} {u v a b L_θθ L_θζ L_ζθ c : ℝ}
    {l : ℝ → ℝ → ℝ} (hl : ∀ θ ζ, l θ ζ = (a / 2) * θ ^ 2 + b * θ * ζ)
    (ha : |a| ≤ L_θθ) (hb₁ : |b| ≤ L_θζ) (hb₂ : |b| ≤ L_ζθ) (hc : 0 ≤ c) :
    IsLossSmoothOn Θ (Set.Icc u v) L_θθ L_θζ L_ζθ l ∧
      IsLossConcaveOn Θ (Set.Icc u v) l ∧
      IsPenaltyRegularOn Θ c c 0 0 (fun _ : ℝ ↦ c) :=
  ⟨isLossSmoothOn_quad_bilin hl ha hb₁ hb₂,
    isLossConcaveOn_quad_bilin hl,
    isPenaltyRegularOn_const hc⟩

private lemma advPerturbation_and_worstCase_quad_zero {u v a : ℝ} (hu : u ≤ 0) (hv : 0 ≤ v)
    {l : ℝ → ℝ → ℝ} (hl : ∀ θ ζ, l θ ζ = (a / 2) * θ ^ 2) (θ : ℝ) :
    advPerturbation l (fun _ ↦ 1) sqDistCost (Set.Icc u v) θ 0 = 0 ∧
      worstCaseSurrogate l (fun _ ↦ 1) sqDistCost (Set.Icc u v) θ 0 = (a / 2) * θ ^ 2 := by
  have h0mem : (0 : ℝ) ∈ Set.Icc u v := ⟨hu, hv⟩
  have hval : ∀ ζ : ℝ,
      robustSurrogate l (fun _ ↦ 1) sqDistCost θ 0 ζ = (a / 2) * θ ^ 2 - ζ ^ 2 := fun ζ ↦ by
    simp only [robustSurrogate_apply, sqDistCost_apply, hl, zero_sub, norm_neg,
      Real.norm_eq_abs, sq_abs, one_mul]
  have hmax0 : IsMaxOn (robustSurrogate l (fun _ ↦ 1) sqDistCost θ 0) (Set.Icc u v) 0 := by
    refine isMaxOn_iff.mpr fun ζ _ ↦ ?_
    rw [hval, hval]
    nlinarith [sq_nonneg ζ]
  have huniq : ∃! z, z ∈ Set.Icc u v ∧
      IsMaxOn (robustSurrogate l (fun _ ↦ 1) sqDistCost θ 0) (Set.Icc u v) z := by
    refine ⟨0, ⟨h0mem, hmax0⟩, fun z ⟨_, hzmax⟩ ↦ ?_⟩
    have hle := isMaxOn_iff.mp hzmax 0 h0mem
    rw [hval, hval] at hle
    have hsq : z ^ 2 ≤ 0 := by linarith
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg z))
  have hadv : advPerturbation l (fun _ ↦ 1) sqDistCost (Set.Icc u v) θ 0 = 0 :=
    ((eq_advPerturbation_of_unique huniq).mpr ⟨h0mem, hmax0⟩).symm
  refine ⟨hadv, ?_⟩
  rw [worstCaseSurrogate_def]
  refine IsGreatest.csSup_eq ⟨⟨0, h0mem, by dsimp only; rw [hval]; ring⟩, ?_⟩
  rintro _ ⟨ζ, _, rfl⟩
  dsimp only
  rw [hval]
  nlinarith [sq_nonneg ζ]

end Helpers

/-! ### Sharpness 1: Necessity of loss strong convexity (Assumption 2) -/

/-- **Necessity of $m$-strong convexity of $l(\cdot, \zeta)$ in $\theta$**: on the nonempty
compact closed convex parameter set $\Theta = [-1, 1]$ and nonempty compact convex sample set
$\Xi = [0, 1]$ ($\mathrm{diam}(\Xi) = 1$), the constant Dirac distribution map
$\hat{P}(\theta) = \delta_0$, the smooth concave loss $l(\theta, \zeta) = -\tfrac{1}{2}\theta^2$,
and the constant penalty $\lambda(\theta) = 1$ satisfy distribution sensitivity ($\varepsilon = 0$),
loss smoothness (`IsLossSmoothOn` with $L_{\theta\theta} = 2$, $L_{\theta\zeta} = 0$,
$L_{\zeta\theta} = 0$), loss concavity (`IsLossConcaveOn`), penalty regularity (`IsPenaltyRegularOn`
with $0 < \lambda_{\min} = \lambda_{\max} = 1$, $L_\lambda = H_\lambda = 0$), and surrogate strong
concavity (`IsSurrogateConcaveOn` with $\mu = 2$). Replacing $m - H_\lambda D_\xi^2$ by
$L_{\theta\theta} - H_\lambda D_\xi^2$ gives $2 - 0 \cdot \mathrm{diam}(\Xi)^2 = 2 > 0$ and
$\kappa_{\mathrm{rm}} = \mathrm{rrmRate}(0, 0, 0, 0, 2, 2) = 0 < 1$, yet without strong convexity
of $l(\cdot, \zeta)$ in $\theta$:
1. $\theta \mapsto \phi(\theta, 0, 0)$ is neither convex nor $2$-strongly convex on $\Theta$;
2. both $-1$ and $1$ are robust performative stable points (and $1$ is a robust performative
   optimum, violating the zero-drift suboptimality bound
   $|\theta_{\mathrm{s}} - \theta_{\mathrm{o}}| \le 2\varepsilon L_\xi^f / \gamma$ at
   $\theta_{\mathrm{s}} = -1$, $\theta_{\mathrm{o}} = 1$);
3. at step size $\eta = 1/2 > 0$, where $\kappa_{\mathrm{gd}} = 0 < 1$ under the substitute modulus
   $2$, the exact repeated gradient descent operator $G_{\mathrm{gd}}(\theta) =
   \mathrm{Proj}_\Theta(\theta - \tfrac{1}{2}(-\theta)) = \mathrm{Proj}_\Theta(\tfrac{3}{2}\theta)$
   satisfies $|G_{\mathrm{gd}}(1/2) - G_{\mathrm{gd}}(-1/2)| = 3/2 > 0 =
   \kappa_{\mathrm{gd}} |1/2 - (-1/2)| + 0$. -/
theorem sharpness_without_loss_strongConvexity :
    let Θ : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Ξ : Set ℝ := Set.Icc (0 : ℝ) 1
    let P_hat : ℝ → Measure ℝ := fun _ ↦ Measure.dirac 0
    let l : ℝ → ℝ → ℝ := fun θ _ ↦ -(1 / 2 : ℝ) * θ ^ 2
    let lam : ℝ → ℝ := fun _ ↦ 1
    let G_gd : ℝ → ℝ := fun θ ↦ projOn Θ (θ - (1 / 2 : ℝ) • (-θ))
    (Θ.Nonempty ∧ IsCompact Θ ∧ IsClosed Θ ∧ Convex ℝ Θ ∧
      Ξ.Nonempty ∧ IsCompact Ξ ∧ Convex ℝ Ξ ∧ Metric.diam Ξ = 1) ∧
    (∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ) ∧
    IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) 0 ∧
    IsLossSmoothOn Θ Ξ 2 0 0 l ∧
    IsLossConcaveOn Θ Ξ l ∧
    (IsPenaltyRegularOn Θ 1 1 0 0 lam ∧ (0 : ℝ) < 1) ∧
    IsSurrogateConcaveOn Θ Ξ l lam sqDistCost 2 ∧
    (2 - 0 * Metric.diam Ξ ^ 2 = 2 ∧ 0 < 2 - 0 * Metric.diam Ξ ^ 2 ∧
      surrogateLipThetaXi 1 0 0 (Metric.diam Ξ) 2 = 0 ∧
      phiLipThetaZeta 0 0 (Metric.diam Ξ) = 0 ∧
      phiLipZetaTheta 0 0 (Metric.diam Ξ) = 0 ∧
      rrmRate 0 0 0 0 2 2 = 0 ∧
      rrmRate 0 0 0 0 2 2 < 1) ∧
    ¬ ConvexOn ℝ Θ (fun θ ↦ robustSurrogate l lam sqDistCost θ 0 0) ∧
    ¬ StrongConvexOn Θ (2 - 0 * Metric.diam Ξ ^ 2)
        (fun θ ↦ robustSurrogate l lam sqDistCost θ 0 0) ∧
    (IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat (-1) ∧
      IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat 1 ∧
      IsRobustPerformativeOptimum Θ Ξ l lam sqDistCost P_hat 1 ∧
      (-1 : ℝ) ≠ 1 ∧
      ¬ |(-1 : ℝ) - 1| ≤
          2 * 0 * surrogateLipXi 1 0 (Metric.diam Ξ) 2 / (2 - 0 * Metric.diam Ξ ^ 2)) ∧
    ((∀ θ : ℝ, advPerturbation l lam sqDistCost Ξ θ 0 = 0 ∧
        (∫ ξ, (gradient (fun x ↦ l x (advPerturbation l lam sqDistCost Ξ θ ξ)) θ -
          gradient lam θ * sqDistCost ξ (advPerturbation l lam sqDistCost Ξ θ ξ)) ∂(P_hat θ)) =
          -θ ∧
        G_gd θ = projOn Θ ((3 / 2 : ℝ) * θ)) ∧
      rgdSmoothness (surrogateLipThetaTheta 2 0 0 0 0 (Metric.diam Ξ) 2)
        0 (surrogateLipThetaXi 1 0 0 (Metric.diam Ξ) 2) = 2 ∧
      rgdRate (1 / 2) 2 0 0 2 = 0 ∧
      rgdRate (1 / 2) 2 0 0 2 < 1 ∧
      |G_gd (1 / 2) - G_gd (-1 / 2)| = 3 / 2 ∧
      ¬ |G_gd (1 / 2) - G_gd (-1 / 2)| ≤
          rgdRate (1 / 2) 2 0 0 2 * |(1 / 2 : ℝ) - (-1 / 2)| + 0) := by
  intro Θ Ξ P_hat l lam G_gd
  have hΘne : Θ.Nonempty := nonempty_Icc.mpr (by norm_num)
  have hΞne : Ξ.Nonempty := nonempty_Icc.mpr (by norm_num)
  have hdiam : Metric.diam Ξ = 1 := by
    simpa only [sub_zero] using Real.diam_Icc (a := (0 : ℝ)) (b := 1) (by norm_num)
  have hl_form : ∀ θ ζ : ℝ, l θ ζ = ((-1 : ℝ) / 2) * θ ^ 2 + 0 * θ * ζ := fun θ ζ ↦ by
    dsimp only [l]; ring
  have hl_pure : ∀ θ ζ : ℝ, l θ ζ = ((-1 : ℝ) / 2) * θ ^ 2 :=
    fun x _ ↦ show -(1 / 2 : ℝ) * x ^ 2 = (-1 : ℝ) / 2 * x ^ 2 by ring
  have hwcs : ∀ θ : ℝ, worstCaseSurrogate l lam sqDistCost Ξ θ 0 = -(1 / 2 : ℝ) * θ ^ 2 := by
    intro θ
    have h := (advPerturbation_and_worstCase_quad_zero (u := 0) (v := 1) (a := -1)
      le_rfl zero_le_one hl_pure θ).2
    linarith
  have hnot_conv : ¬ ConvexOn ℝ Θ (fun θ ↦ robustSurrogate l lam sqDistCost θ 0 0) := by
    intro hconv
    have hmid := hconv.2 (show (-1 : ℝ) ∈ Θ by norm_num [Θ]) (show (1 : ℝ) ∈ Θ by norm_num [Θ])
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [robustSurrogate_apply, sqDistCost_apply, l, lam, smul_eq_mul] at hmid
    norm_num at hmid
  have hmin_on : ∀ θ_s ∈ Θ, θ_s ^ 2 = 1 →
      IsMinOn (fun θ ↦ -(1 / 2 : ℝ) * θ ^ 2) Θ θ_s := by
    intro θ_s _ hsq
    refine isMinOn_iff.mpr fun θ hθ ↦ ?_
    have hθsq : θ ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
    nlinarith
  have hG_pos : G_gd (1 / 2) = 3 / 4 := by
    dsimp only [G_gd]
    rw [show (1 / 2 : ℝ) - (1 / 2 : ℝ) • (-(1 / 2 : ℝ)) = 3 / 4 by simp only [smul_eq_mul]; ring]
    exact projOn_eq_self_of_mem hΘne isClosed_Icc (convex_Icc (-1) 1) (by norm_num [Θ])
  have hG_neg : G_gd (-1 / 2) = -3 / 4 := by
    dsimp only [G_gd]
    rw [show (-1 / 2 : ℝ) - (1 / 2 : ℝ) • (-(-1 / 2 : ℝ)) = -3 / 4 by
      simp only [smul_eq_mul]; ring]
    exact projOn_eq_self_of_mem hΘne isClosed_Icc (convex_Icc (-1) 1) (by norm_num [Θ])
  have hreg := isLossAndPenaltyRegular_quad_bilin (Θ := Θ) (u := 0) (v := 1) hl_form
    (L_θθ := 2) (L_θζ := 0) (L_ζθ := 0) (c := 1) (by norm_num) (by norm_num) (by norm_num)
    zero_le_one
  have hsc_surr : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost 2 := by
    simpa only [mul_one] using
      isSurrogateConcaveOn_quad_bilin (Θ := Θ) (u := 0) (v := 1) hl_form zero_lt_one
  refine ⟨⟨hΘne, isCompact_Icc, isClosed_Icc, convex_Icc (-1) 1,
      hΞne, isCompact_Icc, convex_Icc 0 1, hdiam⟩,
    fun _ _ ↦ dirac_mem_supportedProbMeasures measurableSet_Icc (by norm_num [Ξ]),
    isEpsilonSensitive_const (X := Θ) (Measure.dirac (0 : ℝ)),
    hreg.1, hreg.2.1, ⟨hreg.2.2, zero_lt_one⟩, hsc_surr,
    ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩,
    hnot_conv,
    fun hsc ↦ hnot_conv (strongConvexOn_zero.mp (hsc.mono (by norm_num))),
    ⟨?_, ?_, ?_, by norm_num, by simp only [surrogateLipXi_apply]; norm_num⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [surrogateLipThetaXi_apply]; norm_num
  · simp only [phiLipThetaZeta_apply]; norm_num
  · simp only [phiLipZetaTheta_apply]; norm_num
  · simp only [rrmRate_apply]; norm_num
  · simp only [rrmRate_apply]; norm_num
  · rw [isRobustPerformativeStable_iff]
    refine ⟨by norm_num [Θ], ?_⟩
    simpa only [decoupledRisk_apply, P_hat, integral_dirac, hwcs] using
      hmin_on (-1) (by norm_num [Θ]) (by norm_num)
  · rw [isRobustPerformativeStable_iff]
    refine ⟨by norm_num [Θ], ?_⟩
    simpa only [decoupledRisk_apply, P_hat, integral_dirac, hwcs] using
      hmin_on 1 (by norm_num [Θ]) (by norm_num)
  · rw [isRobustPerformativeOptimum_iff]
    refine ⟨by norm_num [Θ], ?_⟩
    simpa only [decoupledRisk_apply, P_hat, integral_dirac, hwcs] using
      hmin_on 1 (by norm_num [Θ]) (by norm_num)
  · intro θ
    have hadv : advPerturbation l lam sqDistCost Ξ θ 0 = 0 :=
      (advPerturbation_and_worstCase_quad_zero (u := 0) (v := 1) (a := -1)
        le_rfl zero_le_one hl_pure θ).1
    refine ⟨hadv, ?_, ?_⟩
    · simp only [P_hat, integral_dirac]
      rw [hadv, gradient_quad_bilin_fst hl_form, gradient_const_real]
      ring
    · dsimp only [G_gd]
      congr 1
      simp only [smul_eq_mul]
      ring
  · simp only [rgdSmoothness_apply, surrogateLipThetaTheta_apply, surrogateLipThetaXi_apply]
    norm_num
  · simp only [rgdRate_apply]; norm_num
  · simp only [rgdRate_apply]; norm_num
  · rw [hG_pos, hG_neg]; norm_num
  · rw [hG_pos, hG_neg, rgdRate_apply]; norm_num

/-! ### Sharpness 2: Necessity of the coupling term in `rrmRate` (Theorem 1) -/

/-- **Necessity of the coupling term $L_{\theta\zeta}^\phi L_{\zeta\theta}^\phi / \mu$ in the
DR-RRM contraction factor $\kappa_{\mathrm{rm}}$**: on $\Theta = [-1, 1]$ and $\Xi = [-2, 2]$ with
deterministic distribution map $\hat{P}(\theta) = \delta_0$, penalty $\lambda(\theta) = 1$, and
bilinearly coupled $1$-strongly convex loss $l(\theta, \zeta) = \tfrac{1}{2}\theta^2 +
3\theta\zeta$, all standing regularity hypotheses hold (`IsEpsilonSensitive` with $\varepsilon = 0$,
$1$-strong convexity of $l(\cdot, \zeta)$, `IsLossSmoothOn` with $L_{\theta\theta} = 1$,
$L_{\theta\zeta} = L_{\zeta\theta} = 3$, `IsLossConcaveOn`, `IsPenaltyRegularOn` with
$0 < \lambda_{\min} = \lambda_{\max} = 1$, $L_\lambda = H_\lambda = 0$, $\gamma = 1$, and
`IsSurrogateConcaveOn` with $\mu = 2$), with unique robust performative stable point $0 \in \Theta$
and exact inner maximizer $\zeta^\ast(\theta, 0) = \tfrac{3}{2}\theta$ for all $\theta \in \Theta$.
Although the drift-only ratio $L_{\theta\xi}^f \varepsilon / \gamma = 0 < 1$ and the exact error
term $\mathrm{rrmErrorBound}(L_{\theta\zeta}^\phi, 0, 1) = 0$:
1. the full contraction rate evaluates to
   $\kappa_{\mathrm{rm}} = (L_{\theta\xi}^f \cdot 0 + L_{\theta\zeta}^\phi L_{\zeta\theta}^\phi /
   \mu) / \gamma = 9/2 \ge 1$ (so $\neg(\kappa_{\mathrm{rm}} < 1)$) because of the adversarial
   coupling term $L_{\theta\zeta}^\phi L_{\zeta\theta}^\phi / \mu = 9/2$;
2. the exact repeated risk minimization operator $G_{\mathrm{rm}}(\theta) =
   \mathrm{Proj}_\Theta(-3\,\zeta^\ast(\theta, 0))$ minimizes
   $x \mapsto \int \phi(x, \xi, \zeta^\ast(\theta, \xi)) \, \mathrm{d}\hat{P}(\theta)(\xi)$ over
   $\Theta$ for every $\theta \in \Theta$, yet satisfies
   $|G_{\mathrm{rm}}(1/9) - G_{\mathrm{rm}}(-1/9)| = 1 > 0 = (L_{\theta\xi}^f \cdot 0 / 1)
   |1/9 - (-1/9)| + \mathrm{rrmErrorBound}(L_{\theta\zeta}^\phi, 0, 1)$;
3. starting from $\theta_0 = 2/9 \in \Theta$, the exact iterates $\theta_{t+1} =
   G_{\mathrm{rm}}(\theta_t)$ satisfy $\theta_1 = -1$, $\theta_2 = 1$, and $|\theta_t - 0| = 1$ for
   all $t \ge 1$, oscillating persistently instead of converging to $0$. -/
theorem sharpness_rrmRate_coupling_term :
    let Θ : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Ξ : Set ℝ := Set.Icc (-2 : ℝ) 2
    let P_hat : ℝ → Measure ℝ := fun _ ↦ Measure.dirac 0
    let l : ℝ → ℝ → ℝ := fun θ ζ ↦ (1 / 2 : ℝ) * θ ^ 2 + 3 * θ * ζ
    let lam : ℝ → ℝ := fun _ ↦ 1
    let G_rm : ℝ → ℝ := fun θ ↦ projOn Θ (-3 * advPerturbation l lam sqDistCost Ξ θ 0)
    (Θ.Nonempty ∧ IsCompact Θ ∧ IsClosed Θ ∧ Convex ℝ Θ ∧
      Ξ.Nonempty ∧ IsCompact Ξ ∧ Convex ℝ Ξ) ∧
    (∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ) ∧
    IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) 0 ∧
    (∀ ζ ∈ Ξ, StrongConvexOn Θ 1 (fun θ ↦ l θ ζ)) ∧
    IsLossSmoothOn Θ Ξ 1 3 3 l ∧
    IsLossConcaveOn Θ Ξ l ∧
    (IsPenaltyRegularOn Θ 1 1 0 0 lam ∧ (0 : ℝ) < 1) ∧
    IsSurrogateConcaveOn Θ Ξ l lam sqDistCost 2 ∧
    (1 - 0 * Metric.diam Ξ ^ 2 = 1 ∧
      surrogateLipThetaXi 1 3 0 (Metric.diam Ξ) 2 * 0 / 1 = 0 ∧
      surrogateLipThetaXi 1 3 0 (Metric.diam Ξ) 2 * 0 / 1 < 1 ∧
      rrmRate (surrogateLipThetaXi 1 3 0 (Metric.diam Ξ) 2) 0
        (phiLipThetaZeta 3 0 (Metric.diam Ξ)) (phiLipZetaTheta 3 0 (Metric.diam Ξ)) 2 1 = 9 / 2 ∧
      ¬ rrmRate (surrogateLipThetaXi 1 3 0 (Metric.diam Ξ) 2) 0
        (phiLipThetaZeta 3 0 (Metric.diam Ξ)) (phiLipZetaTheta 3 0 (Metric.diam Ξ)) 2 1 < 1 ∧
      rrmErrorBound (phiLipThetaZeta 3 0 (Metric.diam Ξ)) 0 1 = 0) ∧
    (IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat 0 ∧
      ∀ θ_s, IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s → θ_s = 0) ∧
    (∀ θ ∈ Θ, advPerturbation l lam sqDistCost Ξ θ 0 = (3 / 2 : ℝ) * θ) ∧
    (∀ θ ∈ Θ, G_rm θ ∈ Θ ∧
      IsMinOn
        (fun x ↦ ∫ ξ, robustSurrogate l lam sqDistCost x ξ
          (advPerturbation l lam sqDistCost Ξ θ ξ) ∂(P_hat θ))
        Θ (G_rm θ)) ∧
    ((1 / 9 : ℝ) ∈ Θ ∧ (-1 / 9 : ℝ) ∈ Θ ∧
      |G_rm (1 / 9) - G_rm (-1 / 9)| = 1 ∧
      ¬ |G_rm (1 / 9) - G_rm (-1 / 9)| ≤
          (surrogateLipThetaXi 1 3 0 (Metric.diam Ξ) 2 * 0 / 1) * |(1 / 9 : ℝ) - (-1 / 9)| +
          rrmErrorBound (phiLipThetaZeta 3 0 (Metric.diam Ξ)) 0 1) ∧
    ((2 / 9 : ℝ) ∈ Θ ∧ G_rm^[1] (2 / 9) = -1 ∧ G_rm^[2] (2 / 9) = 1 ∧
      (∀ t ≥ 1, |G_rm^[t] (2 / 9) - 0| = 1) ∧
      ¬ Tendsto (fun t ↦ G_rm^[t] (2 / 9)) atTop (𝓝 0)) := by
  intro Θ Ξ P_hat l lam G_rm
  have hΘne : Θ.Nonempty := nonempty_Icc.mpr (by norm_num)
  have hΞne : Ξ.Nonempty := nonempty_Icc.mpr (by norm_num)
  have hl_form : ∀ θ ζ : ℝ, l θ ζ = (1 / 2 : ℝ) * θ ^ 2 + 3 * θ * ζ := fun _ _ ↦ rfl
  have hsurr : ∀ x ζ : ℝ,
      robustSurrogate l lam sqDistCost x 0 ζ = (1 / 2 : ℝ) * x ^ 2 + 3 * x * ζ - ζ ^ 2 := by
    intro x ζ
    simp only [robustSurrogate_apply, sqDistCost_apply, l, lam, zero_sub, norm_neg,
      Real.norm_eq_abs, sq_abs, one_mul]
  have hadv_wcs : ∀ θ ∈ Θ,
      advPerturbation l lam sqDistCost Ξ θ 0 = (3 / 2 : ℝ) * θ ∧
      worstCaseSurrogate l lam sqDistCost Ξ θ 0 = (11 / 4 : ℝ) * θ ^ 2 := by
    intro θ hθ
    have hmem : (3 / 2 : ℝ) * θ ∈ Ξ := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hmax : IsMaxOn (robustSurrogate l lam sqDistCost θ 0) Ξ ((3 / 2 : ℝ) * θ) := by
      refine isMaxOn_iff.mpr fun ζ _ ↦ ?_
      rw [hsurr, hsurr]
      nlinarith [sq_nonneg (ζ - (3 / 2 : ℝ) * θ)]
    have huniq : ∃! z, z ∈ Ξ ∧ IsMaxOn (robustSurrogate l lam sqDistCost θ 0) Ξ z := by
      refine ⟨(3 / 2 : ℝ) * θ, ⟨hmem, hmax⟩, fun z ⟨_, hzmax⟩ ↦ ?_⟩
      have hle := isMaxOn_iff.mp hzmax ((3 / 2 : ℝ) * θ) hmem
      rw [hsurr, hsurr] at hle
      have hsq : (z - (3 / 2 : ℝ) * θ) ^ 2 ≤ 0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    have hadv : advPerturbation l lam sqDistCost Ξ θ 0 = (3 / 2 : ℝ) * θ :=
      ((eq_advPerturbation_of_unique huniq).mpr ⟨hmem, hmax⟩).symm
    refine ⟨hadv, ?_⟩
    rw [worstCaseSurrogate_def]
    refine IsGreatest.csSup_eq ⟨⟨(3 / 2 : ℝ) * θ, hmem, by dsimp only; rw [hsurr]; ring⟩, ?_⟩
    rintro _ ⟨ζ, _, rfl⟩
    dsimp only
    rw [hsurr]
    nlinarith [sq_nonneg (ζ - (3 / 2 : ℝ) * θ)]
  have hG_formula : ∀ θ ∈ Θ, G_rm θ = projOn Θ (-(9 / 2 : ℝ) * θ) := by
    intro θ hθ
    dsimp only [G_rm]
    rw [(hadv_wcs θ hθ).1]
    ring_nf
  have hG_m1 : G_rm (-1) = 1 := by
    rw [hG_formula (-1) (by norm_num [Θ])]
    exact projOn_Icc_of_right_le (by norm_num) (by norm_num)
  have hG_1 : G_rm 1 = -1 := by
    rw [hG_formula 1 (by norm_num [Θ])]
    exact projOn_Icc_of_le_left (by norm_num) (by norm_num)
  have hG_29 : G_rm (2 / 9) = -1 := by
    rw [hG_formula (2 / 9) (by norm_num [Θ]),
      show -(9 / 2 : ℝ) * (2 / 9) = -1 by norm_num]
    exact projOn_eq_self_of_mem hΘne isClosed_Icc (convex_Icc (-1) 1) (by norm_num [Θ])
  have hiter_pm1 : ∀ k : ℕ,
      G_rm^[k + 1] (2 / 9) = -1 ∨ G_rm^[k + 1] (2 / 9) = 1 := by
    intro k
    induction k with
    | zero => exact Or.inl hG_29
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hk | hk
      · rw [hk, hG_m1]; exact Or.inr rfl
      · rw [hk, hG_1]; exact Or.inl rfl
  have habs_one : ∀ t ≥ 1, |G_rm^[t] (2 / 9) - 0| = 1 := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rcases hiter_pm1 k with hk | hk <;> rw [hk] <;> norm_num
  have hG_p19 : G_rm (1 / 9) = -1 / 2 := by
    rw [hG_formula (1 / 9) (by norm_num [Θ]),
      show -(9 / 2 : ℝ) * (1 / 9) = -1 / 2 by norm_num]
    exact projOn_eq_self_of_mem hΘne isClosed_Icc (convex_Icc (-1) 1) (by norm_num [Θ])
  have hG_m19 : G_rm (-1 / 9) = 1 / 2 := by
    rw [hG_formula (-1 / 9) (by norm_num [Θ]),
      show -(9 / 2 : ℝ) * (-1 / 9) = 1 / 2 by norm_num]
    exact projOn_eq_self_of_mem hΘne isClosed_Icc (convex_Icc (-1) 1) (by norm_num [Θ])
  have hreg := isLossAndPenaltyRegular_quad_bilin (Θ := Θ) (u := -2) (v := 2) hl_form
    (L_θθ := 1) (L_θζ := 3) (L_ζθ := 3) (c := 1) (by norm_num) (by norm_num) (by norm_num)
    zero_le_one
  have hsc_surr : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost 2 := by
    simpa only [mul_one] using
      isSurrogateConcaveOn_quad_bilin (Θ := Θ) (u := -2) (v := 2) hl_form zero_lt_one
  refine ⟨⟨hΘne, isCompact_Icc, isClosed_Icc, convex_Icc (-1) 1,
      hΞne, isCompact_Icc, convex_Icc (-2) 2⟩,
    fun _ _ ↦ dirac_mem_supportedProbMeasures measurableSet_Icc (by norm_num [Ξ]),
    isEpsilonSensitive_const (X := Θ) (Measure.dirac (0 : ℝ)),
    fun ζ _ ↦ strongConvexOn_quad_bilin hl_form ζ,
    hreg.1, hreg.2.1, ⟨hreg.2.2, zero_lt_one⟩, hsc_surr,
    ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩,
    ⟨?_, ?_⟩,
    fun θ hθ ↦ (hadv_wcs θ hθ).1,
    ?_,
    ⟨by norm_num [Θ], by norm_num [Θ], ?_, ?_⟩,
    ⟨by norm_num [Θ], hG_29, ?_, habs_one, not_tendsto_zero_of_abs_eq_one habs_one⟩⟩
  · simp only [rrmRate_apply, phiLipThetaZeta_apply, phiLipZetaTheta_apply]; norm_num
  · simp only [rrmRate_apply, phiLipThetaZeta_apply, phiLipZetaTheta_apply]; norm_num
  · simp only [rrmErrorBound_apply, phiLipThetaZeta_apply]; norm_num
  · rw [isRobustPerformativeStable_iff]
    refine ⟨by norm_num [Θ], isMinOn_iff.mpr fun x hx ↦ ?_⟩
    simp only [decoupledRisk_apply, P_hat, integral_dirac]
    rw [(hadv_wcs 0 (by norm_num [Θ])).2, (hadv_wcs x hx).2]
    nlinarith [sq_nonneg x]
  · intro θ_s hstab
    rw [isRobustPerformativeStable_iff] at hstab
    have hle := isMinOn_iff.mp hstab.2 0 (by norm_num [Θ])
    simp only [decoupledRisk_apply, P_hat, integral_dirac] at hle
    rw [(hadv_wcs θ_s hstab.1).2, (hadv_wcs 0 (by norm_num [Θ])).2] at hle
    have hsq : θ_s ^ 2 ≤ 0 := by nlinarith
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg θ_s))
  · intro θ _
    set z := advPerturbation l lam sqDistCost Ξ θ 0
    have hmemG : G_rm θ ∈ Θ :=
      projOn_mem hΘne isClosed_Icc (convex_Icc (-1) 1) (-3 * z)
    refine ⟨hmemG, isMinOn_iff.mpr fun x hx ↦ ?_⟩
    simp only [P_hat, integral_dirac]
    have hvi := inner_sub_projOn_le_zero hΘne isClosed_Icc (convex_Icc (-1) 1) (-3 * z) x hx
    rw [real_inner_eq_re_inner ℝ, RCLike.inner_apply, RCLike.conj_to_real,
      RCLike.re_to_real] at hvi
    change (x - G_rm θ) * (-3 * z - G_rm θ) ≤ 0 at hvi
    rw [hsurr, hsurr]
    nlinarith [sq_nonneg (x - G_rm θ)]
  · rw [hG_p19, hG_m19]; norm_num
  · rw [hG_p19, hG_m19]
    simp only [rrmErrorBound_apply, phiLipThetaZeta_apply]
    norm_num
  · rw [Function.iterate_succ_apply', Function.iterate_one, hG_29, hG_m1]

/-! ### Sharpness 3: Necessity of strict positivity `0 < λ_min` and `0 < μ` -/

/-- **Necessity of strict positivity $0 < \lambda_{\min}$ and $0 < \mu$**: on $\Theta = [-1, 1]$
and $\Xi = [0, 1]$ with smooth concave-in-$\zeta$, $1$-strongly-convex-in-$\theta$ loss
$l(\theta, \zeta) = \tfrac{1}{2}\theta^2 + \theta\zeta$, weakening $0 < \lambda_{\min}$ to the
boundary penalty $\lambda(\theta) = 0$ (satisfying `IsLossSmoothOn Θ Ξ 1 1 1 l`,
`IsLossConcaveOn Θ Ξ l`, `StrongConvexOn Θ 1 (fun θ ↦ l θ ζ)`, and
`IsPenaltyRegularOn Θ 0 0 0 0 lam`) causes:
1. failure of surrogate strong concavity: there is no $\mu > 0$ satisfying
   `IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ`;
2. non-uniqueness of inner maximizers: at $\theta = 0 \in \Theta$, both $0 \in \Xi$ and $1 \in \Xi$
   maximize $\zeta \mapsto \phi(0, 0, \zeta)$ on $\Xi$;
3. non-differentiability of the worst-case surrogate: for every $\theta \in \mathbb{R}$,
   $f(\theta, 0) = \tfrac{1}{2}\theta^2 + \max(\theta, 0)$, so $\theta \mapsto f(\theta, 0)$ is
   not differentiable at $0 \in \Theta$;
4. discontinuity and non-Lipschitzness of the adversarial perturbation map:
   $\theta \mapsto \zeta^\ast(\theta, 0)$ is not continuous at $0$ and fails to be $L$-Lipschitz
   on $\Theta$ for every $L \in \mathbb{R}$. -/
theorem sharpness_zero_penalty_boundary :
    let Θ : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Ξ : Set ℝ := Set.Icc (0 : ℝ) 1
    let l : ℝ → ℝ → ℝ := fun θ ζ ↦ (1 / 2 : ℝ) * θ ^ 2 + θ * ζ
    let lam : ℝ → ℝ := fun _ ↦ 0
    (Θ.Nonempty ∧ IsCompact Θ ∧ Convex ℝ Θ ∧ Ξ.Nonempty ∧ IsCompact Ξ ∧ Convex ℝ Ξ) ∧
    (∀ ζ ∈ Ξ, StrongConvexOn Θ 1 (fun θ ↦ l θ ζ)) ∧
    IsLossSmoothOn Θ Ξ 1 1 1 l ∧
    IsLossConcaveOn Θ Ξ l ∧
    IsPenaltyRegularOn Θ 0 0 0 0 lam ∧
    ¬ (∃ μ : ℝ, IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ) ∧
    ((0 : ℝ) ∈ Θ ∧ (0 : ℝ) ∈ Ξ ∧ (1 : ℝ) ∈ Ξ ∧ (0 : ℝ) ≠ 1 ∧
      IsMaxOn (robustSurrogate l lam sqDistCost 0 0) Ξ 0 ∧
      IsMaxOn (robustSurrogate l lam sqDistCost 0 0) Ξ 1) ∧
    ((∀ θ : ℝ, worstCaseSurrogate l lam sqDistCost Ξ θ 0 = (1 / 2 : ℝ) * θ ^ 2 + max θ 0) ∧
      ¬ DifferentiableAt ℝ (fun θ ↦ worstCaseSurrogate l lam sqDistCost Ξ θ 0) 0) ∧
    (¬ ContinuousAt (fun θ ↦ advPerturbation l lam sqDistCost Ξ θ 0) 0 ∧
      ∀ L : ℝ, ∃ θ ∈ Θ, ∃ θ' ∈ Θ,
        ¬ |advPerturbation l lam sqDistCost Ξ θ 0 - advPerturbation l lam sqDistCost Ξ θ' 0| ≤
            L * |θ - θ'|) := by
  intro Θ Ξ l lam
  have hl_form : ∀ θ ζ : ℝ, l θ ζ = (1 / 2 : ℝ) * θ ^ 2 + 1 * θ * ζ := fun θ ζ ↦ by
    dsimp only [l]; ring
  have hsurr : ∀ θ ζ : ℝ,
      robustSurrogate l lam sqDistCost θ 0 ζ = (1 / 2 : ℝ) * θ ^ 2 + θ * ζ := fun θ ζ ↦ by
    simp only [robustSurrogate_apply, l, lam, zero_mul, sub_zero]
  have hwcs : ∀ θ : ℝ,
      worstCaseSurrogate l lam sqDistCost Ξ θ 0 = (1 / 2 : ℝ) * θ ^ 2 + max θ 0 := by
    intro θ
    rw [worstCaseSurrogate_def]
    rcases le_or_gt 0 θ with hθ | hθ
    · refine IsGreatest.csSup_eq
        ⟨⟨1, by norm_num [Ξ], by dsimp only; rw [hsurr, max_eq_left hθ]; ring⟩, ?_⟩
      rintro _ ⟨ζ, hζ, rfl⟩
      dsimp only
      rw [hsurr, max_eq_left hθ]
      nlinarith [hζ.2]
    · refine IsGreatest.csSup_eq
        ⟨⟨0, by norm_num [Ξ], by dsimp only; rw [hsurr, max_eq_right hθ.le]; ring⟩, ?_⟩
      rintro _ ⟨ζ, hζ, rfl⟩
      dsimp only
      rw [hsurr, max_eq_right hθ.le]
      nlinarith [hζ.1]
  have hadv_pos : ∀ {θ : ℝ}, 0 < θ → advPerturbation l lam sqDistCost Ξ θ 0 = 1 := by
    intro θ hθ
    have h1mem : (1 : ℝ) ∈ Ξ := by norm_num [Ξ]
    have hmax1 : IsMaxOn (robustSurrogate l lam sqDistCost θ 0) Ξ 1 := by
      refine isMaxOn_iff.mpr fun ζ hζ ↦ ?_
      rw [hsurr, hsurr]
      nlinarith [hζ.2]
    have huniq : ∃! z, z ∈ Ξ ∧ IsMaxOn (robustSurrogate l lam sqDistCost θ 0) Ξ z := by
      refine ⟨1, ⟨h1mem, hmax1⟩, fun z ⟨hz, hzmax⟩ ↦ ?_⟩
      have hle := isMaxOn_iff.mp hzmax 1 h1mem
      rw [hsurr, hsurr] at hle
      nlinarith [hz.2]
    exact ((eq_advPerturbation_of_unique huniq).mpr ⟨h1mem, hmax1⟩).symm
  have hadv_neg : ∀ {θ : ℝ}, θ < 0 → advPerturbation l lam sqDistCost Ξ θ 0 = 0 := by
    intro θ hθ
    have h0mem : (0 : ℝ) ∈ Ξ := by norm_num [Ξ]
    have hmax0 : IsMaxOn (robustSurrogate l lam sqDistCost θ 0) Ξ 0 := by
      refine isMaxOn_iff.mpr fun ζ hζ ↦ ?_
      rw [hsurr, hsurr]
      nlinarith [hζ.1]
    have huniq : ∃! z, z ∈ Ξ ∧ IsMaxOn (robustSurrogate l lam sqDistCost θ 0) Ξ z := by
      refine ⟨0, ⟨h0mem, hmax0⟩, fun z ⟨hz, hzmax⟩ ↦ ?_⟩
      have hle := isMaxOn_iff.mp hzmax 0 h0mem
      rw [hsurr, hsurr] at hle
      nlinarith [hz.1]
    exact ((eq_advPerturbation_of_unique huniq).mpr ⟨h0mem, hmax0⟩).symm
  refine ⟨⟨nonempty_Icc.mpr (by norm_num), isCompact_Icc, convex_Icc (-1) 1,
      nonempty_Icc.mpr (by norm_num), isCompact_Icc, convex_Icc 0 1⟩,
    fun ζ _ ↦ strongConvexOn_quad_bilin hl_form ζ,
    isLossSmoothOn_quad_bilin hl_form (by norm_num) (by norm_num) (by norm_num),
    isLossConcaveOn_quad_bilin hl_form,
    isPenaltyRegularOn_const le_rfl,
    ?_,
    ⟨by norm_num [Θ], by norm_num [Ξ], by norm_num [Ξ], by norm_num, ?_, ?_⟩,
    ⟨hwcs, ?_⟩,
    ⟨?_, ?_⟩⟩
  · rintro ⟨μ, hμ⟩
    have hμpos : 0 < μ := hμ.pos
    have hconc := strongConcaveOn_iff_convex.mp
      (hμ.strongConcaveOn (show (0 : ℝ) ∈ Θ by norm_num [Θ]) (show (0 : ℝ) ∈ Ξ by norm_num [Ξ]))
    have hmid := hconc.2 (show (0 : ℝ) ∈ Ξ by norm_num [Ξ]) (show (1 : ℝ) ∈ Ξ by norm_num [Ξ])
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [hsurr, smul_eq_mul, Real.norm_eq_abs, sq_abs] at hmid
    linarith
  · refine isMaxOn_iff.mpr fun ζ _ ↦ ?_
    rw [hsurr, hsurr]; norm_num
  · refine isMaxOn_iff.mpr fun ζ _ ↦ ?_
    rw [hsurr, hsurr]; norm_num
  · intro hdiff
    have hquad : DifferentiableAt ℝ (fun θ : ℝ ↦ (1 / 2 : ℝ) * θ ^ 2) 0 :=
      (differentiableAt_id.pow 2).const_mul (1 / 2 : ℝ)
    have hmax_diff : DifferentiableAt ℝ (fun θ : ℝ ↦ max θ 0) 0 := by
      have hsub := hdiff.sub hquad
      have heq : (fun θ : ℝ ↦ worstCaseSurrogate l lam sqDistCost Ξ θ 0) -
          (fun θ : ℝ ↦ (1 / 2 : ℝ) * θ ^ 2) = fun θ : ℝ ↦ max θ 0 := by
        funext θ
        simp only [Pi.sub_apply, hwcs]
        ring
      rwa [heq] at hsub
    set d := deriv (fun θ : ℝ ↦ max θ 0) 0
    have hd : HasDerivAt (fun θ : ℝ ↦ max θ 0) d 0 := hmax_diff.hasDerivAt
    have hright : Tendsto (slope (fun θ : ℝ ↦ max θ 0) 0) (𝓝[>] 0) (𝓝 d) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd.hasDerivWithinAt
    have hright_one : Tendsto (slope (fun θ : ℝ ↦ max θ 0) 0) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htpos : (0 : ℝ) < t := ht
      rw [slope_def_field, max_eq_left htpos.le, max_self, sub_zero, div_self htpos.ne']
    have hd1 : d = 1 := tendsto_nhds_unique hright hright_one
    have hleft : Tendsto (slope (fun θ : ℝ ↦ max θ 0) 0) (𝓝[<] 0) (𝓝 d) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp hd.hasDerivWithinAt
    have hleft_zero : Tendsto (slope (fun θ : ℝ ↦ max θ 0) 0) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htneg : t < (0 : ℝ) := ht
      rw [slope_def_field, max_eq_right htneg.le, max_self, sub_zero, zero_div]
    have hd0 : d = 0 := tendsto_nhds_unique hleft hleft_zero
    exact one_ne_zero (hd1.symm.trans hd0)
  · intro hcont
    have hright : Tendsto (fun θ ↦ advPerturbation l lam sqDistCost Ξ θ 0) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact (hadv_pos hθ).symm
    have hleft : Tendsto (fun θ ↦ advPerturbation l lam sqDistCost Ξ θ 0) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact (hadv_neg hθ).symm
    have hv1 : advPerturbation l lam sqDistCost Ξ 0 0 = 1 :=
      tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hright
    have hv0 : advPerturbation l lam sqDistCost Ξ 0 0 = 0 :=
      tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hleft
    exact one_ne_zero (hv1.symm.trans hv0)
  · intro L
    set M : ℝ := max L 0 + 1
    have hM_ge : 1 ≤ M := by
      have h0 : (0 : ℝ) ≤ max L 0 := le_max_right L 0
      linarith
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
    set δ : ℝ := 1 / (2 * M)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 / 2 := by
      dsimp only [δ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    refine ⟨δ, ⟨by linarith, by linarith⟩, -δ, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hadv_pos hδ_pos, hadv_neg (neg_lt_zero.mpr hδ_pos)]
    intro hlip
    have hdiff_δ : |δ - -δ| = 1 / M := by
      rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      dsimp only [δ]
      field_simp [hM_pos.ne']
    rw [sub_zero, abs_one, hdiff_δ] at hlip
    have hLM : L * (1 / M) ≤ (M - 1) * (1 / M) := by
      have hLle : L ≤ M - 1 := by
        dsimp only [M]
        linarith [le_max_left L 0]
      exact mul_le_mul_of_nonneg_right hLle (by positivity)
    have h1le : 1 ≤ (M - 1) * (1 / M) := hlip.trans hLM
    have hmul := mul_le_mul_of_nonneg_right h1le hM_pos.le
    have hsimp : (M - 1) * (1 / M) * M = M - 1 := by field_simp [hM_pos.ne']
    linarith

/-! ### Sharpness 4: Necessity of the strict step-size inequality in Theorem 2 -/

/-- **Sharpness of the strict DR-RGD step-size bound
$\eta < 2(\gamma - \varepsilon L_{\theta\xi}^f) / \beta^2$**: for positive parameters $\gamma = 1$,
$\varepsilon = 0$, $L_{\theta\xi}^f = 0$, and $\beta = 1$, weakening the strict inequality to the
upper boundary $\eta = 2(1 - 0 \cdot 0) / 1^2 = 2$ yields $\kappa_{\mathrm{gd}} =
\mathrm{rgdRate}(2, 1, 0, 0, 1) = 1$ (so $\neg(\kappa_{\mathrm{gd}} < 1)$). Realizing these exact
constants on $\Theta = [-1, 1]$ and $\Xi = [0, 1]$ with $\hat{P}(\theta) = \delta_0$,
$l(\theta, \zeta) = \tfrac{1}{2}\theta^2$, and $\lambda(\theta) = 1$ (where all standing
regularity hypotheses hold and $0 \in \Theta$ is the unique robust performative stable point), the
exact repeated gradient descent operator $G_{\mathrm{gd}}(\theta) =
\mathrm{Proj}_\Theta(\theta - 2\theta)$ satisfies $G_{\mathrm{gd}}(\theta) = -\theta$ on
$\Theta$. Starting at $\theta_0 = 1 \in \Theta$, the iterates $\theta_{t+1} =
G_{\mathrm{gd}}(\theta_t)$ satisfy $|\theta_t - 0| = 1$ for every $t \in \mathbb{N}$ and oscillate
persistently rather than converging to $0$. -/
theorem sharpness_rgd_stepsize_boundary :
    let Θ : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Ξ : Set ℝ := Set.Icc (0 : ℝ) 1
    let P_hat : ℝ → Measure ℝ := fun _ ↦ Measure.dirac 0
    let l : ℝ → ℝ → ℝ := fun θ _ ↦ (1 / 2 : ℝ) * θ ^ 2
    let lam : ℝ → ℝ := fun _ ↦ 1
    let G_gd : ℝ → ℝ := fun θ ↦ projOn Θ (θ - (2 : ℝ) • θ)
    (2 * ((1 : ℝ) - 0 * 0) / (1 : ℝ) ^ 2 = 2 ∧
      rgdRate 2 1 0 0 1 = 1 ∧
      ¬ rgdRate 2 1 0 0 1 < 1) ∧
    (Θ.Nonempty ∧ IsCompact Θ ∧ IsClosed Θ ∧ Convex ℝ Θ ∧
      Ξ.Nonempty ∧ IsCompact Ξ ∧ Convex ℝ Ξ ∧ Metric.diam Ξ = 1) ∧
    (∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ) ∧
    IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) 0 ∧
    (∀ ζ ∈ Ξ, StrongConvexOn Θ 1 (fun θ ↦ l θ ζ)) ∧
    IsLossSmoothOn Θ Ξ 1 0 0 l ∧
    IsLossConcaveOn Θ Ξ l ∧
    (IsPenaltyRegularOn Θ 1 1 0 0 lam ∧ (0 : ℝ) < 1) ∧
    IsSurrogateConcaveOn Θ Ξ l lam sqDistCost 2 ∧
    (surrogateLipThetaTheta 1 0 0 0 0 (Metric.diam Ξ) 2 = 1 ∧
      surrogateLipThetaXi 1 0 0 (Metric.diam Ξ) 2 = 0 ∧
      rgdSmoothness 1 0 0 = 1) ∧
    (IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat 0 ∧
      ∀ θ_s, IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s → θ_s = 0) ∧
    ((∀ θ : ℝ, advPerturbation l lam sqDistCost Ξ θ 0 = 0 ∧
        (∫ ξ, (gradient (fun x ↦ l x (advPerturbation l lam sqDistCost Ξ θ ξ)) θ -
          gradient lam θ * sqDistCost ξ (advPerturbation l lam sqDistCost Ξ θ ξ)) ∂(P_hat θ)) =
          θ) ∧
      (∀ θ ∈ Θ, G_gd θ = -θ) ∧
      (1 : ℝ) ∈ Θ ∧
      (∀ t : ℕ, |G_gd^[t] 1 - 0| = 1) ∧
      ¬ Tendsto (fun t ↦ G_gd^[t] 1) atTop (𝓝 0)) := by
  intro Θ Ξ P_hat l lam G_gd
  have hΘne : Θ.Nonempty := nonempty_Icc.mpr (by norm_num)
  have hΞne : Ξ.Nonempty := nonempty_Icc.mpr (by norm_num)
  have hdiam : Metric.diam Ξ = 1 := by
    simpa only [sub_zero] using Real.diam_Icc (a := (0 : ℝ)) (b := 1) (by norm_num)
  have hl_form : ∀ θ ζ : ℝ, l θ ζ = (1 / 2 : ℝ) * θ ^ 2 + 0 * θ * ζ := fun θ ζ ↦ by
    dsimp only [l]; ring
  have hwcs : ∀ θ : ℝ, worstCaseSurrogate l lam sqDistCost Ξ θ 0 = (1 / 2 : ℝ) * θ ^ 2 :=
    fun θ ↦ (advPerturbation_and_worstCase_quad_zero (u := 0) (v := 1) (a := 1)
      le_rfl zero_le_one (fun _ _ ↦ rfl) θ).2
  have hG_neg : ∀ θ ∈ Θ, G_gd θ = -θ := by
    intro θ hθ
    dsimp only [G_gd]
    rw [show θ - (2 : ℝ) • θ = -θ by simp only [smul_eq_mul]; ring]
    exact projOn_eq_self_of_mem hΘne isClosed_Icc (convex_Icc (-1) 1)
      ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hiter : ∀ t : ℕ, G_gd^[t] 1 = (-1 : ℝ) ^ t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      have hmem : (-1 : ℝ) ^ t ∈ Θ := by
        have habs : |(-1 : ℝ) ^ t| = 1 := by simp only [abs_pow, abs_neg, abs_one, one_pow]
        exact abs_le.mp habs.le
      rw [hG_neg _ hmem, pow_succ]
      ring
  have habs_all : ∀ t : ℕ, |G_gd^[t] 1 - 0| = 1 := by
    intro t
    rw [hiter t, sub_zero, abs_pow, abs_neg, abs_one, one_pow]
  have hsc_surr : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost 2 := by
    simpa only [mul_one] using
      isSurrogateConcaveOn_quad_bilin (Θ := Θ) (u := 0) (v := 1) hl_form zero_lt_one
  refine ⟨⟨by norm_num, ?_, ?_⟩,
    ⟨hΘne, isCompact_Icc, isClosed_Icc, convex_Icc (-1) 1,
      hΞne, isCompact_Icc, convex_Icc 0 1, hdiam⟩,
    fun _ _ ↦ dirac_mem_supportedProbMeasures measurableSet_Icc (by norm_num [Ξ]),
    isEpsilonSensitive_const (X := Θ) (Measure.dirac (0 : ℝ)),
    fun ζ _ ↦ strongConvexOn_quad_bilin hl_form ζ,
    isLossSmoothOn_quad_bilin hl_form (by norm_num) (by norm_num) (by norm_num),
    isLossConcaveOn_quad_bilin hl_form,
    ⟨isPenaltyRegularOn_const zero_le_one, zero_lt_one⟩,
    hsc_surr,
    ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_⟩,
    ⟨?_, hG_neg, by norm_num [Θ], habs_all,
      not_tendsto_zero_of_abs_eq_one (N := 0) fun t _ ↦ habs_all t⟩⟩
  · simp only [rgdRate_apply]; norm_num
  · simp only [rgdRate_apply]; norm_num
  · simp only [surrogateLipThetaTheta_apply]; norm_num
  · simp only [surrogateLipThetaXi_apply]; norm_num
  · simp only [rgdSmoothness_apply]; norm_num
  · rw [isRobustPerformativeStable_iff]
    refine ⟨by norm_num [Θ], isMinOn_iff.mpr fun x _ ↦ ?_⟩
    simp only [decoupledRisk_apply, P_hat, integral_dirac, hwcs]
    nlinarith [sq_nonneg x]
  · intro θ_s hstab
    rw [isRobustPerformativeStable_iff] at hstab
    have hle := isMinOn_iff.mp hstab.2 0 (by norm_num [Θ])
    simp only [decoupledRisk_apply, P_hat, integral_dirac, hwcs] at hle
    have hsq : θ_s ^ 2 ≤ 0 := by nlinarith
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg θ_s))
  · intro θ
    have hadv : advPerturbation l lam sqDistCost Ξ θ 0 = 0 :=
      (advPerturbation_and_worstCase_quad_zero (u := 0) (v := 1) (a := 1)
        le_rfl zero_le_one (fun _ _ ↦ rfl) θ).1
    refine ⟨hadv, ?_⟩
    simp only [P_hat, integral_dirac]
    rw [hadv, gradient_quad_bilin_fst hl_form, gradient_const_real]
    ring

end Papers.arxiv_2602_06730
