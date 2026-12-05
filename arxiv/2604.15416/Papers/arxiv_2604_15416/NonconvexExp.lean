module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingzhi Yu, Rui Pan, Yuxing Liu, Difan Zou,
   Tong Zhang, "StoSignSGD: Unbiased Structural Stochasticity Fixes SignSGD for Training Large
   Language Models", arXiv:2604.15416 (v2), https://arxiv.org/abs/2604.15416. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15416.Defs
public import Papers.arxiv_2604_15416.StochasticSign
public import Papers.arxiv_2604_15416.ConvexUpper
public import Papers.arxiv_2604_15416.Stationarity
public import PaperLib.Optimization.NonsmoothOptimization.RandomScaling

import Papers.arxiv_2604_15416.ConvexLower
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Non-Convex Theory with Exponential Random Scaling

Formalization of Non-smooth Non-convex StoSignSGD with exponential random scaling
(`alg:nonconvex-stosignsgd`) and its convergence rate and oracle complexity guarantee
(`thm:nonconvex-bound`) for `arXiv:2604.15416v2` (*StoSignSGD: Unbiased Structural Stochasticity
Fixes SignSGD for Training Large Language Models*).

## Main declarations

- `nonconvexEta`, `nonconvexDeltaTraj`, `nonconvexIterTraj`, `nonconvexBlockAvg`:
  restarted block step size, direction trajectory, exponentially scaled iterate sequence, and
  block averages for Algorithm 2 (`alg:nonconvex-stosignsgd`).
- `nonconvex_exp_step_identity`: one-step exponential random scaling Taylor identity
  `E[f(x_{t+1}) - f(x_t)] = E[⟪g_t, δ_t⟫]` derived via Tonelli and conditional expectation.
- `nonconvex_bound_general`: general block-restarted nonconvex stationarity bound on the explicit
  empirical surrogate `U_k`, `ENNReal` `lintegral`, existence of an `(δ, ε)`-stationary point,
  and conditional Bochner expectation.
- `thm_nonconvex_bound`: specialization to the parameter choices of `thm:nonconvex-bound` with
  repaired complexity bounds (`≤ 39340 Δ_f ‖L‖₁² δ^{1/2} ε^{-7/2}` when both ceiling arguments
  are `≥ 1`, and the sharp `(⌈·⌉ ≤ · + 1)` product unconditionally).

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2604.15416v2`):
- Section 2.4 (`arxiv.tex:182-229`): `\label{alg:nonconvex-stosignsgd}`,
  `\label{thm:nonconvex-bound}`.
- Appendix C.4 (`arxiv.tex:1388-1447`): proof of `\label{thm:nonconvex-bound}`, including
  `\label{eq:grad+regret}`, `\label{eq:def-uk}`, `\label{eq:bound-grad-inner-prod}`,
  `\label{eq:bound-regret-T}`, `\label{eq:pre-bound}`, `\label{eq:Sk-diam}`, and
  `\label{eq:xb^k-center}`.

## Formalization notes

In `thm:nonconvex-bound` (`arxiv.tex:223`, `arxiv.tex:1446`), the stated complexity constant
`39326` reflects the unrounded `N` formula from `arxiv.tex:1441` rather than the theorem's
rounded-up choice `N = ⌈751 ‖L‖₁² ε^{-2}⌉`, for which `4 · (7 √14 / 2) · 751 = 10514 √14 ≈
39339.79 > 39326`, and the bound `⌈x⌉ ≤ 2x` requires `x ≥ 1`. Both the unconditional `(· + 1)`
product bound and the conditional `39340` bound (when both ceiling arguments are `≥ 1`) are proved
in `thm_nonconvex_bound`. See `Papers/arxiv-2604.15416/README.md#formalization-notes` for details
and the counterexample reference.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2604_15416

open scoped Papers.arxiv_2604_15416

private abbrev RVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma measurable_piLp_eval {d : ℕ} (i : Fin d) : Measurable fun v : RVec d ↦ v i :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable

private lemma integrable_lpNorm_one_of_integrable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Ω → RVec d} (hv : Integrable v P) :
    Integrable (fun ω ↦ Convex.lpNorm 1 (v ω)) P := by
  have heq : (fun ω ↦ Convex.lpNorm 1 (v ω)) = fun ω ↦ ∑ i : Fin d, |v ω i| :=
    funext fun ω ↦ Convex.lpNorm_one_eq _
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦ ((integrable_piLp_iff (q := 2)).1 hv i).abs

private lemma integrable_inner_bounded {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u v : Ω → RVec d} (hu : Integrable u P) (hv_m : AEStronglyMeasurable v P)
    {C : ℝ} (hC : ∀ ω, Convex.lpNorm ⊤ (v ω) ≤ C) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) P := by
  refine ((integrable_lpNorm_one_of_integrable hu).mul_const C).mono'
    (continuous_inner.comp_aestronglyMeasurable (hu.aestronglyMeasurable.prodMk hv_m))
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (Convex.abs_inner_le_lpNorm_mul (p := 1) (q := ⊤) _ _).trans
    (mul_le_mul_of_nonneg_left (hC ω) (Convex.lpNorm_nonneg 1 _))

/-! ### Algorithm 2: Non-smooth Non-convex StoSignSGD (`alg:nonconvex-stosignsgd`) -/

section Algorithm

/-- Periodic block-restarted step size `η_m = √2 D_∞ / √((m mod N) + 1)` for
`alg:nonconvex-stosignsgd` and `thm:nonconvex-bound`. -/
def nonconvexEta (N : ℕ) (DInf : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt 2 * DInf / Real.sqrt (((m % N : ℕ) : ℝ) + 1)

theorem nonconvexEta_def (N : ℕ) (DInf : ℝ) (m : ℕ) :
    nonconvexEta N DInf m = Real.sqrt 2 * DInf / Real.sqrt (((m % N : ℕ) : ℝ) + 1) := by rfl

@[simp]
theorem nonconvexEta_apply (N : ℕ) (DInf : ℝ) (m : ℕ) :
    nonconvexEta N DInf m = Real.sqrt 2 * DInf / Real.sqrt (((m % N : ℕ) : ℝ) + 1) := by rfl

theorem nonconvexEta_block {N : ℕ} (DInf : ℝ) (k : ℕ) {j : ℕ} (hj : j < N) :
    nonconvexEta N DInf (k * N + j) = Real.sqrt 2 * DInf / Real.sqrt ((j : ℝ) + 1) := by
  rw [nonconvexEta_def, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]

/-- Direction and gradient-bound trajectory `(δ_t, G_t)` of `alg:nonconvex-stosignsgd` produced
by Online StoSignSGD on `boxBall DInf` with periodic step size `nonconvexEta N DInf`. -/
def nonconvexDeltaTraj {d : ℕ} (DInf : ℝ) (N : ℕ) (Δ₀ : EuclideanSpace ℝ (Fin d))
    (g n : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  onlineStoSignSGDTraj (boxBall DInf) Δ₀ g (nonconvexEta N DInf) n

theorem nonconvexDeltaTraj_def {d : ℕ} (DInf : ℝ) (N : ℕ) (Δ₀ : EuclideanSpace ℝ (Fin d))
    (g n : ℕ → EuclideanSpace ℝ (Fin d)) :
    nonconvexDeltaTraj DInf N Δ₀ g n =
      onlineStoSignSGDTraj (boxBall DInf) Δ₀ g (nonconvexEta N DInf) n := by rfl

@[simp]
theorem nonconvexDeltaTraj_zero {d : ℕ} (DInf : ℝ) (N : ℕ) (Δ₀ : EuclideanSpace ℝ (Fin d))
    (g n : ℕ → EuclideanSpace ℝ (Fin d)) :
    nonconvexDeltaTraj DInf N Δ₀ g n 0 = (Δ₀, 0) := by
  rw [nonconvexDeltaTraj_def, onlineStoSignSGDTraj_zero]

@[simp]
theorem nonconvexDeltaTraj_succ {d : ℕ} (DInf : ℝ) (N : ℕ) (Δ₀ : EuclideanSpace ℝ (Fin d))
    (g n : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    nonconvexDeltaTraj DInf N Δ₀ g n (t + 1) =
      onlineStoSignSGDStep (boxBall DInf) (nonconvexDeltaTraj DInf N Δ₀ g n t)
        (g t) (nonconvexEta N DInf t) (n t) := by
  rw [nonconvexDeltaTraj_def, onlineStoSignSGDTraj_succ]

theorem nonconvexDeltaTraj_mem_boxBall {d : ℕ} {DInf : ℝ} (hD : 0 ≤ DInf) (N : ℕ)
    {Δ₀ : EuclideanSpace ℝ (Fin d)} (hΔ₀ : Δ₀ ∈ boxBall DInf)
    (g n : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (nonconvexDeltaTraj DInf N Δ₀ g n t).1 ∈ boxBall DInf := by
  have hX : IsConvexDomain (boxBall (d := d) DInf) (2 * DInf) := by
    simpa using isConvexDomain_boxBall (d := d) (mul_nonneg zero_le_two hD)
  rw [nonconvexDeltaTraj_def, onlineStoSignSGDTraj_def]
  exact onlineStoSignSGDTrajFrom_mem hX hΔ₀ g (nonconvexEta N DInf) n t

theorem nonconvexDeltaTraj_G_le_coordHistNorm {d T : ℕ} (DInf : ℝ) (N : ℕ)
    (Δ₀ : EuclideanSpace ℝ (Fin d)) (g n : ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : t ≤ T) (i : Fin d) :
    (nonconvexDeltaTraj DInf N Δ₀ g n t).2 i ≤
      coordHistNorm (fun s : Fin T ↦ g s.1) i := by
  rw [nonconvexDeltaTraj_def]
  exact onlineStoSignSGDTraj_G_le_coordHistNorm (boxBall DInf) Δ₀ g (nonconvexEta N DInf) n ht i

theorem nonconvexDeltaTraj_block_eq {d : ℕ} (DInf : ℝ) (N : ℕ)
    (Δ₀ : EuclideanSpace ℝ (Fin d)) (g n : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∀ {j : ℕ}, j ≤ N →
      onlineStoSignSGDTrajFrom (boxBall DInf)
        (nonconvexDeltaTraj DInf N Δ₀ g n (k * N)).1
        (nonconvexDeltaTraj DInf N Δ₀ g n (k * N)).2
        (fun m ↦ g (k * N + m))
        (fun m ↦ Real.sqrt 2 * DInf / Real.sqrt ((m : ℝ) + 1))
        (fun m ↦ n (k * N + m)) j =
      nonconvexDeltaTraj DInf N Δ₀ g n (k * N + j) := by
  intro j hj
  induction j with
  | zero => simp
  | succ m ih =>
      have hm_lt : m < N := Nat.lt_of_succ_le hj
      rw [onlineStoSignSGDTrajFrom_succ, ih hm_lt.le, ← Nat.add_assoc, nonconvexDeltaTraj_succ,
        nonconvexEta_block DInf k hm_lt]

/-- Exponentially scaled iterate trajectory `x_{t+1} = x_t + s_t • δ_t` of
`alg:nonconvex-stosignsgd`. -/
def nonconvexIterTraj {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (δ : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℕ → ℝ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 => nonconvexIterTraj x₀ δ s t + s t • δ t

@[simp]
theorem nonconvexIterTraj_zero {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (δ : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℕ → ℝ) : nonconvexIterTraj x₀ δ s 0 = x₀ := by rfl

@[simp]
theorem nonconvexIterTraj_succ {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (δ : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℕ → ℝ) (t : ℕ) :
    nonconvexIterTraj x₀ δ s (t + 1) = nonconvexIterTraj x₀ δ s t + s t • δ t := by rfl

/-- Block-averaged iterate `x̄^k = N⁻¹ ∑_{j=0}^{N-1} x_{k N + j + 1}`
(`alg:nonconvex-stosignsgd`). -/
def nonconvexBlockAvg {d : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin d)) (N k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ j : Fin N, x (k * N + j.1 + 1)

theorem nonconvexBlockAvg_def {d : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin d)) (N k : ℕ) :
    nonconvexBlockAvg x N k = (N : ℝ)⁻¹ • ∑ j : Fin N, x (k * N + j.1 + 1) := by rfl

@[simp]
theorem nonconvexBlockAvg_apply {d : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin d)) (N k : ℕ) (i : Fin d) :
    nonconvexBlockAvg x N k i = (N : ℝ)⁻¹ * ∑ j : Fin N, x (k * N + j.1 + 1) i := by
  rw [nonconvexBlockAvg_def, PiLp.smul_apply, smul_eq_mul]
  change (N : ℝ)⁻¹ * (∑ j : Fin N, x (k * N + j.1 + 1)).ofLp i = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]

private lemma aestronglyMeasurable_nonconvexDeltaTraj {d T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {DInf : ℝ} (hD : 0 ≤ DInf) (N : ℕ)
    (Δ₀ : RVec d) {g n : Fin T → Ω → RVec d}
    (hg_m : ∀ t : Fin T, AEStronglyMeasurable (g t) P)
    (hn_m : ∀ t : Fin T, AEStronglyMeasurable (n t) P) (k : ℕ) :
    AEStronglyMeasurable (fun ω ↦
      nonconvexDeltaTraj DInf N Δ₀ (padSeq fun r ↦ g r ω) (padSeq fun r ↦ n r ω) k) P := by
  have hX : IsConvexDomain (boxBall (d := d) DInf) (2 * DInf) := by
    simpa using isConvexDomain_boxBall (d := d) (mul_nonneg zero_le_two hD)
  simp_rw [nonconvexDeltaTraj_def, onlineStoSignSGDTraj_def]
  exact ((measurable_onlineStoSignSGDTrajFrom_fin (T := T) hX (nonconvexEta N DInf) k
    ).comp_aemeasurable (aemeasurable_const.prodMk (aemeasurable_const.prodMk
      ((aemeasurable_pi_iff.mpr fun s ↦ (hg_m s).aemeasurable).prodMk
        (aemeasurable_pi_iff.mpr fun s ↦ (hn_m s).aemeasurable))))).aestronglyMeasurable

private lemma aestronglyMeasurable_nonconvexIterTraj {d T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (x₀ : RVec d)
    {δ : ℕ → Ω → RVec d} (hδ_m : ∀ t : ℕ, AEStronglyMeasurable (δ t) P)
    {s : Fin T → Ω → ℝ} (hs_m : ∀ t : Fin T, AEStronglyMeasurable (s t) P) (k : ℕ) :
    AEStronglyMeasurable (fun ω ↦ nonconvexIterTraj x₀ (fun r ↦ δ r ω)
      (padSeq fun r ↦ s r ω) k) P := by
  induction k with
  | zero => simpa using aestronglyMeasurable_const
  | succ m ih =>
      simp only [nonconvexIterTraj_succ]
      have hsm : AEStronglyMeasurable (fun ω ↦ padSeq (fun r ↦ s r ω) m) P := by
        by_cases hm : m < T
        · simp_rw [padSeq_of_lt _ hm]; exact hs_m ⟨m, hm⟩
        · simp_rw [padSeq_of_le _ (not_lt.mp hm)]; exact aestronglyMeasurable_const
      exact ih.add (hsm.smul (hδ_m m))

end Algorithm

/-! ### Exponential random scaling step identity and conditional variance -/

section RandomScalingStep

private lemma measurable_gradient_of_differentiable {d : ℕ} {f : RVec d → ℝ}
    (hf : Differentiable ℝ f) : Measurable (gradient f) := by
  have hcoord (i : Fin d) : Measurable (fun y : RVec d ↦ gradient f y i) := by
    let e : RVec d := EuclideanSpace.single i (1 : ℝ)
    let approx (n : ℕ) (y : RVec d) : ℝ :=
      ((n : ℝ) + 1) * (f (y + ((n : ℝ) + 1)⁻¹ • e) - f y)
    have htend : Tendsto approx atTop (𝓝 (fun y ↦ gradient f y i)) := by
      rw [tendsto_pi_nhds]
      intro y
      have hline : HasDerivAt (fun t : ℝ ↦ y + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
      have hfderiv : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f y))
          ((fun t : ℝ ↦ y + t • e) 0) := by
        simpa using (hf y).hasGradientAt.hasFDerivAt
      have hslope := (hfderiv.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
      have hinner : (InnerProductSpace.toDual ℝ (RVec d) (gradient f y)) e = gradient f y i := by
        rw [InnerProductSpace.toDual_apply_apply]
        dsimp only [e]
        rw [EuclideanSpace.inner_single_right]; simp
      rw [hinner] at hslope
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun n ↦ inv_pos.mpr (by positivity))
      exact (hslope.comp hinv).congr fun n ↦ by simp [approx]
    exact measurable_of_tendsto_metrizable (fun n ↦ (continuous_const.mul
      ((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous)).measurable)
      htend
  rw [show gradient f = fun y ↦ WithLp.toLp 2 (fun i : Fin d ↦ gradient f y i) from rfl]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp (Measurable.of_eval hcoord)

private lemma aestronglyMeasurable_sub_condExp_comp {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {E F : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {φ : E → F} (hφ : Measurable φ) {x : Ω → E} (hx : AEStronglyMeasurable[m] x P) :
    AEStronglyMeasurable[m] (fun ω ↦ φ (x ω)) P := by
  rcases hx with ⟨x', hx'_sm, hx'_ae⟩
  exact ⟨fun ω ↦ φ (x' ω), (hφ.comp hx'_sm.measurable).stronglyMeasurable,
    hx'_ae.mono fun ω hω ↦ by simp [hω]⟩

private lemma integrable_condExp_sq_and_sub_sq_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {Z Y : Ω → ℝ} (hZ_m : AEStronglyMeasurable Z P)
    (hZ_sq : Integrable (fun ω ↦ (Z ω) ^ 2) P) (hZY : P[Z | m] =ᵐ[P] Y) :
    Integrable Y P ∧ Integrable (fun ω ↦ (Y ω) ^ 2) P ∧
      Integrable (fun ω ↦ (Y ω - Z ω) ^ 2) P ∧
      ∫ ω, (Y ω - Z ω) ^ 2 ∂P ≤ ∫ ω, (Z ω) ^ 2 ∂P := by
  have hZ_int : Integrable Z P := (hZ_sq.add (integrable_const (1 : ℝ))).mono' hZ_m
    (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp; nlinarith [sq_abs (Z ω), sq_nonneg (|Z ω| - 1)])
  have hY_int : Integrable Y P := integrable_condExp.congr hZY
  have hcond_sq : (fun ω ↦ (P[Z | m] ω) ^ 2) ≤ᵐ[P] P[fun ω ↦ (Z ω) ^ 2 | m] := by
    simpa [Real.norm_eq_abs, sq_abs] using (Integrable.norm_condExp_rpow_le (m := m) (μ := P)
      (f := Z) (p := 2) one_le_two (by simpa [Real.norm_eq_abs, sq_abs] using hZ_sq))
  have hm_ce : AEStronglyMeasurable (P[Z | m]) P :=
    ((stronglyMeasurable_condExp (m := m) (μ := P) (f := Z)).mono hm).aestronglyMeasurable
  have hce_sq : Integrable (fun ω ↦ (P[Z | m] ω) ^ 2) P :=
    integrable_condExp.mono' ((continuous_pow 2).comp_aestronglyMeasurable hm_ce)
      (hcond_sq.mono fun ω h1 ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le h1)
  have hY_sq : Integrable (fun ω ↦ (Y ω) ^ 2) P := hce_sq.congr (hZY.mono fun ω hω ↦ by simp [hω])
  have hYZ_diff_sq : Integrable (fun ω ↦ (Y ω - Z ω) ^ 2) P :=
    ((hY_sq.add hZ_sq).const_mul 2).mono'
      ((continuous_pow 2).comp_aestronglyMeasurable (hY_int.aestronglyMeasurable.sub hZ_m))
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp; nlinarith [sq_nonneg (Y ω + Z ω)])
  have hprod_int : Integrable (fun ω ↦ P[Z | m] ω * (Z ω - P[Z | m] ω)) P :=
    (hce_sq.add (hZ_sq.add hce_sq)).mono' (hm_ce.mul (hZ_m.sub hm_ce)) (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp; nlinarith [sq_abs (P[Z | m] ω), sq_abs (Z ω - P[Z | m] ω),
        sq_nonneg (|P[Z | m] ω| - |Z ω - P[Z | m] ω|), abs_mul (P[Z | m] ω) (Z ω - P[Z | m] ω),
        sq_nonneg (Z ω + P[Z | m] ω)])
  have hcross_zero : ∫ ω, P[Z | m] ω * (Z ω - P[Z | m] ω) ∂P = 0 := by
    have hid := condExp_of_stronglyMeasurable hm
      (stronglyMeasurable_condExp (m := m) (μ := P) (f := Z))
      (integrable_condExp (m := m) (μ := P) (f := Z))
    rw [← integral_condExp (f := fun ω ↦ P[Z | m] ω * (Z ω - P[Z | m] ω)) hm]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [condExp_mul_of_aestronglyMeasurable_left (stronglyMeasurable_condExp (m := m)
      (μ := P) (f := Z)).aestronglyMeasurable hprod_int (hZ_int.sub integrable_condExp),
      condExp_sub hZ_int (integrable_condExp (m := m) (μ := P) (f := Z)) m] with ω h1 h2
    change P[fun ω ↦ P[Z | m] ω * (Z ω - P[Z | m] ω) | m] ω =
      P[Z | m] ω * P[fun ω ↦ Z ω - P[Z | m] ω | m] ω at h1
    change P[fun ω ↦ Z ω - P[Z | m] ω | m] ω = P[Z | m] ω - P[P[Z | m] | m] ω at h2
    rw [h1, h2, hid, sub_self, Pi.zero_apply, mul_zero]
  have hint_diff_ce : Integrable (fun ω ↦ (P[Z | m] ω - Z ω) ^ 2) P :=
    hYZ_diff_sq.congr (hZY.symm.mono fun ω hω ↦ by simp [hω])
  have hsum_int : ∫ ω, (Z ω) ^ 2 ∂P =
      ∫ ω, (P[Z | m] ω - Z ω) ^ 2 ∂P + ∫ ω, (P[Z | m] ω) ^ 2 ∂P := by
    rw [integral_congr_ae (ae_of_all P fun ω ↦ show (Z ω) ^ 2 = ((P[Z | m] ω - Z ω) ^ 2 +
        2 * (P[Z | m] ω * (Z ω - P[Z | m] ω))) + (P[Z | m] ω) ^ 2 by ring),
      integral_add (f := fun ω ↦ (P[Z | m] ω - Z ω) ^ 2 + 2 * (P[Z | m] ω * (Z ω - P[Z | m] ω)))
        (g := fun ω ↦ (P[Z | m] ω) ^ 2) (hint_diff_ce.add (hprod_int.const_mul 2)) hce_sq,
      integral_add (hint_diff_ce) (hprod_int.const_mul 2), integral_const_mul, hcross_zero,
      mul_zero, add_zero]
  have hdiff_le : ∫ ω, (Y ω - Z ω) ^ 2 ∂P ≤ ∫ ω, (Z ω) ^ 2 ∂P := by
    have heq : ∫ ω, (Y ω - Z ω) ^ 2 ∂P = ∫ ω, (P[Z | m] ω - Z ω) ^ 2 ∂P :=
      integral_congr_ae (hZY.symm.mono fun ω hω ↦ by simp [hω])
    linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg (P[Z | m] ω)]
  exact ⟨hY_int, hY_sq, hYZ_diff_sq, hdiff_le⟩

private lemma ray_intervalIntegral_rescale {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : E → E} {x Δ : E} {s : ℝ} (hs : 0 < s) :
    (∫ t in (0 : ℝ)..1, ⟪g (x + t • (s • Δ)), s • Δ⟫_ℝ) =
      ∫ u in Set.Ioc 0 s, ⟪g (x + u • Δ), Δ⟫_ℝ := by
  have hrew : (fun t : ℝ ↦ ⟪g (x + t • (s • Δ)), s • Δ⟫_ℝ) =
      fun t : ℝ ↦ s * ⟪g (x + (s * t) • Δ), Δ⟫_ℝ := funext fun t ↦ by
    rw [real_inner_smul_right, smul_smul, mul_comm t s]
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := fun u : ℝ ↦ ⟪g (x + u • Δ), Δ⟫_ℝ) hs.ne',
    smul_eq_mul, mul_zero, mul_one, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul,
    intervalIntegral.integral_of_le hs.le]

private lemma lintegral_sub_expMeasure_le_lintegral_inner {d : ℕ} {f : RVec d → ℝ}
    (hf_wb : IsWellBehaved f) (x₀ Δ : RVec d) :
    ∫⁻ r : ℝ, ‖f (x₀ + r • Δ) - f x₀‖ₑ ∂(expMeasure 1) ≤
      ∫⁻ u : ℝ, ‖⟪gradient f (x₀ + u • Δ), Δ⟫_ℝ‖ₑ ∂(expMeasure 1) := by
  obtain ⟨hf_diff, hf_line⟩ := isWellBehaved_iff.1 hf_wb
  set μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let φ : ℝ → ℝ≥0∞ := fun u ↦ ‖⟪gradient f (x₀ + u • Δ), Δ⟫_ℝ‖ₑ
  have hφ_m : Measurable φ := (continuous_inner.measurable.comp
    (((measurable_gradient_of_differentiable hf_diff).comp
      (measurable_const.add (measurable_id.smul_const Δ))).prodMk measurable_const)).eNorm
  let K : ℝ × ℝ → ℝ≥0∞ :=
    {q : ℝ × ℝ | q.2 ≤ q.1}.indicator fun q ↦ ENNReal.ofReal (Real.exp (-q.1)) * φ q.2
  have hK_m : Measurable K := ((ENNReal.continuous_ofReal.measurable.comp
    (Real.continuous_exp.comp continuous_fst.neg).measurable).mul
    (hφ_m.comp measurable_snd)).indicator (measurableSet_le measurable_snd measurable_fst)
  have hIoi_eq (g : ℝ → ℝ≥0∞) (hg_m : Measurable g) :
      ∫⁻ r, g r ∂(expMeasure 1) = ∫⁻ r, ENNReal.ofReal (Real.exp (-r)) * g r ∂μ := by
    have hpdf_eq : exponentialPDF 1 =
        fun x : ℝ ↦ ENNReal.ofReal (if 0 ≤ x then Real.exp (-x) else 0) := by
      ext x; rw [exponentialPDF_eq]; simp
    have hpdf_m : Measurable (exponentialPDF 1) := by
      rw [hpdf_eq]
      exact ENNReal.continuous_ofReal.measurable.comp (Measurable.ite measurableSet_Ici
        (Real.continuous_exp.comp continuous_neg).measurable measurable_const)
    rw [expMeasure_eq_withDensity_restrict_Ioi,
      lintegral_withDensity_eq_lintegral_mul₀ hpdf_m.aemeasurable hg_m.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [Pi.mul_apply, hpdf_eq]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr.le h)]
  have htonelli : ∫⁻ p : ℝ × ℝ, K p ∂(μ.prod μ) =
      ∫⁻ u, ENNReal.ofReal (Real.exp (-u)) * φ u ∂μ := by
    rw [lintegral_prod_symm _ hK_m.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hfun : (fun r : ℝ ↦ K (r, u)) =
        fun r ↦ (Set.Ici u).indicator (fun q ↦ ENNReal.ofReal (Real.exp (-q))) r * φ u := by
      ext r; simp only [K, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ici]; split_ifs <;> ring
    rw [hfun, lintegral_mul_const' _ _ eNorm_ne_top, lintegral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_left.mpr (Set.Ici_subset_Ioi.mpr hu)]
    have hdens : ∫⁻ r in Set.Ici u, ENNReal.ofReal (Real.exp (-r)) ∂volume =
        expMeasure 1 (Set.Ici u) := by
      rw [expMeasure_eq_withDensity_restrict_Ioi, withDensity_apply _ measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici,
        Set.inter_eq_left.mpr (Set.Ici_subset_Ioi.mpr hu)]
      exact setLIntegral_congr_fun measurableSet_Ici fun s hs ↦ by
        simp [exponentialPDF_eq, (Set.Ici_subset_Ioi.mpr hu hs).le]
    have hdiff : Set.Ici u \ {u} = Set.Ioi u := by
      ext s; simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
      exact ⟨fun h ↦ lt_of_le_of_ne h.1 (Ne.symm h.2), fun h ↦ ⟨h.le, h.ne'⟩⟩
    have heq : expMeasure 1 (Set.Ici u) = expMeasure 1 (Set.Ioi u) := by
      rw [← hdiff, measure_sdiff (Set.singleton_subset_iff.mpr le_rfl)
        (measurableSet_singleton u).nullMeasurableSet (by simp)]; simp
    rw [hdens, heq, measure_Ioi_expMeasure one_pos u, one_mul,
      ite_eq_left_iff.mpr (fun h ↦ absurd hu.le h), mul_comm]
  have hLHS_m : Measurable fun r : ℝ ↦ ‖f (x₀ + r • Δ) - f x₀‖ₑ :=
    ((hf_diff.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      continuous_const).measurable.eNorm
  rw [hIoi_eq _ hLHS_m, hIoi_eq _ hφ_m, ← htonelli, lintegral_prod _ hK_m.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr_pos : 0 < r)
  have hftc : f (x₀ + r • Δ) - f x₀ = ∫ u in Set.Ioc 0 r, ⟪gradient f (x₀ + u • Δ), Δ⟫_ℝ :=
    (hf_line.ray_apply x₀ Δ r).trans (ray_intervalIntegral_rescale hr_pos)
  have hK_eq : (∫⁻ u, K (r, u) ∂μ) = ENNReal.ofReal (Real.exp (-r)) *
      ∫⁻ u in Set.Ioc 0 r, φ u ∂volume := by
    have hfun : (fun u : ℝ ↦ K (r, u)) =
        fun u ↦ ENNReal.ofReal (Real.exp (-r)) * (Set.Iic r).indicator φ u := by
      ext u; simp only [K, Set.indicator, Set.mem_ofPred_eq, Set.mem_Iic]; split_ifs <;> ring
    rw [hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.Iic_inter_Ioi]
  rw [hK_eq]
  exact mul_le_mul_right (hftc ▸ eNorm_integral_le_lintegral_eNorm _) _

/-- **Exponential random scaling step identity (`arxiv.tex:1390-1393`)**:
from `IsWellBehaved f`, `HasCoordGradHistBound P g L`, `HasLaw (s t) (expMeasure 1) P`,
`IndepFun (fun ω ↦ (x t.1 ω, δ t.1 ω)) (s t) P`, `‖δ t.1 ω‖_∞ ≤ DInf`, `δ t.1` `𝒢 t`-measurable,
and `P[g t · i | 𝒢 t] =ᵐ[P] gradient f (x (t.1 + 1) ·) i`, both `f (x (t.1 + 1)) - f (x t.1)`
and `⟪g t, δ t.1⟫` are `P`-integrable and have equal expectations. -/
theorem nonconvex_exp_step_identity {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d T : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_wb : IsWellBehaved f) {DInf : ℝ}
    {g : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ} (hL : HasCoordGradHistBound P g L)
    (δ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (s : Fin T → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hx_step : ∀ (t : Fin T) (ω : Ω), x (t.1 + 1) ω = x t.1 ω + s t ω • δ t.1 ω)
    (hδ_bd : ∀ (t : Fin T) (ω : Ω), Convex.lpNorm ⊤ (δ t.1 ω) ≤ DInf)
    (hδ_m : ∀ t : Fin T, AEStronglyMeasurable (fun ω ↦ δ t.1 ω) P)
    (hx_m : ∀ t : Fin T, AEStronglyMeasurable (fun ω ↦ x t.1 ω) P)
    (hs_law : ∀ t : Fin T, HasLaw (s t) (expMeasure 1) P)
    (hs_indep : ∀ t : Fin T, IndepFun (fun ω ↦ (x t.1 ω, δ t.1 ω)) (s t) P)
    (𝒢 : Fin T → MeasurableSpace Ω) (h𝒢_le : ∀ t, 𝒢 t ≤ mΩ)
    (hδ_adapt : ∀ t : Fin T, AEStronglyMeasurable[𝒢 t] (fun ω ↦ δ t.1 ω) P)
    (hg_cond : ∀ (t : Fin T) (i : Fin d),
      P[fun ω ↦ g t ω i | 𝒢 t] =ᵐ[P] fun ω ↦ gradient f (x (t.1 + 1) ω) i)
    (t : Fin T) :
    Integrable (fun ω ↦ f (x (t.1 + 1) ω) - f (x t.1 ω)) P ∧
      Integrable (fun ω ↦ ⟪g t ω, δ t.1 ω⟫_ℝ) P ∧
      ∫ ω, (f (x (t.1 + 1) ω) - f (x t.1 ω)) ∂P = ∫ ω, ⟪g t ω, δ t.1 ω⟫_ℝ ∂P := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  obtain ⟨hf_diff, hf_line⟩ := isWellBehaved_iff.1 hf_wb
  have hgrad_coord : ∀ i : Fin d, Integrable (fun ω ↦ gradient f (x (t.1 + 1) ω) i) P :=
    fun i ↦ integrable_condExp.congr (hg_cond t i)
  have hgrad_int : Integrable (fun ω ↦ gradient f (x (t.1 + 1) ω)) P :=
    (integrable_piLp_iff (q := 2)).2 hgrad_coord
  have hgrad_inner_int := integrable_inner_bounded hgrad_int (hδ_m t) (hδ_bd t)
  have hg_inner_int := integrable_inner_bounded (hL.integrable t) (hδ_m t) (hδ_bd t)
  let Z : Ω → RVec d × RVec d := fun ω ↦ (x t.1 ω, δ t.1 ω)
  have hZ_m : AEMeasurable Z P := ((hx_m t).prodMk (hδ_m t)).aemeasurable
  let μZ : Measure (RVec d × RVec d) := Measure.map Z P
  have hIsProbZ : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff hZ_m).2 inferInstance
  have hmap : Measure.map (fun ω ↦ (Z ω, s t ω)) P = μZ.prod (expMeasure 1) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ_m (hs_law t).aemeasurable).mp (hs_indep t) ▸
      (hs_law t).map_eq ▸ rfl
  let Φ : (RVec d × RVec d) × ℝ → ℝ := fun p ↦ ⟪gradient f (p.1.1 + p.2 • p.1.2), p.1.2⟫_ℝ
  let Ψ : (RVec d × RVec d) × ℝ → ℝ := fun p ↦ f (p.1.1 + p.2 • p.1.2) - f p.1.1
  have hΦ_m : Measurable Φ := continuous_inner.measurable.comp
    (((measurable_gradient_of_differentiable hf_diff).comp (measurable_fst.fst.add
      (measurable_snd.smul measurable_fst.snd))).prodMk measurable_fst.snd)
  have hΨ_m : Measurable Ψ := ((hf_diff.continuous.comp
    (continuous_fst.fst.add (continuous_snd.smul continuous_fst.snd))).sub
    (hf_diff.continuous.comp continuous_fst.fst)).measurable
  have hΦ_eq : (fun ω ↦ Φ (Z ω, s t ω)) = fun ω ↦ ⟪gradient f (x (t.1 + 1) ω), δ t.1 ω⟫_ℝ :=
    funext fun ω ↦ by simp [Φ, Z, hx_step t ω]
  have hΨ_eq : (fun ω ↦ Ψ (Z ω, s t ω)) = fun ω ↦ f (x (t.1 + 1) ω) - f (x t.1 ω) :=
    funext fun ω ↦ by simp [Ψ, Z, hx_step t ω]
  have hΦ_prod_int : Integrable Φ (μZ.prod (expMeasure 1)) := by
    rw [← hmap]
    refine (integrable_map_measure hΦ_m.aestronglyMeasurable
      (hZ_m.prodMk (hs_law t).aemeasurable)).mpr ?_
    change Integrable (fun ω ↦ Φ (Z ω, s t ω)) P
    rwa [hΦ_eq]
  have hΨ_prod_int : Integrable Ψ (μZ.prod (expMeasure 1)) := by
    refine ⟨hΨ_m.aestronglyMeasurable, ?_⟩
    change ∫⁻ p, ‖Ψ p‖ₑ ∂(μZ.prod (expMeasure 1)) < ⊤
    rw [lintegral_prod _ hΨ_m.eNorm.aemeasurable]
    have hle : (∫⁻ z : RVec d × RVec d, ∫⁻ r : ℝ, ‖Ψ (z, r)‖ₑ ∂(expMeasure 1) ∂μZ) ≤
        ∫⁻ z : RVec d × RVec d, ∫⁻ r : ℝ, ‖Φ (z, r)‖ₑ ∂(expMeasure 1) ∂μZ :=
      lintegral_mono fun z ↦ lintegral_sub_expMeasure_le_lintegral_inner hf_wb z.1 z.2
    refine hle.trans_lt ?_
    rw [← lintegral_prod _ hΦ_m.eNorm.aemeasurable]
    exact hΦ_prod_int.hasFiniteIntegral
  have hf_sub_int : Integrable (fun ω ↦ f (x (t.1 + 1) ω) - f (x t.1 ω)) P := by
    rw [← hΨ_eq]
    exact (integrable_map_measure hΨ_m.aestronglyMeasurable
      (hZ_m.prodMk (hs_law t).aemeasurable)).1 (hmap ▸ hΨ_prod_int)
  have hdiff_eq : ∫ ω, (f (x (t.1 + 1) ω) - f (x t.1 ω)) ∂P =
      ∫ ω, ⟪gradient f (x (t.1 + 1) ω), δ t.1 ω⟫_ℝ ∂P := by
    rw [← hΨ_eq, ← hΦ_eq,
      ← integral_map (hZ_m.prodMk (hs_law t).aemeasurable) hΨ_m.aestronglyMeasurable,
      ← integral_map (hZ_m.prodMk (hs_law t).aemeasurable) hΦ_m.aestronglyMeasurable,
      hmap, integral_prod _ hΨ_prod_int, integral_prod _ hΦ_prod_int]
    refine integral_congr_ae (hΦ_prod_int.prod_right_ae.mono fun z hz ↦ ?_)
    simpa only [inv_one, one_mul] using
      hf_line.integral_sub_expMeasure_eq one_pos (x := z.1) (Δ := z.2) hz
  have hcond_eq : ∫ ω, ⟪gradient f (x (t.1 + 1) ω), δ t.1 ω⟫_ℝ ∂P =
      ∫ ω, ⟪g t ω, δ t.1 ω⟫_ℝ ∂P := by
    have hcoord (i : Fin d) :
        Integrable (fun ω ↦ δ t.1 ω i * gradient f (x (t.1 + 1) ω) i) P ∧
        Integrable (fun ω ↦ δ t.1 ω i * g t ω i) P ∧
        ∫ ω, δ t.1 ω i * gradient f (x (t.1 + 1) ω) i ∂P =
          ∫ ω, δ t.1 ω i * g t ω i ∂P := by
      have hgi : Integrable (fun ω ↦ g t ω i) P :=
        (integrable_piLp_iff (q := 2)).1 (hL.integrable t) i
      have hδi : AEStronglyMeasurable[𝒢 t] (fun ω ↦ δ t.1 ω i) P :=
        (PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable (hδ_adapt t)
      have hbd : ∀ᵐ ω ∂P, ‖δ t.1 ω i‖ ≤ DInf := ae_of_all P fun ω ↦
        (Real.norm_eq_abs _).trans_le
          ((Convex.abs_apply_le_lpNorm ENNReal.zero_lt_top _ i).trans (hδ_bd t ω))
      have hp_g := hgi.bdd_mul (hδi.mono (h𝒢_le t)) hbd
      refine ⟨(hgrad_coord i).bdd_mul (hδi.mono (h𝒢_le t)) hbd, hp_g, ?_⟩
      rw [← integral_condExp (f := fun ω ↦ δ t.1 ω i * g t ω i) (h𝒢_le t)]
      refine Eq.symm (integral_congr_ae ?_)
      filter_upwards [condExp_mul_of_aestronglyMeasurable_left hδi hp_g hgi, hg_cond t i]
        with ω h1 h2
      have h1' : P[fun ω ↦ δ t.1 ω i * g t ω i | 𝒢 t] ω =
          δ t.1 ω i * P[fun ω ↦ g t ω i | 𝒢 t] ω := h1
      rw [h1', h2]
    have hsplit (v : Ω → RVec d) :
        (fun ω ↦ ⟪v ω, δ t.1 ω⟫_ℝ) = fun ω ↦ ∑ i : Fin d, δ t.1 ω i * v ω i :=
      funext fun ω ↦ (PiLp.inner_apply _ _).trans <| Finset.sum_congr rfl fun i _ ↦
        (Real.inner_apply _ _).trans (mul_comm _ _)
    rw [hsplit (fun ω ↦ gradient f (x (t.1 + 1) ω)), hsplit (g t),
      integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).1,
      integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).2.1]
    exact Finset.sum_congr rfl fun i _ ↦ (hcoord i).2.2
  exact ⟨hf_sub_int, hg_inner_int, hdiff_eq.trans hcond_eq⟩

end RandomScalingStep

/-! ### General non-convex block-restarted convergence bound (`arxiv.tex:1395-1435`) -/

section NonconvexGeneralBound

private def signVec {d : ℕ} (v : RVec d) : RVec d :=
  WithLp.toLp 2 fun i ↦ Real.sign (v i)

private lemma signVec_apply {d : ℕ} (v : RVec d) (i : Fin d) :
    signVec v i = Real.sign (v i) := rfl

private lemma measurable_signVec {d : ℕ} : Measurable (signVec (d := d)) := by
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)
  exact (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)).comp (measurable_piLp_eval i)

private lemma neg_smul_signVec_mem_boxBall {d : ℕ} {DInf : ℝ} (hD : 0 ≤ DInf) (v : RVec d) :
    -(DInf : ℝ) • signVec v ∈ boxBall DInf := by
  refine mem_boxBall_iff.2 fun i ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, signVec_apply, abs_mul, abs_neg, abs_of_nonneg hD]
  exact mul_le_of_le_one_right hD <| by
    rcases Real.sign_apply_eq (v i) with h | h | h <;> norm_num [h]

private lemma lpNorm_top_neg_smul_signVec_le {d : ℕ} {DInf : ℝ} (hD : 0 ≤ DInf) (v : RVec d) :
    Convex.lpNorm ⊤ (-(DInf : ℝ) • signVec v) ≤ DInf :=
  (lpNorm_top_le_iff hD).2 fun i ↦ (mem_boxBall_iff.1 (neg_smul_signVec_mem_boxBall hD v)) i

private lemma inner_neg_smul_signVec {d : ℕ} (DInf : ℝ) (v : RVec d) :
    ⟪v, -(DInf : ℝ) • signVec v⟫_ℝ = -DInf * Convex.lpNorm 1 v := by
  rw [inner_smul_right, PiLp.inner_apply, Convex.lpNorm_one_eq, neg_mul, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.inner_apply, signVec_apply, ← neg_mul]
  rcases lt_trichotomy (v i) 0 with h | h | h <;>
    simp [Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos, h]

private def blockIndexEquiv (K N : ℕ) : Fin K × Fin N ≃ Fin (K * N) where
  toFun p := ⟨p.1.1 * N + p.2.1, (Nat.add_lt_add_left p.2.2 _).trans_le
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right N p.1.2)⟩
  invFun t := have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ absurd t.2 (by simp [h])
    (⟨t.1 / N, Nat.div_lt_of_lt_mul (mul_comm K N ▸ t.2)⟩, ⟨t.1 % N, Nat.mod_lt t.1 hN⟩)
  left_inv p := by
    have hN : 0 < N := Nat.zero_lt_of_lt p.2.2
    ext <;> simp [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt p.2.2,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2]
  right_inv t := Fin.ext (by simp [Nat.mul_comm (t.1 / N) N, Nat.div_add_mod])

private lemma sum_fin_mul_eq {M : Type*} [AddCommMonoid M] (K N : ℕ) (F : Fin (K * N) → M) :
    ∑ t : Fin (K * N), F t =
      ∑ k : Fin K, ∑ j : Fin N, F (blockIndexEquiv K N (k, j)) := by
  rw [Fintype.sum_equiv (blockIndexEquiv K N).symm F (fun p ↦ F (blockIndexEquiv K N p))
    (fun t ↦ by simp), Fintype.sum_prod_type]

private lemma integrable_finset_sum_measure {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {s : Finset ι} {μ : ι → Measure α} {g : α → E}
    (hg : ∀ j ∈ s, Integrable g (μ j)) : Integrable g (∑ j ∈ s, μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.sum_insert has]; exact (hg a (Finset.mem_insert_self a s)).add_measure
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_measure {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι} {μ : ι → Measure α}
    {g : α → E} (hg : ∀ j ∈ s, Integrable g (μ j)) :
    ∫ z, g z ∂(∑ j ∈ s, μ j) = ∑ j ∈ s, ∫ z, g z ∂(μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, integral_add_measure
        (hg a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

private lemma lpStationarityMeasure_le_empirical {d N : ℕ} (hN : 1 ≤ N)
    {f : RVec d → ℝ} (hf_diff : Differentiable ℝ f) {δ_stat : ℝ} (hδ : 0 ≤ δ_stat)
    (y : Fin N → RVec d) :
    let xbar : RVec d := (N : ℝ)⁻¹ • ∑ j : Fin N, y j
    lpStationarityMeasure f 1 ⊤ δ_stat xbar ≤
      Convex.lpNorm 1 ((N : ℝ)⁻¹ • ∑ j : Fin N, gradient f (y j)) +
        δ_stat * ((N : ℝ)⁻¹ * ∑ j : Fin N, Convex.lpNorm ⊤ (y j - xbar) ^ 2) := by
  intro xbar
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Q : Measure (RVec d) := (N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac (y j)
  have hprob : IsProbabilityMeasure Q :=
    ⟨by simp [Q, ENNReal.inv_mul_cancel hN0 (ENNReal.natCast_ne_top N)]⟩
  have htoReal : ((N : ℝ≥0∞)⁻¹).toReal = (N : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hint {E : Type} [NormedAddCommGroup E] (φ : RVec d → E) : Integrable φ Q :=
    (integrable_finset_sum_measure fun _ _ ↦ integrable_dirac eNorm_lt_top).smul_measure
      (ENNReal.inv_ne_top.mpr hN0)
  have havg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (φ : RVec d → E) : ∫ z, φ z ∂Q = (N : ℝ)⁻¹ • ∑ j : Fin N, φ (y j) := by
    rw [show Q = (N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac (y j) from rfl, integral_smul_measure,
      integral_finset_sum_measure (fun _ _ ↦ integrable_dirac eNorm_lt_top), htoReal]
    simp_rw [integral_dirac]
  have hfeas : IsFeasibleLpStationary f ⊤ xbar Q := isFeasibleLpStationary_iff.2
    ⟨hprob, hint id, havg id, ae_of_all Q fun z ↦ hf_diff z, hint (gradient f),
      hint (fun z ↦ Convex.lpNorm ⊤ (z - xbar) ^ 2)⟩
  exact (lpStationarityMeasure_le_of_feasible hδ hfeas).trans_eq
    (by rw [havg (gradient f), havg (fun z ↦ Convex.lpNorm ⊤ (z - xbar) ^ 2), smul_eq_mul])

private lemma nonconvexIterTraj_sub_eq_sum {d T : ℕ} (x₀ : RVec d)
    (δ : ℕ → RVec d) (s : Fin T → ℝ) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    nonconvexIterTraj x₀ δ (padSeq s) n₂ - nonconvexIterTraj x₀ δ (padSeq s) n₁ =
      ∑ m ∈ Finset.Ico n₁ n₂, padSeq s m • δ m := by
  induction n₂, hle using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, nonconvexIterTraj_succ, add_sub_right_comm, ih]

private lemma lpNorm_top_iter_diff_sq_le {d K N : ℕ} (x₀ : RVec d) (δ : ℕ → RVec d) {DInf : ℝ}
    (hδ_bd : ∀ t : Fin (K * N), Convex.lpNorm ⊤ (δ t.1) ≤ DInf) (s : Fin (K * N) → ℝ)
    {n₁ n₂ : ℕ} (hn₁ : n₁ ≤ K * N) (hn₂ : n₂ ≤ K * N) :
    Convex.lpNorm ⊤ (nonconvexIterTraj x₀ δ (padSeq s) n₁ -
        nonconvexIterTraj x₀ δ (padSeq s) n₂) ^ 2 ≤
      ((max n₁ n₂ - min n₁ n₂ : ℕ) : ℝ) * DInf ^ 2 *
        ∑ m ∈ Finset.Ico (min n₁ n₂) (max n₁ n₂),
          (if hm : m < K * N then s ⟨m, hm⟩ ^ 2 else 0) := by
  let x := nonconvexIterTraj x₀ δ (padSeq s)
  have hord {a b : ℕ} (hab : a ≤ b) (hb : b ≤ K * N) :
      Convex.lpNorm ⊤ (x a - x b) ^ 2 ≤ ((b - a : ℕ) : ℝ) * DInf ^ 2 *
        ∑ m ∈ Finset.Ico a b, (if hm : m < K * N then s ⟨m, hm⟩ ^ 2 else 0) := by
    rw [show x a - x b = -(x b - x a) by abel, Convex.lpNorm_neg,
      nonconvexIterTraj_sub_eq_sum x₀ δ s hab]
    have htri (S : Finset ℕ) (hS : ∀ m ∈ S, m < K * N) :
        Convex.lpNorm ⊤ (∑ m ∈ S, padSeq s m • δ m) ≤ ∑ m ∈ S, DInf * |padSeq s m| := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert m S hm ih =>
          rw [Finset.sum_insert hm, Finset.sum_insert hm]
          have h1 : Convex.lpNorm ⊤ (padSeq s m • δ m) ≤ DInf * |padSeq s m| := by
            rw [Convex.lpNorm_smul le_top]
            exact (mul_le_mul_of_nonneg_left (hδ_bd ⟨m, hS m (Finset.mem_insert_self m S)⟩)
              (abs_nonneg _)).trans_eq (mul_comm _ _)
          exact (Convex.lpNorm_add_le le_top _ _).trans
            (add_le_add h1 (ih fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)))
    have hsq := pow_le_pow_left₀ (Convex.lpNorm_nonneg ⊤ _)
      (htri (Finset.Ico a b) fun m hm ↦ lt_of_lt_of_le (Finset.mem_Ico.1 hm).2 hb) 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ico a b) (f := fun m ↦ DInf * |padSeq s m|)
    rw [Nat.card_Ico] at hcs
    have hcongr : ∑ m ∈ Finset.Ico a b, (DInf * |padSeq s m|) ^ 2 =
        DInf ^ 2 * ∑ m ∈ Finset.Ico a b, (if hm : m < K * N then s ⟨m, hm⟩ ^ 2 else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < K * N := lt_of_lt_of_le (Finset.mem_Ico.1 hm).2 hb
      rw [mul_pow, sq_abs, padSeq_of_lt _ hm_lt]; split_ifs; rfl
    exact hsq.trans (hcs.trans_eq (by rw [hcongr]; ring))
  rcases le_total n₁ n₂ with h | h
  · simpa [min_eq_left h, max_eq_right h] using hord h hn₂
  · rw [min_eq_right h, max_eq_left h, show x n₁ - x n₂ = -(x n₂ - x n₁) by abel,
      Convex.lpNorm_neg]
    exact hord h hn₁

private lemma block_idx_le {K N : ℕ} (k : Fin K) (j : Fin N) : k.1 * N + j.1 + 1 ≤ K * N :=
  (Nat.add_le_add_left j.2 _).trans (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right N k.2)

private lemma block_diameter_sq_bound {d K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 1 ≤ N) (x₀ : RVec d)
    {δ : ℕ → Ω → RVec d} {DInf : ℝ}
    (hδ_bd : ∀ (t : Fin (K * N)) (ω : Ω), Convex.lpNorm ⊤ (δ t.1 ω) ≤ DInf)
    (hδ_m : ∀ t : ℕ, AEStronglyMeasurable (δ t) P)
    {s : Fin (K * N) → Ω → ℝ} (hs_law : ∀ t : Fin (K * N), HasLaw (s t) (expMeasure 1) P)
    (k : Fin K) :
    let x := fun t ω ↦ nonconvexIterTraj x₀ (fun r ↦ δ r ω) (padSeq fun r ↦ s r ω) t
    let xbar := fun ω ↦ nonconvexBlockAvg (fun r ↦ x r ω) N k.1
    (∀ j : Fin N, Integrable (fun ω ↦ Convex.lpNorm ⊤ (x (k.1 * N + j.1 + 1) ω - xbar ω) ^ 2) P) ∧
      ∫ ω, ((N : ℝ)⁻¹ * ∑ j : Fin N, Convex.lpNorm ⊤ (x (k.1 * N + j.1 + 1) ω - xbar ω) ^ 2) ∂P ≤
        2 * (N : ℝ) ^ 2 * DInf ^ 2 := by
  intro x xbar
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hx_m : ∀ t : ℕ, AEStronglyMeasurable (x t) P :=
    aestronglyMeasurable_nonconvexIterTraj x₀ hδ_m
      fun t ↦ (hs_law t).aemeasurable.aestronglyMeasurable
  have hxbar_m : AEStronglyMeasurable xbar P := (Finset.aestronglyMeasurable_fun_sum Finset.univ
    fun j _ ↦ hx_m (k.1 * N + j.1 + 1)).const_smul (N : ℝ)⁻¹
  have hs_sq_int (t : Fin (K * N)) : Integrable (fun ω ↦ (s t ω) ^ 2) P :=
    (hs_law t).integrable_comp (integrable_pow_expMeasure one_pos 2)
  have hs_sq_val (t : Fin (K * N)) : ∫ ω, (s t ω) ^ 2 ∂P = 2 := by
    change ∫ ω, ((fun r : ℝ ↦ r ^ 2) ∘ s t) ω ∂P = 2
    rw [(hs_law t).integral_comp (integrable_pow_expMeasure one_pos 2).aestronglyMeasurable,
      integral_sq_expMeasure one_pos]; norm_num
  have hpair_int (j₁ j₂ : Fin N) : Integrable (fun ω ↦
      Convex.lpNorm ⊤ (x (k.1 * N + j₁.1 + 1) ω - x (k.1 * N + j₂.1 + 1) ω) ^ 2) P := by
    refine ((integrable_finsetSum Finset.univ fun m _ ↦ hs_sq_int m).const_mul
      ((N : ℝ) * DInf ^ 2)).mono' (((continuous_pow 2).comp (continuous_lpNorm ⊤)
      ).comp_aestronglyMeasurable ((hx_m _).sub (hx_m _))) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hbd := lpNorm_top_iter_diff_sq_le x₀ (fun r ↦ δ r ω) (fun t ↦ hδ_bd t ω)
      (fun r ↦ s r ω) (block_idx_le k j₁) (block_idx_le k j₂)
    have hsub : Finset.Ico (min (k.1 * N + j₁.1 + 1) (k.1 * N + j₂.1 + 1))
        (max (k.1 * N + j₁.1 + 1) (k.1 * N + j₂.1 + 1)) ⊆ Finset.range (K * N) := fun m hm ↦
      Finset.mem_range.2 <| lt_of_lt_of_le (Finset.mem_Ico.1 hm).2
        (max_le (block_idx_le k j₁) (block_idx_le k j₂))
    have hsum_le : ∑ m ∈ Finset.Ico (min (k.1 * N + j₁.1 + 1) (k.1 * N + j₂.1 + 1))
        (max (k.1 * N + j₁.1 + 1) (k.1 * N + j₂.1 + 1)),
          (if hm : m < K * N then s ⟨m, hm⟩ ω ^ 2 else 0) ≤ ∑ m : Fin (K * N), s m ω ^ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
        split_ifs <;> positivity).trans_eq ?_
      rw [← Fin.sum_univ_eq_sum_range (fun m ↦ if hm : m < K * N then s ⟨m, hm⟩ ω ^ 2 else 0)
        (K * N)]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [t.2]
    exact hbd.trans (mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
      (sq_nonneg _)) hsum_le (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
      (by positivity))
  have hpair_exp (j₁ j₂ : Fin N) :
      ∫ ω, Convex.lpNorm ⊤ (x (k.1 * N + j₁.1 + 1) ω - x (k.1 * N + j₂.1 + 1) ω) ^ 2 ∂P ≤
        2 * (N : ℝ) ^ 2 * DInf ^ 2 := by
    let n₁ := k.1 * N + j₁.1 + 1; let n₂ := k.1 * N + j₂.1 + 1
    let gsq (m : ℕ) (ω : Ω) : ℝ := if hm : m < K * N then s ⟨m, hm⟩ ω ^ 2 else 0
    have hgsq_int (m : ℕ) : Integrable (gsq m) P := by
      by_cases hm : m < K * N <;> [simpa [gsq, hm] using hs_sq_int ⟨m, hm⟩; simp [gsq, hm]]
    have hint_sum : ∫ ω, ∑ m ∈ Finset.Ico (min n₁ n₂) (max n₁ n₂), gsq m ω ∂P =
        2 * ((max n₁ n₂ - min n₁ n₂ : ℕ) : ℝ) := by
      rw [integral_finsetSum _ fun m _ ↦ hgsq_int m]
      have hterm : ∀ m ∈ Finset.Ico (min n₁ n₂) (max n₁ n₂), ∫ ω, gsq m ω ∂P = 2 := fun m hm ↦ by
        have hm_lt : m < K * N := lt_of_lt_of_le (Finset.mem_Ico.1 hm).2
          (max_le (block_idx_le k j₁) (block_idx_le k j₂))
        simpa [gsq, hm_lt] using hs_sq_val ⟨m, hm_lt⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
    refine (integral_mono (hpair_int j₁ j₂)
      ((integrable_finsetSum _ fun m _ ↦ hgsq_int m).const_mul _) fun ω ↦
      lpNorm_top_iter_diff_sq_le x₀ (fun r ↦ δ r ω) (fun t ↦ hδ_bd t ω)
        (fun r ↦ s r ω) (block_idx_le k j₁) (block_idx_le k j₂)).trans ?_
    rw [integral_const_mul, hint_sum]
    have hlenR : ((max n₁ n₂ - min n₁ n₂ : ℕ) : ℝ) ≤ N :=
      Nat.cast_le.mpr (by dsimp [n₁, n₂]; omega)
    calc ((max n₁ n₂ - min n₁ n₂ : ℕ) : ℝ) * DInf ^ 2 * (2 * ((max n₁ n₂ - min n₁ n₂ : ℕ) : ℝ))
        ≤ (N : ℝ) * DInf ^ 2 * (2 * (N : ℝ)) := by gcongr
      _ = 2 * (N : ℝ) ^ 2 * DInf ^ 2 := by ring
  have hj_le_avg (j : Fin N) (ω : Ω) :
      Convex.lpNorm ⊤ (x (k.1 * N + j.1 + 1) ω - xbar ω) ^ 2 ≤ (N : ℝ)⁻¹ * ∑ j' : Fin N,
        Convex.lpNorm ⊤ (x (k.1 * N + j.1 + 1) ω - x (k.1 * N + j'.1 + 1) ω) ^ 2 := by
    have hvec : x (k.1 * N + j.1 + 1) ω - xbar ω =
        (N : ℝ)⁻¹ • ∑ j' : Fin N, (x (k.1 * N + j.1 + 1) ω - x (k.1 * N + j'.1 + 1) ω) := by
      dsimp only [xbar]; rw [nonconvexBlockAvg_def, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hN_pos.ne', one_smul]
    have htri (S : Finset (Fin N)) (φ : Fin N → RVec d) :
        Convex.lpNorm ⊤ (∑ r ∈ S, φ r) ≤ ∑ r ∈ S, Convex.lpNorm ⊤ (φ r) := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (Convex.lpNorm_add_le le_top _ _).trans (add_le_add le_rfl ih)
    have hnorm : Convex.lpNorm ⊤ (x (k.1 * N + j.1 + 1) ω - xbar ω) ≤ (N : ℝ)⁻¹ *
        ∑ j' : Fin N, Convex.lpNorm ⊤ (x (k.1 * N + j.1 + 1) ω - x (k.1 * N + j'.1 + 1) ω) := by
      rw [hvec, Convex.lpNorm_smul le_top, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      exact mul_le_mul_of_nonneg_left (htri Finset.univ _) (inv_nonneg.mpr hN_pos.le)
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun j' ↦ Convex.lpNorm ⊤ (x (k.1 * N + j.1 + 1) ω - x (k.1 * N + j'.1 + 1) ω))
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    calc Convex.lpNorm ⊤ (x (k.1 * N + j.1 + 1) ω - xbar ω) ^ 2
        ≤ (N : ℝ)⁻¹ ^ 2 * (∑ j' : Fin N,
            Convex.lpNorm ⊤ (x (k.1 * N + j.1 + 1) ω - x (k.1 * N + j'.1 + 1) ω)) ^ 2 := by
            simpa [mul_pow] using pow_le_pow_left₀ (Convex.lpNorm_nonneg ⊤ _) hnorm 2
      _ ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ∑ j' : Fin N,
            Convex.lpNorm ⊤ (x (k.1 * N + j.1 + 1) ω - x (k.1 * N + j'.1 + 1) ω) ^ 2) := by gcongr
      _ = (N : ℝ)⁻¹ * ∑ j' : Fin N,
            Convex.lpNorm ⊤ (x (k.1 * N + j.1 + 1) ω - x (k.1 * N + j'.1 + 1) ω) ^ 2 := by
            field_simp [hN_pos.ne']
  have hj_int (j : Fin N) :
      Integrable (fun ω ↦ Convex.lpNorm ⊤ (x (k.1 * N + j.1 + 1) ω - xbar ω) ^ 2) P :=
    ((integrable_finsetSum Finset.univ fun j' _ ↦ hpair_int j j').const_mul _).mono'
      (((continuous_pow 2).comp (continuous_lpNorm ⊤)).comp_aestronglyMeasurable
        ((hx_m _).sub hxbar_m))
      (ae_of_all P fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hj_le_avg j ω))
  refine ⟨hj_int, ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hj_int j]
  have havg_term (j : Fin N) : ∫ ω, Convex.lpNorm ⊤ (x (k.1 * N + j.1 + 1) ω - xbar ω) ^ 2 ∂P ≤
      2 * (N : ℝ) ^ 2 * DInf ^ 2 := by
    refine (integral_mono (hj_int j) ((integrable_finsetSum Finset.univ fun j' _ ↦
      hpair_int j j').const_mul (N : ℝ)⁻¹) (hj_le_avg j)).trans ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j' _ ↦ hpair_int j j']
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j' _ ↦ hpair_exp j j')
      (inv_nonneg.mpr hN_pos.le)).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, hN_pos.ne']
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ havg_term j)
    (inv_nonneg.mpr hN_pos.le)).trans_eq ?_
  simp [Finset.sum_const, nsmul_eq_mul, hN_pos.ne']

private lemma block_grad_inner_bound {d K N : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {DInf : ℝ} (hD : 0 < DInf) {f : RVec d → ℝ} (hf_diff : Differentiable ℝ f)
    {g : Fin (K * N) → Ω → RVec d} {L : Fin d → ℝ} (hL : HasCoordGradHistBound P g L)
    (x : ℕ → Ω → RVec d) (𝒢 : Fin (K * N) → MeasurableSpace Ω)
    (h𝒢_le : ∀ t, 𝒢 t ≤ mΩ) (h𝒢_mono : Monotone 𝒢)
    (hg_adapt : ∀ s t : Fin (K * N), s < t → AEStronglyMeasurable[𝒢 t] (g s) P)
    (hx_adapt : ∀ t : Fin (K * N), AEStronglyMeasurable[𝒢 t] (fun ω ↦ x (t.1 + 1) ω) P)
    (hg_cond : ∀ (t : Fin (K * N)) (i : Fin d),
      P[fun ω ↦ g t ω i | 𝒢 t] =ᵐ[P] fun ω ↦ gradient f (x (t.1 + 1) ω) i)
    (k : Fin K) :
    Integrable (fun ω ↦ Convex.lpNorm 1 ((N : ℝ)⁻¹ • ∑ j : Fin N,
      gradient f (x (k.1 * N + j.1 + 1) ω))) P ∧
    Integrable (fun ω ↦ ∑ j : Fin N, ⟪g (blockIndexEquiv K N (k, j)) ω,
      -(DInf : ℝ) • signVec (∑ j' : Fin N, gradient f (x (k.1 * N + j'.1 + 1) ω))⟫_ℝ) P ∧
    ∫ ω, ∑ j : Fin N, ⟪g (blockIndexEquiv K N (k, j)) ω,
      -(DInf : ℝ) • signVec (∑ j' : Fin N, gradient f (x (k.1 * N + j'.1 + 1) ω))⟫_ℝ ∂P ≤
      -DInf * ∫ ω, Convex.lpNorm 1 (∑ j : Fin N, gradient f (x (k.1 * N + j.1 + 1) ω)) ∂P +
        DInf * Real.sqrt N * ∑ i : Fin d, L i := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hgrad_coord_info (t : Fin (K * N)) (i : Fin d) :
      Integrable (fun ω ↦ gradient f (x (t.1 + 1) ω) i) P ∧
      Integrable (fun ω ↦ (gradient f (x (t.1 + 1) ω) i - g t ω i) ^ 2) P ∧
      ∫ ω, (gradient f (x (t.1 + 1) ω) i - g t ω i) ^ 2 ∂P ≤ (L i) ^ 2 := by
    have hgi_m :=
      (PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable (hL.aestronglyMeasurable t)
    have hgi_sq := hL.integrable_coord_sq t i
    obtain ⟨h1, _, h3, h4⟩ := integrable_condExp_sq_and_sub_sq_le (h𝒢_le t) hgi_m hgi_sq
      (hg_cond t i)
    exact ⟨h1, h3, h4.trans ((integral_mono hgi_sq (hL.integrable_coordHistNorm_sq i) fun ω ↦
      sq_le_sq.mpr ((abs_apply_le_coordHistNorm (fun r ↦ g r ω) t i).trans
        (le_abs_self _))).trans (hL.integral_coordHistNorm_sq_le i))⟩
  have hgrad_int (t : Fin (K * N)) : Integrable (fun ω ↦ gradient f (x (t.1 + 1) ω)) P :=
    (integrable_piLp_iff (q := 2)).2 fun i ↦ (hgrad_coord_info t i).1
  let uhat : Ω → RVec d := fun ω ↦ ∑ j : Fin N, gradient f (x (k.1 * N + j.1 + 1) ω)
  let uk : Ω → RVec d := fun ω ↦ -(DInf : ℝ) • signVec (uhat ω)
  have huhat_int : Integrable uhat P :=
    integrable_finsetSum Finset.univ fun j _ ↦ hgrad_int (blockIndexEquiv K N (k, j))
  have hnorm_uhat_int : Integrable (fun ω ↦ Convex.lpNorm 1 (uhat ω)) P :=
    integrable_lpNorm_one_of_integrable huhat_int
  have hnorm_scaled_int : Integrable (fun ω ↦ Convex.lpNorm 1 ((N : ℝ)⁻¹ • uhat ω)) P := by
    rw [show (fun ω ↦ Convex.lpNorm 1 ((N : ℝ)⁻¹ • uhat ω)) =
          fun ω ↦ (N : ℝ)⁻¹ * Convex.lpNorm 1 (uhat ω) from funext fun ω ↦ by
      rw [Convex.lpNorm_smul le_rfl, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]]
    exact hnorm_uhat_int.const_mul _
  have huk_m : AEStronglyMeasurable uk P := (measurable_signVec.comp_aemeasurable
    huhat_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.const_smul (-DInf)
  have huk_bd (ω : Ω) : Convex.lpNorm ⊤ (uk ω) ≤ DInf := lpNorm_top_neg_smul_signVec_le hD.le _
  let eps (j : Fin N) (ω : Ω) : RVec d :=
    gradient f (x (k.1 * N + j.1 + 1) ω) - g (blockIndexEquiv K N (k, j)) ω
  have hadapt (j₁ j₂ : Fin N) (i : Fin d) (hj : j₁ < j₂) :
      AEStronglyMeasurable[𝒢 (blockIndexEquiv K N (k, j₂))] (fun ω ↦ eps j₁ ω i) P := by
    let t₁ := blockIndexEquiv K N (k, j₁); let t₂ := blockIndexEquiv K N (k, j₂)
    have ht₁₂ : t₁ < t₂ := Nat.add_lt_add_left hj _
    exact ((aestronglyMeasurable_sub_condExp_comp
      ((measurable_piLp_eval i).comp (measurable_gradient_of_differentiable hf_diff))
      (hx_adapt t₁)).mono (h𝒢_mono ht₁₂.le)).sub
      ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable (hg_adapt t₁ t₂ ht₁₂))
  have hmart (j : Fin N) (i : Fin d) :
      P[fun ω ↦ eps j ω i | 𝒢 (blockIndexEquiv K N (k, j))] =ᵐ[P] 0 := by
    let t := blockIndexEquiv K N (k, j)
    have hgi : Integrable (fun ω ↦ g t ω i) P :=
      (integrable_piLp_iff (q := 2)).1 (hL.integrable t) i
    have hid := condExp_of_stronglyMeasurable (h𝒢_le t)
      (stronglyMeasurable_condExp (m := 𝒢 t) (μ := P) (f := fun ω ↦ g t ω i))
      (integrable_condExp (m := 𝒢 t) (μ := P) (f := fun ω ↦ g t ω i))
    filter_upwards [condExp_congr_ae (m := 𝒢 t) (μ := P)
      ((hg_cond t i).symm.mono fun ω hω ↦ congrArg (· - g t ω i) hω),
      condExp_sub (integrable_condExp (m := 𝒢 t) (μ := P) (f := fun ω ↦ g t ω i)) hgi (𝒢 t)]
      with ω h1 h2
    change P[fun ω ↦ eps j ω i | 𝒢 t] ω = _ at h1
    change P[fun ω ↦ P[fun ω ↦ g t ω i | 𝒢 t] ω - g t ω i | 𝒢 t] ω =
      P[P[fun ω ↦ g t ω i | 𝒢 t] | 𝒢 t] ω - P[fun ω ↦ g t ω i | 𝒢 t] ω at h2
    rw [h1, h2, hid, sub_self]; rfl
  have hmart_bd := expect_l1Norm_sum_martingale_le_of_condExp
    (fun j ↦ 𝒢 (blockIndexEquiv K N (k, j))) (fun j ↦ h𝒢_le (blockIndexEquiv K N (k, j)))
    eps L hL.nonneg (fun j ↦ (hgrad_int (blockIndexEquiv K N (k, j))).sub
      (hL.integrable (blockIndexEquiv K N (k, j))))
    (fun j i ↦ (hgrad_coord_info (blockIndexEquiv K N (k, j)) i).2.1)
    hadapt hmart (fun j i ↦ (hgrad_coord_info (blockIndexEquiv K N (k, j)) i).2.2)
  have hsum_eps_l1_int : Integrable (fun ω ↦ Convex.lpNorm 1 (∑ j : Fin N, eps j ω)) P :=
    integrable_lpNorm_one_of_integrable (integrable_finsetSum Finset.univ fun j _ ↦
      (hgrad_int (blockIndexEquiv K N (k, j))).sub (hL.integrable (blockIndexEquiv K N (k, j))))
  have hinner_g_int := integrable_inner_bounded
    (integrable_finsetSum Finset.univ fun j _ ↦ hL.integrable (blockIndexEquiv K N (k, j)))
    huk_m huk_bd
  have hrew : (fun ω ↦ ∑ j : Fin N, ⟪g (blockIndexEquiv K N (k, j)) ω, uk ω⟫_ℝ) =
      fun ω ↦ ⟪∑ j : Fin N, g (blockIndexEquiv K N (k, j)) ω, uk ω⟫_ℝ :=
    funext fun ω ↦ (sum_inner _ _ _).symm
  have hpt_inner (ω : Ω) : ⟪∑ j : Fin N, g (blockIndexEquiv K N (k, j)) ω, uk ω⟫_ℝ ≤
      -DInf * Convex.lpNorm 1 (uhat ω) + DInf * Convex.lpNorm 1 (∑ j : Fin N, eps j ω) := by
    have hsplit : ∑ j : Fin N, g (blockIndexEquiv K N (k, j)) ω =
        uhat ω - ∑ j : Fin N, eps j ω := by
      dsimp only [uhat, eps]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by abel
    rw [hsplit, inner_sub_left, inner_neg_smul_signVec]
    have hcs :
        -⟪∑ j : Fin N, eps j ω, uk ω⟫_ℝ ≤ DInf * Convex.lpNorm 1 (∑ j : Fin N, eps j ω) := by
      linarith [(neg_le_abs ⟪∑ j : Fin N, eps j ω, uk ω⟫_ℝ).trans
        (Convex.abs_inner_le_lpNorm_mul (p := 1) (q := ⊤) _ (uk ω)),
        mul_le_mul_of_nonneg_left (huk_bd ω) (Convex.lpNorm_nonneg 1 (∑ j : Fin N, eps j ω))]
    linarith
  refine ⟨hnorm_scaled_int, integrable_finsetSum Finset.univ fun j _ ↦
    integrable_inner_bounded (hL.integrable (blockIndexEquiv K N (k, j))) huk_m huk_bd, ?_⟩
  rw [hrew]
  refine (integral_mono hinner_g_int ((hnorm_uhat_int.const_mul (-DInf)).add
    (hsum_eps_l1_int.const_mul DInf)) hpt_inner).trans ?_
  dsimp only [Pi.add_apply]
  rw [integral_add (hnorm_uhat_int.const_mul (-DInf)) (hsum_eps_l1_int.const_mul DInf),
    integral_const_mul, integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left hmart_bd hD.le]

private lemma block_oco_regret_bound {d K N : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {DInf : ℝ} (hD : 0 < DInf) {Δ₀ : RVec d} (hΔ₀ : Δ₀ ∈ boxBall DInf)
    {g n : Fin (K * N) → Ω → RVec d} {L : Fin d → ℝ} (hL : HasCoordGradHistBound P g L)
    (hn_law : ∀ t : Fin (K * N), HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t : Fin (K * N), IndepFun (fun ω ↦ (g t ω,
      fun r : Fin t ↦ (g ⟨r.1, lt_trans r.2 t.2⟩ ω, n ⟨r.1, lt_trans r.2 t.2⟩ ω))) (n t) P)
    (u : Ω → RVec d) (hu_mem : ∀ ω, u ω ∈ boxBall DInf) (hu_m : AEStronglyMeasurable u P)
    (k : Fin K) :
    Integrable (fun ω ↦ ∑ j : Fin N, ⟪g (blockIndexEquiv K N (k, j)) ω,
      (nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω)
        (padSeq fun m ↦ n m ω) (k.1 * N + j.1)).1 - u ω⟫_ℝ) P ∧
    ∫ ω, ∑ j : Fin N, ⟪g (blockIndexEquiv K N (k, j)) ω,
      (nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω)
        (padSeq fun m ↦ n m ω) (k.1 * N + j.1)).1 - u ω⟫_ℝ ∂P ≤
      (4 + 2 * Real.sqrt 2) * DInf * (∑ i : Fin d, L i) * Real.sqrt N := by
  let δ := fun t ω ↦ (nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω)
    (padSeq fun m ↦ n m ω) t).1
  have hn_m (t : Fin (K * N)) : AEStronglyMeasurable (n t) P :=
    (hn_law t).aemeasurable.aestronglyMeasurable
  have hδ_m (t : ℕ) : AEStronglyMeasurable (δ t) P := continuous_fst.comp_aestronglyMeasurable
    (aestronglyMeasurable_nonconvexDeltaTraj hD.le N Δ₀ hL.aestronglyMeasurable hn_m t)
  have hδ_bd (t : ℕ) (ω : Ω) : Convex.lpNorm ⊤ (δ t ω) ≤ DInf := (lpNorm_top_le_iff hD.le).2
    (mem_boxBall_iff.1 (nonconvexDeltaTraj_mem_boxBall hD.le N hΔ₀ _ _ t))
  have hu_bd (ω : Ω) : Convex.lpNorm ⊤ (u ω) ≤ DInf :=
    (lpNorm_top_le_iff hD.le).2 (mem_boxBall_iff.1 (hu_mem ω))
  let x₁ (ω : Ω) : RVec d :=
    (nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) (k.1 * N)).1
  let G₀ (ω : Ω) : RVec d :=
    (nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) (k.1 * N)).2
  let gk (j : Fin N) (ω : Ω) : RVec d := g (blockIndexEquiv K N (k, j)) ω
  let nk (j : Fin N) (ω : Ω) : RVec d := n (blockIndexEquiv K N (k, j)) ω
  let G_ub (ω : Ω) : RVec d := WithLp.toLp 2 fun i ↦ coordHistNorm (fun m : Fin (K * N) ↦ g m ω) i
  have hmKN {j m : ℕ} (hj : j ≤ N) (hm : m < j) : k.1 * N + m < K * N :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (lt_of_lt_of_le hm hj) _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right N k.2)
  have htraj_prefix (ω : Ω) {j : ℕ} (hj : j ≤ N) :
      onlineStoSignSGDTrajFrom (boxBall DInf) (x₁ ω) (G₀ ω) (padSeq fun s ↦ gk s ω)
        (fun m ↦ Real.sqrt 2 * DInf / Real.sqrt ((m : ℝ) + 1)) (padSeq fun s ↦ nk s ω) j =
      nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) (k.1 * N + j) :=
    (onlineStoSignSGDTrajFrom_eq_of_prefix (boxBall DInf) (x₁ ω) (G₀ ω) _
      (fun m hm ↦ by rw [padSeq_of_lt _ (lt_of_lt_of_le hm hj), padSeq_of_lt _ (hmKN hj hm)]; rfl)
      (fun m hm ↦ by rw [padSeq_of_lt _ (lt_of_lt_of_le hm hj), padSeq_of_lt _ (hmKN hj hm)]; rfl)
      ).trans (nonconvexDeltaTraj_block_eq DInf N Δ₀ _ _ k.1 hj)
  have hG_ub_eq : ∀ ω, Convex.lpNorm 1 (G_ub ω) =
      ∑ i : Fin d, coordHistNorm (fun m : Fin (K * N) ↦ g m ω) i := fun ω ↦
    (Convex.lpNorm_one_eq _).trans (Finset.sum_congr rfl fun i _ ↦
      abs_of_nonneg (coordHistNorm_nonneg _ i))
  have hG_ub_int : Integrable (fun ω ↦ Convex.lpNorm 1 (G_ub ω)) P := by
    simp_rw [hG_ub_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hL.integrable_coordHistNorm i
  have hG_ub_exp : ∫ ω, Convex.lpNorm 1 (G_ub ω) ∂P ≤ ∑ i : Fin d, L i := by
    simp_rw [hG_ub_eq]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hL.integrable_coordHistNorm i]
    exact Finset.sum_le_sum fun i _ ↦ hL.integral_coordHistNorm_le i
  have hnk_indep (j : Fin N) : IndepFun (fun ω ↦ (x₁ ω, G₀ ω, gk j ω, fun r : Fin j ↦
      (gk ⟨r.1, lt_trans r.2 j.2⟩ ω, nk ⟨r.1, lt_trans r.2 j.2⟩ ω))) (nk j) P := by
    let t := blockIndexEquiv K N (k, j)
    let Q := RVec d × (Fin t → RVec d × RVec d)
    let trPre (q : Q) := nonconvexDeltaTraj DInf N Δ₀
      (padSeq (T := t.1) (fun m : Fin t ↦ (q.2 m).1))
      (padSeq (T := t.1) (fun m : Fin t ↦ (q.2 m).2)) (k.1 * N)
    let ψ (q : Q) : RVec d × RVec d × RVec d × (Fin j → RVec d × RVec d) :=
      ((trPre q).1, (trPre q).2, q.1,
        fun r : Fin j ↦ q.2 ⟨k.1 * N + r.1, Nat.add_lt_add_left r.2 _⟩)
    have hX : IsConvexDomain (boxBall (d := d) DInf) (2 * DInf) := by
      simpa using isConvexDomain_boxBall (d := d) (mul_nonneg zero_le_two hD.le)
    have htrPre_m : Measurable trPre := by
      simp_rw [trPre, nonconvexDeltaTraj_def, onlineStoSignSGDTraj_def]
      exact (measurable_onlineStoSignSGDTrajFrom_fin (T := t.1) hX
        (nonconvexEta N DInf) (k.1 * N)).comp (measurable_const.prodMk (measurable_const.prodMk
          ((measurable_pi_iff.mpr fun m ↦ measurable_fst.comp
            ((measurable_pi_apply m).comp measurable_snd)).prodMk
          (measurable_pi_iff.mpr fun m ↦ measurable_snd.comp
            ((measurable_pi_apply m).comp measurable_snd)))))
    have hψ_m : Measurable ψ :=
      (measurable_fst.comp htrPre_m).prodMk ((measurable_snd.comp htrPre_m).prodMk
        (measurable_fst.prodMk (measurable_pi_iff.mpr fun r : Fin j ↦
          (measurable_pi_apply (⟨k.1 * N + r.1, Nat.add_lt_add_left r.2 _⟩ : Fin t)).comp
            measurable_snd)))
    have hψ_eq : ψ ∘ (fun ω ↦ (g t ω,
        fun r : Fin t ↦ (g ⟨r.1, lt_trans r.2 t.2⟩ ω, n ⟨r.1, lt_trans r.2 t.2⟩ ω))) =
        fun ω ↦ (x₁ ω, G₀ ω, gk j ω,
          fun r : Fin j ↦ (gk ⟨r.1, lt_trans r.2 j.2⟩ ω, nk ⟨r.1, lt_trans r.2 j.2⟩ ω)) := by
      funext ω
      have heq : trPre (g t ω, fun r : Fin t ↦
          (g ⟨r.1, lt_trans r.2 t.2⟩ ω, n ⟨r.1, lt_trans r.2 t.2⟩ ω)) =
          nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω)
            (k.1 * N) := by
        simp only [trPre, nonconvexDeltaTraj_def, onlineStoSignSGDTraj_def]
        refine onlineStoSignSGDTrajFrom_eq_of_prefix (boxBall DInf) Δ₀ 0 _ (fun m hm ↦ ?_)
          (fun m hm ↦ ?_)
        · have hmt : m < t.1 := lt_of_lt_of_le hm (Nat.le_add_right _ _)
          rw [padSeq_of_lt _ hmt, padSeq_of_lt _ (lt_trans hmt t.2)]
        · have hmt : m < t.1 := lt_of_lt_of_le hm (Nat.le_add_right _ _)
          rw [padSeq_of_lt _ hmt, padSeq_of_lt _ (lt_trans hmt t.2)]
      dsimp only [Function.comp_apply, ψ, x₁, G₀]; rw [heq]; rfl
    exact hψ_eq ▸ (hn_indep t).comp hψ_m measurable_id
  have hoco := oco_block_expected_regret_bound hD.le
    (fun ω ↦ nonconvexDeltaTraj_mem_boxBall hD.le N hΔ₀ _ _ (k.1 * N))
    (continuous_fst.comp_aestronglyMeasurable
      (aestronglyMeasurable_nonconvexDeltaTraj hD.le N Δ₀ hL.aestronglyMeasurable hn_m (k.1 * N)))
    (continuous_snd.comp_aestronglyMeasurable
      (aestronglyMeasurable_nonconvexDeltaTraj hD.le N Δ₀ hL.aestronglyMeasurable hn_m (k.1 * N)))
    (fun j ↦ hL.aestronglyMeasurable (blockIndexEquiv K N (k, j)))
    (fun ω i ↦ by
      rw [htraj_prefix ω le_rfl]
      have hk_le : k.1 * N + N ≤ K * N := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right N k.2
      simpa [G_ub, padSeq_fin] using nonconvexDeltaTraj_G_le_coordHistNorm DInf N Δ₀
        (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) hk_le i)
    hG_ub_int hG_ub_exp (fun j ↦ hn_law (blockIndexEquiv K N (k, j))) hnk_indep
  have hreg_int : Integrable (fun ω ↦ ∑ j : Fin N, ⟪gk j ω, δ (k.1 * N + j.1) ω - u ω⟫_ℝ) P :=
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_inner_bounded (hL.integrable (blockIndexEquiv K N (k, j)))
        ((hδ_m (k.1 * N + j.1)).sub hu_m) (C := 2 * DInf) fun ω ↦ by
          have h1 := Convex.lpNorm_add_le le_top (δ (k.1 * N + j.1) ω) (-u ω)
          rw [← sub_eq_add_neg, Convex.lpNorm_neg] at h1
          linarith [hδ_bd (k.1 * N + j.1) ω, hu_bd ω]
  refine ⟨hreg_int, (integral_mono hreg_int hoco.1 fun ω ↦ ?_).trans hoco.2⟩
  have hcongr : ∑ j : Fin N, ⟪gk j ω, δ (k.1 * N + j.1) ω - u ω⟫_ℝ =
      ∑ j : Fin N, ⟪gk j ω, (onlineStoSignSGDTrajFrom (boxBall DInf) (x₁ ω) (G₀ ω)
        (padSeq fun s ↦ gk s ω) (fun m ↦ Real.sqrt 2 * DInf / Real.sqrt ((m : ℝ) + 1))
        (padSeq fun s ↦ nk s ω) j.1).1 - u ω⟫_ℝ :=
    Finset.sum_congr rfl fun j _ ↦ by rw [htraj_prefix ω j.2.le]
  rw [hcongr]
  exact le_csSup ((isCompact_boxBall DInf).image (continuous_finsetSum Finset.univ fun j _ ↦
    continuous_inner.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))
    ).bddAbove ⟨u ω, hu_mem ω, rfl⟩

private lemma avg_U_exists_stationary_le {d K : ℕ} (hK : 1 ≤ K) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : RVec d → ℝ} {δ_stat B : ℝ}
    {xbar : Fin K → Ω → RVec d} {U : Fin K → Ω → ℝ}
    (hU_le : ∀ k ω, lpStationarityMeasure f 1 ⊤ δ_stat (xbar k ω) ≤ U k ω)
    (hU_int : ∀ k, Integrable (U k) P) (hU_avg : (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, U k ω ∂P ≤ B) :
    ∃ (ω : Ω) (k : Fin K), IsLpStationaryPoint f 1 ⊤ δ_stat B (xbar k ω) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  let G : Ω → ℝ := fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, U k ω
  have hG_int : Integrable G P :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hU_int k).const_mul _
  have hG_exp : ∫ ω, G ω ∂P ≤ B := by
    dsimp only [G]; rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hU_int k]
    exact hU_avg
  have hex_ω : ∃ ω : Ω, G ω ≤ B := by
    by_contra h; push Not at h
    have hdiff_pos (ω : Ω) : 0 < G ω - B := sub_pos.mpr (h ω)
    have hpos_int : 0 < ∫ ω, (G ω - B) ∂P := by
      rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (hdiff_pos ω).le)
        (hG_int.sub (integrable_const B))]
      simp [show Function.support (fun ω ↦ G ω - B) = Set.univ from
        Set.eq_univ_iff_forall.2 fun ω ↦ (hdiff_pos ω).ne']
    rw [integral_sub hG_int (integrable_const B), integral_const, probReal_univ, one_smul]
      at hpos_int
    linarith
  obtain ⟨ω, hω⟩ := hex_ω
  have hsum_le : ∑ k : Fin K, U k ω ≤ (K : ℝ) * B := by
    calc ∑ k : Fin K, U k ω = (K : ℝ) * G ω := by dsimp [G]; field_simp [hK_pos.ne']
      _ ≤ (K : ℝ) * B := mul_le_mul_of_nonneg_left hω hK_pos.le
  by_contra hk; push Not at hk
  have hk' : ∀ k : Fin K, B < lpStationarityMeasure f 1 ⊤ δ_stat (xbar k ω) := fun k ↦ by
    simpa [isLpStationaryPoint_iff] using hk ω k
  have hsum_lt := Finset.sum_lt_sum_of_nonempty (⟨⟨0, Nat.zero_lt_of_lt (Nat.succ_le_iff.1 hK)⟩,
    Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin K)).Nonempty)
    fun k _ ↦ (hk' k).trans_le (hU_le k ω)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt; linarith

/-- **General non-convex block-restarted bound (`arxiv.tex:1395-1435`)**:
under `IsWellBehaved f`, `BddBelow (Set.range f)`, `f x₀ - sInf (Set.range f) ≤ Δf`,
`HasCoordGradHistBound P g L`, `Exp(1)` scalings `s_t`, `Unif([-1,1]^d)` signs `n_t`,
and filtered unbiased gradients `P[g_t | 𝒢_t] = ∇f(x_{t+1})`, Algorithm 2 achieves
the expected `(δ, ·)`-`ℓ_{1,∞}`-stationarity bound across its empirical surrogate `U_k`,
its `ENNReal` `lintegral`, existence of a stationary iterate average, and the conditional
Bochner expectation when `lpStationarityMeasure` is integrable. -/
theorem nonconvex_bound_general {d K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {DInf : ℝ} (hD : 0 < DInf) {Δ₀ : EuclideanSpace ℝ (Fin d)} (hΔ₀ : Δ₀ ∈ boxBall DInf)
    (x₀ : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_wb : IsWellBehaved f) (hf_bdd : BddBelow (Set.range f))
    {Δf : ℝ} (hf_gap : f x₀ - sInf (Set.range f) ≤ Δf)
    {g n : Fin (K * N) → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L) {s : Fin (K * N) → Ω → ℝ}
    (hs_law : ∀ t : Fin (K * N), HasLaw (s t) (expMeasure 1) P)
    (hs_indep : ∀ t : Fin (K * N), IndepFun (fun ω ↦
      (nonconvexIterTraj x₀ (fun r ↦ (nonconvexDeltaTraj DInf N Δ₀
        (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) r).1) (padSeq fun m ↦ s m ω) t.1,
        (nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) t.1).1))
      (s t) P)
    (𝒢 : Fin (K * N) → MeasurableSpace Ω) (h𝒢_le : ∀ t, 𝒢 t ≤ mΩ) (h𝒢_mono : Monotone 𝒢)
    (hg_adapt : ∀ s t : Fin (K * N), s < t → AEStronglyMeasurable[𝒢 t] (g s) P)
    (hx_adapt : ∀ t : Fin (K * N), AEStronglyMeasurable[𝒢 t] (fun ω ↦
      nonconvexIterTraj x₀ (fun r ↦ (nonconvexDeltaTraj DInf N Δ₀
        (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) r).1)
        (padSeq fun m ↦ s m ω) (t.1 + 1)) P)
    (hδ_adapt : ∀ t : Fin (K * N), AEStronglyMeasurable[𝒢 t] (fun ω ↦
      (nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) t.1).1) P)
    (hg_cond : ∀ (t : Fin (K * N)) (i : Fin d), P[fun ω ↦ g t ω i | 𝒢 t] =ᵐ[P] fun ω ↦
      gradient f (nonconvexIterTraj x₀ (fun r ↦ (nonconvexDeltaTraj DInf N Δ₀
        (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) r).1)
        (padSeq fun m ↦ s m ω) (t.1 + 1)) i)
    (hn_law : ∀ t : Fin (K * N), HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t : Fin (K * N), IndepFun (fun ω ↦ (g t ω,
      fun r : Fin t ↦ (g ⟨r.1, lt_trans r.2 t.2⟩ ω, n ⟨r.1, lt_trans r.2 t.2⟩ ω))) (n t) P)
    {δ_stat : ℝ} (hδ_stat : 0 ≤ δ_stat) :
    let δ : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
      (nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) t).1
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
      nonconvexIterTraj x₀ (fun r ↦ δ r ω) (padSeq fun m ↦ s m ω) t
    let xbar : Fin K → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦
      nonconvexBlockAvg (fun r ↦ x r ω) N k.1
    let U : Fin K → Ω → ℝ := fun k ω ↦
      Convex.lpNorm 1 ((N : ℝ)⁻¹ • ∑ j : Fin N, gradient f (x (k.1 * N + j.1 + 1) ω)) +
        δ_stat * ((N : ℝ)⁻¹ * ∑ j : Fin N,
          Convex.lpNorm ⊤ (x (k.1 * N + j.1 + 1) ω - xbar k ω) ^ 2)
    let B : ℝ := Δf / (DInf * K * N) +
      (5 + 2 * Real.sqrt 2) * (∑ i : Fin d, L i) / Real.sqrt N +
      2 * δ_stat * (N : ℝ) ^ 2 * DInf ^ 2
    (∀ (k : Fin K) (ω : Ω), lpStationarityMeasure f 1 ⊤ δ_stat (xbar k ω) ≤ U k ω) ∧
      (∀ k : Fin K, Integrable (U k) P) ∧
      ((K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, U k ω ∂P ≤ B) ∧
      ((K : ℝ≥0∞)⁻¹ * ∑ k : Fin K,
        ∫⁻ ω, ENNReal.ofReal (lpStationarityMeasure f 1 ⊤ δ_stat (xbar k ω)) ∂P ≤
          ENNReal.ofReal B) ∧
      (∃ (ω : Ω) (k : Fin K), IsLpStationaryPoint f 1 ⊤ δ_stat B (xbar k ω)) ∧
      ((∀ k : Fin K, Integrable (fun ω ↦ lpStationarityMeasure f 1 ⊤ δ_stat (xbar k ω)) P) →
        (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, lpStationarityMeasure f 1 ⊤ δ_stat (xbar k ω) ∂P ≤ B) := by
  intro δ x xbar U B
  obtain ⟨hf_diff, _⟩ := isWellBehaved_iff.1 hf_wb
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hn_m (t : Fin (K * N)) : AEStronglyMeasurable (n t) P :=
    (hn_law t).aemeasurable.aestronglyMeasurable
  have hδ_m (t : ℕ) : AEStronglyMeasurable (δ t) P := continuous_fst.comp_aestronglyMeasurable
    (aestronglyMeasurable_nonconvexDeltaTraj hD.le N Δ₀ hL.aestronglyMeasurable hn_m t)
  have hx_m (t : ℕ) : AEStronglyMeasurable (x t) P :=
    aestronglyMeasurable_nonconvexIterTraj x₀ hδ_m
      (fun t ↦ (hs_law t).aemeasurable.aestronglyMeasurable) t
  have hδ_bd (t : ℕ) (ω : Ω) : Convex.lpNorm ⊤ (δ t ω) ≤ DInf := (lpNorm_top_le_iff hD.le).2
    (mem_boxBall_iff.1 (nonconvexDeltaTraj_mem_boxBall hD.le N hΔ₀ _ _ t))
  have hx_step (t : Fin (K * N)) (ω : Ω) : x (t.1 + 1) ω = x t.1 ω + s t ω • δ t.1 ω := by
    simp [x, nonconvexIterTraj_succ]
  have hstep_id := fun t : Fin (K * N) ↦ nonconvex_exp_step_identity hf_wb hL δ s x hx_step
    (fun t ω ↦ hδ_bd t.1 ω) (fun t ↦ hδ_m t.1) (fun t ↦ hx_m t.1) hs_law hs_indep
    𝒢 h𝒢_le hδ_adapt hg_cond t
  have htel_gap : -Δf ≤ ∫ ω, ∑ t : Fin (K * N), ⟪g t ω, δ t.1 ω⟫_ℝ ∂P := by
    have hpt_bd (ω : Ω) : -Δf ≤ ∑ t : Fin (K * N), (f (x (t.1 + 1) ω) - f (x t.1 ω)) := by
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ f (x (m + 1) ω) - f (x m ω)),
        Finset.sum_range_sub (fun m ↦ f (x m ω))]
      have hinf : sInf (Set.range f) ≤ f (x (K * N) ω) := csInf_le hf_bdd ⟨x (K * N) ω, rfl⟩
      simp only [x, nonconvexIterTraj_zero] at hinf ⊢; linarith
    have hint_diff := integrable_finsetSum Finset.univ fun t _ ↦ (hstep_id t).1
    have h1 := (by simpa using integral_mono (integrable_const (-Δf)) hint_diff hpt_bd :
      -Δf ≤ ∫ ω, ∑ t : Fin (K * N), (f (x (t.1 + 1) ω) - f (x t.1 ω)) ∂P)
    rwa [integral_finsetSum Finset.univ fun t _ ↦ (hstep_id t).1,
      Finset.sum_congr rfl fun t _ ↦ (hstep_id t).2.2,
      ← integral_finsetSum Finset.univ fun t _ ↦ (hstep_id t).2.1] at h1
  have hblock_grad (k : Fin K) := block_grad_inner_bound hN hD hf_diff hL x 𝒢 h𝒢_le h𝒢_mono
    hg_adapt hx_adapt hg_cond k
  have hgrad_m (k : Fin K) : AEStronglyMeasurable
      (fun ω ↦ -(DInf : ℝ) • signVec (∑ j' : Fin N, gradient f (x (k.1 * N + j'.1 + 1) ω))) P :=
    (measurable_signVec.comp_aemeasurable ((Finset.aestronglyMeasurable_fun_sum Finset.univ
      fun j' _ ↦ ((measurable_gradient_of_differentiable hf_diff).comp_aemeasurable
        (hx_m _).aemeasurable).aestronglyMeasurable).aemeasurable)).aestronglyMeasurable
      |>.const_smul (-DInf)
  have hblock_regret (k : Fin K) := block_oco_regret_bound hD hΔ₀ hL hn_law hn_indep
    (fun ω ↦ -(DInf : ℝ) • signVec (∑ j' : Fin N, gradient f (x (k.1 * N + j'.1 + 1) ω)))
    (fun ω ↦ neg_smul_signVec_mem_boxBall hD.le _) (hgrad_m k) k
  have hcomb_avg : (K : ℝ)⁻¹ * ∑ k : Fin K,
      ∫ ω, Convex.lpNorm 1 ((N : ℝ)⁻¹ • ∑ j : Fin N, gradient f (x (k.1 * N + j.1 + 1) ω)) ∂P ≤
      Δf / (DInf * K * N) + (5 + 2 * Real.sqrt 2) * (∑ i : Fin d, L i) / Real.sqrt N := by
    have hfn_eq : (fun ω ↦ ∑ t : Fin (K * N), ⟪g t ω, δ t.1 ω⟫_ℝ) = fun ω ↦
        (∑ k : Fin K, ∑ j : Fin N, ⟪g (blockIndexEquiv K N (k, j)) ω,
          -(DInf : ℝ) • signVec (∑ j' : Fin N, gradient f (x (k.1 * N + j'.1 + 1) ω))⟫_ℝ) +
        (∑ k : Fin K, ∑ j : Fin N, ⟪g (blockIndexEquiv K N (k, j)) ω, δ (k.1 * N + j.1) ω -
          (-(DInf : ℝ) • signVec (∑ j' : Fin N, gradient f (x (k.1 * N + j'.1 + 1) ω)))⟫_ℝ) := by
      ext ω; rw [sum_fin_mul_eq K N (fun t ↦ ⟪g t ω, δ t.1 ω⟫_ℝ), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← inner_add_right, add_sub_cancel]; rfl
    rw [hfn_eq, integral_add (integrable_finsetSum Finset.univ fun k _ ↦ (hblock_grad k).2.1)
      (integrable_finsetSum Finset.univ fun k _ ↦ (hblock_regret k).1),
      integral_finsetSum Finset.univ fun k _ ↦ (hblock_grad k).2.1,
      integral_finsetSum Finset.univ fun k _ ↦ (hblock_regret k).1] at htel_gap
    have hmain_ineq := htel_gap.trans (add_le_add
      (Finset.sum_le_sum fun k _ ↦ (hblock_grad k).2.2)
      (Finset.sum_le_sum fun k _ ↦ (hblock_regret k).2))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum] at hmain_ineq
    have hnorm_scaled (k : Fin K) :
        ∫ ω, Convex.lpNorm 1 ((N : ℝ)⁻¹ • ∑ j : Fin N, gradient f (x (k.1 * N + j.1 + 1) ω)) ∂P =
          (N : ℝ)⁻¹ * ∫ ω, Convex.lpNorm 1
            (∑ j : Fin N, gradient f (x (k.1 * N + j.1 + 1) ω)) ∂P := by
      rw [show (fun ω ↦ Convex.lpNorm 1 ((N : ℝ)⁻¹ • ∑ j : Fin N,
          gradient f (x (k.1 * N + j.1 + 1) ω))) = fun ω ↦ (N : ℝ)⁻¹ * Convex.lpNorm 1
          (∑ j : Fin N, gradient f (x (k.1 * N + j.1 + 1) ω)) from funext fun ω ↦ by
            rw [Convex.lpNorm_smul le_rfl, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)],
        integral_const_mul]
    simp_rw [hnorm_scaled, ← Finset.mul_sum]
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    have hS_bd : DInf * ∑ k : Fin K, ∫ ω, Convex.lpNorm 1 (∑ j : Fin N,
        gradient f (x (k.1 * N + j.1 + 1) ω)) ∂P ≤
        Δf + (K : ℝ) * (5 + 2 * Real.sqrt 2) * DInf * (∑ i : Fin d, L i) * Real.sqrt N := by
      linarith
    calc (K : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ k : Fin K,
            ∫ ω, Convex.lpNorm 1 (∑ j : Fin N, gradient f (x (k.1 * N + j.1 + 1) ω)) ∂P)
        = (DInf * K * N)⁻¹ * (DInf * ∑ k : Fin K,
            ∫ ω, Convex.lpNorm 1 (∑ j : Fin N, gradient f (x (k.1 * N + j.1 + 1) ω)) ∂P) := by
            field_simp [hD.ne', hK_pos.ne', hN_pos.ne']
      _ ≤ (DInf * K * N)⁻¹ * (Δf + (K : ℝ) * (5 + 2 * Real.sqrt 2) *
            DInf * (∑ i : Fin d, L i) * Real.sqrt N) := by gcongr
      _ = Δf / (DInf * K * N) + (5 + 2 * Real.sqrt 2) * (∑ i : Fin d, L i) / Real.sqrt N := by
            field_simp [hD.ne', hK_pos.ne', hN_pos.ne', hsqrt_pos.ne']
            ring_nf; rw [Real.sq_sqrt hN_pos.le]; ring
  have hdiam (k : Fin K) :=
    block_diameter_sq_bound hN x₀ (fun t ω ↦ hδ_bd t.1 ω) hδ_m hs_law k
  have hU_le (k : Fin K) (ω : Ω) : lpStationarityMeasure f 1 ⊤ δ_stat (xbar k ω) ≤ U k ω :=
    lpStationarityMeasure_le_empirical hN hf_diff hδ_stat (fun j ↦ x (k.1 * N + j.1 + 1) ω)
  have hU_int (k : Fin K) : Integrable (U k) P := (hblock_grad k).1.add
    (((integrable_finsetSum Finset.univ fun j _ ↦ (hdiam k).1 j).const_mul _).const_mul _)
  have hU_avg : (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, U k ω ∂P ≤ B := by
    have hU_k_le (k : Fin K) : ∫ ω, U k ω ∂P ≤
        ∫ ω, Convex.lpNorm 1 ((N : ℝ)⁻¹ • ∑ j : Fin N, gradient f (x (k.1 * N + j.1 + 1) ω)) ∂P +
          2 * δ_stat * (N : ℝ) ^ 2 * DInf ^ 2 := by
      have hsq_int : Integrable (fun ω ↦ δ_stat * ((N : ℝ)⁻¹ *
          ∑ j : Fin N, Convex.lpNorm ⊤ (x (k.1 * N + j.1 + 1) ω - xbar k ω) ^ 2)) P :=
        ((integrable_finsetSum Finset.univ fun j _ ↦ (hdiam k).1 j).const_mul _).const_mul _
      change ∫ ω, (Convex.lpNorm 1 ((N : ℝ)⁻¹ • ∑ j : Fin N,
            gradient f (x (k.1 * N + j.1 + 1) ω)) + δ_stat * ((N : ℝ)⁻¹ *
              ∑ j : Fin N, Convex.lpNorm ⊤ (x (k.1 * N + j.1 + 1) ω - xbar k ω) ^ 2)) ∂P ≤ _
      rw [integral_add (hblock_grad k).1 hsq_int, integral_const_mul]
      linarith [mul_le_mul_of_nonneg_left (hdiam k).2 hδ_stat]
    calc (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, U k ω ∂P
        ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, (∫ ω, Convex.lpNorm 1 ((N : ℝ)⁻¹ • ∑ j : Fin N,
            gradient f (x (k.1 * N + j.1 + 1) ω)) ∂P + 2 * δ_stat * (N : ℝ) ^ 2 * DInf ^ 2) := by
            gcongr with k _; exact hU_k_le k
      _ = (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, Convex.lpNorm 1 ((N : ℝ)⁻¹ • ∑ j : Fin N,
            gradient f (x (k.1 * N + j.1 + 1) ω)) ∂P + 2 * δ_stat * (N : ℝ) ^ 2 * DInf ^ 2 := by
            simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, hK_pos.ne']
      _ ≤ B := by dsimp only [B]; linarith
  have hlin_bd : (K : ℝ≥0∞)⁻¹ * ∑ k : Fin K,
      ∫⁻ ω, ENNReal.ofReal (lpStationarityMeasure f 1 ⊤ δ_stat (xbar k ω)) ∂P ≤
      ENNReal.ofReal B := by
    have hU_nn (k : Fin K) (ω : Ω) : 0 ≤ U k ω := add_nonneg (Convex.lpNorm_nonneg 1 _)
      (mul_nonneg hδ_stat (mul_nonneg (inv_nonneg.mpr hN_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    have hle_k (k : Fin K) :
        ∫⁻ ω, ENNReal.ofReal (lpStationarityMeasure f 1 ⊤ δ_stat (xbar k ω)) ∂P ≤
          ENNReal.ofReal (∫ ω, U k ω ∂P) :=
      (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hU_le k ω)).trans_eq
        (ofReal_integral_eq_lintegral_ofReal (hU_int k) (ae_of_all P fun ω ↦ hU_nn k ω)).symm
    calc (K : ℝ≥0∞)⁻¹ * ∑ k : Fin K,
            ∫⁻ ω, ENNReal.ofReal (lpStationarityMeasure f 1 ⊤ δ_stat (xbar k ω)) ∂P
        ≤ (K : ℝ≥0∞)⁻¹ * ∑ k : Fin K, ENNReal.ofReal (∫ ω, U k ω ∂P) := by
            gcongr with k _; exact hle_k k
      _ = ENNReal.ofReal ((K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, U k ω ∂P) := by
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr hK_pos.le), ENNReal.ofReal_inv_of_pos hK_pos,
              ENNReal.ofReal_natCast,
              ENNReal.ofReal_sum_of_nonneg fun k _ ↦ integral_nonneg fun ω ↦ hU_nn k ω]
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hU_avg
  exact ⟨hU_le, hU_int, hU_avg, hlin_bd, avg_U_exists_stationary_le hK hU_le hU_int hU_avg,
    fun hstat_int ↦ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
      integral_mono (hstat_int k) (hU_int k) (hU_le k)) (inv_nonneg.mpr hK_pos.le)).trans hU_avg⟩

end NonconvexGeneralBound

/-! ### Main non-convex theorem (`thm:nonconvex-bound`, `arxiv.tex:216-226`) -/

section MainTheorem

private lemma ceil_le_two_mul_of_one_le {x : ℝ} (hx : 1 ≤ x) : (Nat.ceil x : ℝ) ≤ 2 * x :=
  (Nat.ceil_lt_add_one (zero_le_one.trans hx)).le.trans (by linarith)

/-- **Main non-convex convergence rate and complexity bound (`thm:nonconvex-bound`)**:
with `K = ⌈7 √14 Δ_f δ^{1/2} / (2 ε^{3/2})⌉`, `N = ⌈751 ‖L‖₁² / ε²⌉`, and
`D_∞ = √ε / (√(14 δ) N)`, Non-convex StoSignSGD (`alg:nonconvex-stosignsgd`) attains
`(δ, ε)`-`ℓ_{1,∞}`-stationarity in expectation (`U_k`, `ENNReal` `lintegral`, existence, and
conditional Bochner expectation), with total gradient evaluations bounded unconditionally by
`(7 √14 Δ_f δ^{1/2} / (2 ε^{3/2}) + 1) (751 ‖L‖₁² / ε² + 1)` and by
`39340 Δ_f ‖L‖₁² δ^{1/2} ε^{-7/2}` whenever both ceiling arguments are at least `1`. -/
theorem thm_nonconvex_bound {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_wb : IsWellBehaved f) (hf_bdd : BddBelow (Set.range f))
    {x₀ : EuclideanSpace ℝ (Fin d)} {Δf : ℝ} (hΔf : 0 < Δf)
    (hf_gap : f x₀ - sInf (Set.range f) ≤ Δf)
    {L : Fin d → ℝ} (hL_pos : 0 < ∑ i : Fin d, L i)
    {δ_stat eps : ℝ} (hδ_stat : 0 < δ_stat) (heps : 0 < eps) :
    let K : ℕ := Nat.ceil (7 * Real.sqrt 14 * Δf * δ_stat ^ (1 / 2 : ℝ) / (2 * eps ^ (3 / 2 : ℝ)))
    let N : ℕ := Nat.ceil (751 * (∑ i : Fin d, L i) ^ 2 / eps ^ 2)
    let DInf : ℝ := Real.sqrt eps / (Real.sqrt (14 * δ_stat) * (N : ℝ))
    ∀ {Δ₀ : EuclideanSpace ℝ (Fin d)}, Δ₀ ∈ boxBall DInf →
      ∀ {g n : Fin (K * N) → Ω → EuclideanSpace ℝ (Fin d)}, HasCoordGradHistBound P g L →
      ∀ {s : Fin (K * N) → Ω → ℝ},
      (∀ t : Fin (K * N), HasLaw (s t) (expMeasure 1) P) →
      (∀ t : Fin (K * N), IndepFun (fun ω ↦
        (nonconvexIterTraj x₀ (fun r ↦ (nonconvexDeltaTraj DInf N Δ₀
          (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) r).1) (padSeq fun m ↦ s m ω) t.1,
          (nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) t.1).1))
        (s t) P) →
      ∀ (𝒢 : Fin (K * N) → MeasurableSpace Ω), (∀ t, 𝒢 t ≤ mΩ) → Monotone 𝒢 →
      (∀ s t : Fin (K * N), s < t → AEStronglyMeasurable[𝒢 t] (g s) P) →
      (∀ t : Fin (K * N), AEStronglyMeasurable[𝒢 t] (fun ω ↦
        nonconvexIterTraj x₀ (fun r ↦ (nonconvexDeltaTraj DInf N Δ₀
          (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) r).1)
          (padSeq fun m ↦ s m ω) (t.1 + 1)) P) →
      (∀ t : Fin (K * N), AEStronglyMeasurable[𝒢 t] (fun ω ↦
        (nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) t.1).1) P) →
      (∀ (t : Fin (K * N)) (i : Fin d), P[fun ω ↦ g t ω i | 𝒢 t] =ᵐ[P] fun ω ↦
        gradient f (nonconvexIterTraj x₀ (fun r ↦ (nonconvexDeltaTraj DInf N Δ₀
          (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) r).1)
          (padSeq fun m ↦ s m ω) (t.1 + 1)) i) →
      (∀ t : Fin (K * N), HasLaw (n t) (unifCubeMeasure d) P) →
      (∀ t : Fin (K * N), IndepFun (fun ω ↦ (g t ω,
        fun r : Fin t ↦ (g ⟨r.1, lt_trans r.2 t.2⟩ ω, n ⟨r.1, lt_trans r.2 t.2⟩ ω))) (n t) P) →
    let δ : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
      (nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) t).1
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
      nonconvexIterTraj x₀ (fun r ↦ δ r ω) (padSeq fun m ↦ s m ω) t
    let xbar : Fin K → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦
      nonconvexBlockAvg (fun r ↦ x r ω) N k.1
    let U : Fin K → Ω → ℝ := fun k ω ↦
      Convex.lpNorm 1 ((N : ℝ)⁻¹ • ∑ j : Fin N, gradient f (x (k.1 * N + j.1 + 1) ω)) +
        δ_stat * ((N : ℝ)⁻¹ * ∑ j : Fin N,
          Convex.lpNorm ⊤ (x (k.1 * N + j.1 + 1) ω - xbar k ω) ^ 2)
    (∀ (k : Fin K) (ω : Ω), lpStationarityMeasure f 1 ⊤ δ_stat (xbar k ω) ≤ U k ω) ∧
      (∀ k : Fin K, Integrable (U k) P) ∧
      ((K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, U k ω ∂P ≤ eps) ∧
      ((K : ℝ≥0∞)⁻¹ * ∑ k : Fin K,
        ∫⁻ ω, ENNReal.ofReal (lpStationarityMeasure f 1 ⊤ δ_stat (xbar k ω)) ∂P ≤
          ENNReal.ofReal eps) ∧
      (∃ (ω : Ω) (k : Fin K), IsLpStationaryPoint f 1 ⊤ δ_stat eps (xbar k ω)) ∧
      ((∀ k : Fin K, Integrable (fun ω ↦ lpStationarityMeasure f 1 ⊤ δ_stat (xbar k ω)) P) →
        (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, lpStationarityMeasure f 1 ⊤ δ_stat (xbar k ω) ∂P ≤ eps) ∧
      ((K * N : ℝ) ≤ (7 * Real.sqrt 14 * Δf * δ_stat ^ (1 / 2 : ℝ) /
        (2 * eps ^ (3 / 2 : ℝ)) + 1) * (751 * (∑ i : Fin d, L i) ^ 2 / eps ^ 2 + 1)) ∧
      (1 ≤ 7 * Real.sqrt 14 * Δf * δ_stat ^ (1 / 2 : ℝ) / (2 * eps ^ (3 / 2 : ℝ)) →
        1 ≤ 751 * (∑ i : Fin d, L i) ^ 2 / eps ^ 2 →
        (K * N : ℝ) ≤ 39340 * Δf * (∑ i : Fin d, L i) ^ 2 *
          δ_stat ^ (1 / 2 : ℝ) * eps ^ (-7 / 2 : ℝ)) := by
  intro K N DInf Δ₀ hΔ₀ g n hL s hs_law hs_indep 𝒢 h𝒢_le h𝒢_mono hg_adapt hx_adapt hδ_adapt
    hg_cond hn_law hn_indep δ x xbar U
  set aK : ℝ := 7 * Real.sqrt 14 * Δf * δ_stat ^ (1 / 2 : ℝ) / (2 * eps ^ (3 / 2 : ℝ))
  set aN : ℝ := 751 * (∑ i : Fin d, L i) ^ 2 / eps ^ 2
  have haK_pos : 0 < aK := by positivity
  have haN_pos : 0 < aN := by positivity
  have hK : 1 ≤ K := Nat.one_le_ceil_iff.mpr haK_pos
  have hN : 1 ≤ N := Nat.one_le_ceil_iff.mpr haN_pos
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hD : 0 < DInf := by positivity
  rcases nonconvex_bound_general hK hN hD hΔ₀ x₀ hf_wb hf_bdd hf_gap hL hs_law hs_indep
    𝒢 h𝒢_le h𝒢_mono hg_adapt hx_adapt hδ_adapt hg_cond hn_law hn_indep hδ_stat.le with
    ⟨hU_le, hU_int, hU_avg, hlin_bd, hex_stat, hcond_boch⟩
  have hterm1 : Δf / (DInf * K * N) ≤ (2 / 7 : ℝ) * eps := by
    have hrpow_d : δ_stat ^ (1 / 2 : ℝ) = Real.sqrt δ_stat := by rw [← Real.sqrt_eq_rpow]
    have hrpow_e : eps ^ (3 / 2 : ℝ) = eps * Real.sqrt eps := by
      rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add heps, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hD_N : DInf * N = Real.sqrt eps / (Real.sqrt 14 * Real.sqrt δ_stat) := by
      dsimp only [DInf]; rw [Real.sqrt_mul (by norm_num) δ_stat]
      field_simp [hN_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 14)).ne',
        (Real.sqrt_pos.mpr hδ_stat).ne']
    have hDKN : 7 * Δf / (2 * eps) ≤ DInf * K * N := by
      rw [show DInf * K * N = (DInf * N) * K by ring, hD_N]
      have hK' : 7 * Real.sqrt 14 * Δf * Real.sqrt δ_stat / (2 * (eps * Real.sqrt eps)) ≤ K := by
        rw [← hrpow_d, ← hrpow_e]; exact Nat.le_ceil aK
      calc 7 * Δf / (2 * eps)
          = (Real.sqrt eps / (Real.sqrt 14 * Real.sqrt δ_stat)) *
              (7 * Real.sqrt 14 * Δf * Real.sqrt δ_stat / (2 * (eps * Real.sqrt eps))) := by
              field_simp [heps.ne', (Real.sqrt_pos.mpr heps).ne',
                (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 14)).ne',
                (Real.sqrt_pos.mpr hδ_stat).ne']
        _ ≤ (Real.sqrt eps / (Real.sqrt 14 * Real.sqrt δ_stat)) * K := by gcongr
    calc Δf / (DInf * K * N)
        ≤ Δf / (7 * Δf / (2 * eps)) := div_le_div_of_nonneg_left hΔf.le (by positivity) hDKN
      _ = (2 / 7 : ℝ) * eps := by field_simp [hΔf.ne', heps.ne']
  have hterm2 : (5 + 2 * Real.sqrt 2) * (∑ i : Fin d, L i) / Real.sqrt N ≤ (4 / 7 : ℝ) * eps := by
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have hconst : (5 + 2 * Real.sqrt 2) ^ 2 ≤ 64 := by
      have hlt : 5 + 2 * Real.sqrt 2 < 8 := by linarith
      nlinarith [Real.sqrt_nonneg 2]
    have hnum_sq : ((5 + 2 * Real.sqrt 2) * (∑ i : Fin d, L i)) ^ 2 ≤
        ((4 / 7 : ℝ) * eps * Real.sqrt N) ^ 2 := by
      calc ((5 + 2 * Real.sqrt 2) * (∑ i : Fin d, L i)) ^ 2
          = (5 + 2 * Real.sqrt 2) ^ 2 * (∑ i : Fin d, L i) ^ 2 := by ring
        _ ≤ 64 * (∑ i : Fin d, L i) ^ 2 := by gcongr
        _ ≤ ((16 / 49 : ℝ) * 751) * (∑ i : Fin d, L i) ^ 2 := by gcongr; norm_num
        _ = (16 / 49 : ℝ) * eps ^ 2 * aN := by dsimp only [aN]; field_simp [heps.ne']
        _ ≤ (16 / 49 : ℝ) * eps ^ 2 * N := by gcongr; exact Nat.le_ceil aN
        _ = ((4 / 7 : ℝ) * eps * Real.sqrt N) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]; norm_num
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hN_pos)).2 (by
      nlinarith [mul_nonneg (by positivity : 0 ≤ 5 + 2 * Real.sqrt 2) hL_pos.le,
        mul_nonneg (by positivity : 0 ≤ (4 / 7 : ℝ) * eps) (Real.sqrt_nonneg N)])
  have hterm3 : 2 * δ_stat * (N : ℝ) ^ 2 * DInf ^ 2 = (1 / 7 : ℝ) * eps := by
    dsimp only [DInf]; rw [div_pow, mul_pow, Real.sq_sqrt heps.le, Real.sq_sqrt (by positivity)]
    field_simp [hδ_stat.ne', hN_pos.ne']; ring
  have hB_le : Δf / (DInf * K * N) + (5 + 2 * Real.sqrt 2) * (∑ i : Fin d, L i) / Real.sqrt N +
      2 * δ_stat * (N : ℝ) ^ 2 * DInf ^ 2 ≤ eps := by linarith
  have hcomp_uncond : (K * N : ℝ) ≤ (aK + 1) * (aN + 1) := mul_le_mul
    (Nat.ceil_lt_add_one haK_pos.le).le (Nat.ceil_lt_add_one haN_pos.le).le
    (Nat.cast_nonneg N) (by positivity)
  have hcomp_cond : 1 ≤ aK → 1 ≤ aN → (K * N : ℝ) ≤ 39340 * Δf * (∑ i : Fin d, L i) ^ 2 *
      δ_stat ^ (1 / 2 : ℝ) * eps ^ (-7 / 2 : ℝ) := by
    intro haK1 haN1
    have hconst : 10514 * Real.sqrt 14 ≤ 39340 := by
      nlinarith [Real.sqrt_nonneg 14, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)]
    have hrpow_neg : eps ^ (-7 / 2 : ℝ) = (eps ^ (3 / 2 : ℝ) * eps ^ 2)⁻¹ := by
      rw [show (-7 / 2 : ℝ) = -(3 / 2 + (2 : ℕ)) by norm_num, Real.rpow_neg heps.le,
        Real.rpow_add heps, Real.rpow_natCast]
    calc (K * N : ℝ)
        ≤ (2 * aK) * (2 * aN) := mul_le_mul (ceil_le_two_mul_of_one_le haK1)
            (ceil_le_two_mul_of_one_le haN1) (Nat.cast_nonneg N) (by positivity)
      _ = (10514 * Real.sqrt 14) * (Δf * (∑ i : Fin d, L i) ^ 2 * δ_stat ^ (1 / 2 : ℝ) *
            (eps ^ (3 / 2 : ℝ) * eps ^ 2)⁻¹) := by dsimp only [aK, aN]; ring
      _ ≤ 39340 * (Δf * (∑ i : Fin d, L i) ^ 2 * δ_stat ^ (1 / 2 : ℝ) *
            (eps ^ (3 / 2 : ℝ) * eps ^ 2)⁻¹) := by gcongr
      _ = 39340 * Δf * (∑ i : Fin d, L i) ^ 2 * δ_stat ^ (1 / 2 : ℝ) *
            eps ^ (-7 / 2 : ℝ) := by rw [hrpow_neg]; ring
  obtain ⟨ω, k, hk⟩ := hex_stat
  exact ⟨hU_le, hU_int, hU_avg.trans hB_le, hlin_bd.trans (ENNReal.ofReal_le_ofReal hB_le),
    ⟨ω, k, isLpStationaryPoint_iff.2 ((isLpStationaryPoint_iff.1 hk).trans hB_le)⟩,
    fun hstat_int ↦ (hcond_boch hstat_int).trans hB_le, hcomp_uncond, hcomp_cond⟩

end MainTheorem

end Papers.arxiv_2604_15416

end
