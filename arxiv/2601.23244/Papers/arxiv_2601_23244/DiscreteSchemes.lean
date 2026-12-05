module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Laura Zinnel,
   "A Primal-Dual Level Set Method for Computing Geodesic Distances",
   arXiv:2601.23244 (v1), https://arxiv.org/abs/2601.23244.
   Original paper copyright (c) 2026 Hailiang Liu, Laura Zinnel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_23244.PdeConvergence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Truncation Error, Discrete Grönwall Convergence, Finite Differences, and Modified PDHG Schemes

Formalization of Remark 6, Section 3.4 (local truncation error and discrete Grönwall recurrence),
and Section 4 of Liu and Zinnel (`arXiv:2601.23244v1`):
second-order Taylor local truncation error of `pdhgStep` against the high-resolution PDE system,
discrete Grönwall recurrence on finite time horizons $[0, S]$, velocity/acceleration/length
identities for straight-line and quadratic initializations, boundary invariance and second-order
finite-difference consistency of the spatial finite-difference scheme, error-metric
characterizations,
and exact equilibrium fixed-point equivalences for the base PDHG scheme and its two variations.
(See `Papers.arxiv_2601_23244.theorem7_semidiscrete_blowup` in `SemidiscreteBlowup` for the
Case-2 refutation of the unconditional semi-discrete $O(\tau)$ claim of Theorem 7.)

## Main declarations

- `Papers.arxiv_2601_23244.norm_sub_taylor_one_le`,
  `Papers.arxiv_2601_23244.pdhgStep_local_truncation_error`,
  `Papers.arxiv_2601_23244.discrete_gronwall_convergence`: second-order Taylor remainder,
  local truncation error of the semi-discrete PDHG update, and discrete Grönwall recurrence.
- `Papers.arxiv_2601_23244.halfNormSqSubOne`,
  `Papers.arxiv_2601_23244.isLevelSetTubeRegular_halfNormSqSubOne`,
  `Papers.arxiv_2601_23244.isLevelSetTubeRegular_sphereSignedDist`,
  `Papers.arxiv_2601_23244.isLevelSetTubeRegular_oneSubNorm`,
  `Papers.arxiv_2601_23244.sphere_tangential_inner_gradient_sq_lt`: quadratic and signed-distance
  sphere models satisfying Assumption A (Remark 6) and the tangential inner-product witness.
- `Papers.arxiv_2601_23244.lineInitCurve_curveVel`,
  `Papers.arxiv_2601_23244.lineInitCurve_curveAccel`,
  `Papers.arxiv_2601_23244.lineInitCurve_curveLength`,
  `Papers.arxiv_2601_23244.randomQuadInitCurve_curveVel`,
  `Papers.arxiv_2601_23244.randomQuadInitCurve_curveAccel`: kinematics and arc length of the
  straight-line and perturbed quadratic initial curves.
- `Papers.arxiv_2601_23244.discretePdhgIter_zero_endpoint`,
  `Papers.arxiv_2601_23244.discretePdhgIter_last_endpoint`,
  `Papers.arxiv_2601_23244.discreteSecondDiff_tendsto_curveAccel`,
  `Papers.arxiv_2601_23244.geodesicAbsError_eq_zero_iff`,
  `Papers.arxiv_2601_23244.discreteSurfaceError_eq_zero_of_mem_levelSet`: endpoint invariance,
  second-order centered difference consistency, and error-metric zero characterizations.
- `Papers.arxiv_2601_23244.fixedPoint_pdhgStep_iff_isPdhgEquilibrium`,
  `Papers.arxiv_2601_23244.fixedPoint_pdhgVar1Step_iff_isPdhgEquilibrium`,
  `Papers.arxiv_2601_23244.fixedPoint_pdhgVar2Step_iff_isPdhgEquilibrium`: exact fixed-point
  equivalence with `IsPdhgEquilibrium` for the base PDHG scheme and its two variants.

## Source correspondence

- Remark 6 (`ll. 664–684`):
  `Papers.arxiv_2601_23244.halfNormSqSubOne`,
  `Papers.arxiv_2601_23244.isLevelSetTubeRegular_halfNormSqSubOne`,
  `Papers.arxiv_2601_23244.isLevelSetTubeRegular_sphereSignedDist`,
  `Papers.arxiv_2601_23244.isLevelSetTubeRegular_oneSubNorm`,
  `Papers.arxiv_2601_23244.sphere_tangential_inner_gradient_sq_lt`.
- Section 3.4 (`ll. 687–706`, truncation & Grönwall components of `\label{thm7}`):
  `Papers.arxiv_2601_23244.norm_sub_taylor_one_le`,
  `Papers.arxiv_2601_23244.pdhgStep_local_truncation_error`,
  `Papers.arxiv_2601_23244.discrete_gronwall_convergence`.
- Section 4.1 (`ll. 715–734`):
  `Papers.arxiv_2601_23244.lineInitCurve_curveVel`,
  `Papers.arxiv_2601_23244.lineInitCurve_curveAccel`,
  `Papers.arxiv_2601_23244.lineInitCurve_curveLength`,
  `Papers.arxiv_2601_23244.randomQuadInitCurve_curveVel`,
  `Papers.arxiv_2601_23244.randomQuadInitCurve_curveAccel`.
- Section 4.2 and `\label{eqs:Discrete_scheme}` (`ll. 736–754`):
  `Papers.arxiv_2601_23244.discretePdhgIter_zero_endpoint`,
  `Papers.arxiv_2601_23244.discretePdhgIter_last_endpoint`,
  `Papers.arxiv_2601_23244.discreteSecondDiff_tendsto_curveAccel`,
  `Papers.arxiv_2601_23244.geodesicAbsError_eq_zero_iff`,
  `Papers.arxiv_2601_23244.discreteSurfaceError_eq_zero_of_mem_levelSet`.
- Section 4.5, and `\label{eqs:PDHG_var2}` (`ll. 857–916`):
  `Papers.arxiv_2601_23244.fixedPoint_pdhgStep_iff_isPdhgEquilibrium`,
  `Papers.arxiv_2601_23244.fixedPoint_pdhgVar1Step_iff_isPdhgEquilibrium`,
  `Papers.arxiv_2601_23244.fixedPoint_pdhgVar2Step_iff_isPdhgEquilibrium`.
-/

@[expose] public section

namespace Papers.arxiv_2601_23244

open EuclideanGeometry Filter MeasureTheory Set
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 3.4: Second-order truncation error and discrete Grönwall convergence (Theorem 7) -/

/-- Second-order Taylor remainder bound for a globally $C^2$ curve $f \colon \mathbb{R} \to E$:
if $\|\ddot{f}(u)\| \le M_2$ for all $u \in [s, s + \tau]$ ($\tau \ge 0$), then
$\|f(s + \tau) - (f(s) + \tau\dot{f}(s))\| \le \frac{1}{2} M_2 \tau^2$. -/
theorem norm_sub_taylor_one_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {f : ℝ → E} {s τ M₂ : ℝ} (hτ : 0 ≤ τ) (hf : ContDiff ℝ 2 f)
    (hbdd : ∀ u ∈ Set.Icc s (s + τ), ‖deriv (deriv f) u‖ ≤ M₂) :
    ‖f (s + τ) - (f s + τ • deriv f s)‖ ≤ (1 / 2 : ℝ) * M₂ * τ ^ 2 := by
  have hf1 : ContDiff ℝ 1 (deriv f) :=
    ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff).comp
      (hf.fderiv_right (m := 1) (by norm_num))
  have hdiff_f : ∀ u : ℝ, DifferentiableAt ℝ f u := fun u ↦
    hf.contDiffAt.differentiableAt (by norm_num)
  have hdiff_df : ∀ u : ℝ, DifferentiableAt ℝ (deriv f) u := fun u ↦
    hf1.contDiffAt.differentiableAt one_ne_zero
  have hvel_bound : ∀ u ∈ Set.Icc s (s + τ), ‖deriv f u - deriv f s‖ ≤ M₂ * (u - s) := fun u hu ↦ by
    have hddf_cont : Continuous (deriv (deriv f)) :=
      ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).continuous).comp
        (hf1.fderiv_right (m := 0) (by norm_num)).continuous
    have hftc1 : ∫ x in s..u, deriv (deriv f) x = deriv f u - deriv f s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hdiff_df x).hasDerivAt) (hddf_cont.intervalIntegrable s u)
    rw [← hftc1]
    have hni := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hu.1
      (Eventually.of_forall fun x hx ↦ hbdd x ⟨hx.1.le, hx.2.trans hu.2⟩)
      (continuous_const.intervalIntegrable s u)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm M₂] using hni
  let g : ℝ → E := fun u ↦ f u - (f s + (u - s) • deriv f s)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (deriv f u - deriv f s) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ f s + (x - s) • deriv f s) (deriv f s) u := by
      simpa using (((hasDerivAt_id' u).sub_const s).smul_const (deriv f s)).const_add (f s)
    exact (hdiff_f u).hasDerivAt.sub h1
  have hftc : ∫ u in s..(s + τ), (deriv f u - deriv f s) = g (s + τ) - g s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hg_deriv u)
      ((hf1.continuous.sub continuous_const).intervalIntegrable s (s + τ))
  have hgs : g s = 0 := by simp [g]
  have hgst : g (s + τ) = f (s + τ) - (f s + τ • deriv f s) := by simp [g]
  rw [← hgst, ← sub_zero (g (s + τ)), ← hgs, ← hftc]
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (by linarith : s ≤ s + τ)
    (Eventually.of_forall fun u hu ↦ hvel_bound u ⟨hu.1.le, hu.2⟩)
    ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable s (s + τ))
  have hval : ∫ u in s..(s + τ), M₂ * (u - s) = (1 / 2 : ℝ) * M₂ * τ ^ 2 := by
    have hd : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * M₂ * (x - s) ^ 2) (M₂ * (u - s)) u :=
      fun u ↦ by
        have h := (((hasDerivAt_id' u).sub_const s).pow 2).const_mul ((1 / 2 : ℝ) * M₂)
        exact h.congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable s (s + τ))]
    ring
  linarith

/-- Second-order local truncation error of `pdhgStep` against a smooth-in-$s$ solution of the
high-resolution PDE system (Theorem 7): when
$\tau = \tau_\gamma = \frac{\tau_\lambda}{1 + \varepsilon\tau_\lambda}$
($\tau \ge 0$, $1 + \varepsilon\tau_\lambda \ne 0$) and $\alpha = (1 + \omega)\tau$, if
$\|\partial_s^2 \lambda(u, t)\| \le M_2$ and $\|\partial_s^2 \gamma(u, t)\| \le M_2$ on
$[s, s + \tau]$, then the one-step error in both $\lambda$ and $\gamma$ is bounded by
$\frac{1}{2} M_2 \tau^2$. -/
theorem pdhgStep_local_truncation_error {φ : ℝ³ → ℝ} {ε τLam τGam ω τ α s M₂ : ℝ}
    (hs : 0 ≤ s) (hτ : 0 ≤ τ) (hden : 1 + ε * τLam ≠ 0)
    (hτLam : τ = τLam / (1 + ε * τLam)) (hτGam : τGam = τ) (hα : α = (1 + ω) * τ)
    {p q : ℝ³} {lam : ℝ → ℝ → ℝ} {γ : ℝ → ℝ → ℝ³}
    (hsol : IsPdhgPdeSolution φ ε α p q (Set.Ici 0) lam γ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hlam_C2 : ContDiff ℝ 2 (fun u ↦ lam u t)) (hgam_C2 : ContDiff ℝ 2 (fun u ↦ γ u t))
    (hlam_bdd : ∀ u ∈ Set.Icc s (s + τ), |deriv (deriv (fun x ↦ lam x t)) u| ≤ M₂)
    (hgam_bdd : ∀ u ∈ Set.Icc s (s + τ), ‖deriv (deriv (fun x ↦ γ x t)) u‖ ≤ M₂) :
    |lam (s + τ) t - (pdhgStep φ ε τLam τGam ω (lam s, γ s)).1 t| ≤ (1 / 2 : ℝ) * M₂ * τ ^ 2 ∧
      ‖γ (s + τ) t - (pdhgStep φ ε τLam τGam ω (lam s, γ s)).2 t‖ ≤ (1 / 2 : ℝ) * M₂ * τ ^ 2 := by
  rw [pdhgStep_eq_euler_pdeRHS φ hden hτLam hτGam hα]
  have hud : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) s := uniqueDiffOn_Ici 0 s hs
  obtain ⟨hd_lam, hd_gam⟩ := (isPdhgPdeSolution_iff.mp hsol).2.2 s hs t ht
  have hd_lam_eq : deriv (fun u ↦ lam u t) s = -ε * lam s t + φ (γ s t) := by
    have h1 := ((hlam_C2.contDiffAt (x := s)).differentiableAt (by norm_num)).hasDerivAt
    have h1' := h1.hasDerivWithinAt (s := Set.Ici 0)
    exact (h1'.derivWithin hud).symm.trans (hd_lam.derivWithin hud)
  have hd_gam_eq : deriv (fun u ↦ γ u t) s =
      curveAccel (γ s) t - ((1 - α * ε) * lam s t + α * φ (γ s t)) • gradient φ (γ s t) := by
    have h1 := ((hgam_C2.contDiffAt (x := s)).differentiableAt (by norm_num)).hasDerivAt
    have h1' := h1.hasDerivWithinAt (s := Set.Ici 0)
    exact (h1'.derivWithin hud).symm.trans (hd_gam.derivWithin hud)
  refine ⟨?_, ?_⟩
  · have h1 := norm_sub_taylor_one_le (f := fun u ↦ lam u t) hτ hlam_C2
      (fun u hu ↦ by simpa only [Real.norm_eq_abs] using hlam_bdd u hu)
    simpa only [Real.norm_eq_abs, smul_eq_mul, hd_lam_eq] using h1
  · have h2 := norm_sub_taylor_one_le (f := fun u ↦ γ u t) hτ hgam_C2 hgam_bdd
    simpa only [hd_gam_eq] using h2

/-- Discrete Grönwall convergence for semi-discrete time stepping (Theorem 7): if an error
sequence $e_k \ge 0$ satisfies $e_0 = 0$ and $e_{k+1} \le (1 + L\tau) e_k + C\tau^2$
($L > 0$, $C \ge 0$, $\tau > 0$), then $e_k \le \frac{C}{L}(e^{LS} - 1)\tau$ for every
$k \in \mathbb{N}$ with $k\tau \le S$, and the uniform error bound vanishes as $\tau \to 0^+$. -/
theorem discrete_gronwall_convergence {L C S : ℝ} (hL : 0 < L) (hC : 0 ≤ C) :
    (∀ (τ : ℝ) (e : ℕ → ℝ), 0 < τ → e 0 = 0 → (∀ k, 0 ≤ e k) →
      (∀ k, e (k + 1) ≤ (1 + L * τ) * e k + C * τ ^ 2) →
      ∀ k : ℕ, (k : ℝ) * τ ≤ S → e k ≤ (C / L) * (Real.exp (L * S) - 1) * τ) ∧
    Tendsto (fun τ : ℝ ↦ (C / L) * (Real.exp (L * S) - 1) * τ) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun τ e hτ he0 _ hstep k hk ↦ ?_, ?_⟩
  · have hgr :
        ∀ k : ℕ, (k : ℝ) * τ ≤ S → e k ≤ C * τ ^ 2 * ∑ j ∈ Finset.range k, (1 + L * τ) ^ j := by
      intro m
      induction m with
      | zero => intro _; simp [he0]
      | succ m ih =>
        intro hm
        have hm' : (m : ℝ) * τ ≤ S := by
          push_cast at hm
          nlinarith
        rw [Finset.sum_range_succ' (fun j ↦ (1 + L * τ) ^ j) m]
        have hsum_id :
            (1 + L * τ) * (C * τ ^ 2 * ∑ j ∈ Finset.range m, (1 + L * τ) ^ j) + C * τ ^ 2 =
              C * τ ^ 2 * ((∑ j ∈ Finset.range m, (1 + L * τ) ^ (j + 1)) + (1 : ℝ)) := by
          have h1 : (1 + L * τ) * (C * τ ^ 2 * ∑ j ∈ Finset.range m, (1 + L * τ) ^ j) =
              C * τ ^ 2 * ∑ j ∈ Finset.range m, (1 + L * τ) ^ (j + 1) := by
            rw [← mul_assoc, mul_comm (1 + L * τ) (C * τ ^ 2), mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_succ']
          rw [h1]
          ring
        linarith [hstep m, mul_le_mul_of_nonneg_left (ih hm') (by positivity : 0 ≤ 1 + L * τ),
          hsum_id]
    have hgr_k := hgr k hk
    have hgeom : (∑ j ∈ Finset.range k, (1 + L * τ) ^ j) * (L * τ) = (1 + L * τ) ^ k - 1 := by
      have h := geom_sum_mul (1 + L * τ) k
      simpa [add_sub_cancel_left] using h
    have hexp_pow : (1 + L * τ) ^ k ≤ Real.exp (L * ((k : ℝ) * τ)) := by
      calc (1 + L * τ) ^ k ≤ (Real.exp (L * τ)) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (L * τ)]) k
        _ = Real.exp ((k : ℝ) * (L * τ)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (L * ((k : ℝ) * τ)) := by ring_nf
    have hexp_S : Real.exp (L * ((k : ℝ) * τ)) ≤ Real.exp (L * S) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk hL.le)
    have hLτ_pos : 0 < L * τ := mul_pos hL hτ
    have hsum_le : ∑ j ∈ Finset.range k, (1 + L * τ) ^ j ≤ (Real.exp (L * S) - 1) / (L * τ) := by
      rw [le_div_iff₀ hLτ_pos, hgeom]
      linarith
    calc e k ≤ C * τ ^ 2 * ∑ j ∈ Finset.range k, (1 + L * τ) ^ j := hgr_k
      _ ≤ C * τ ^ 2 * ((Real.exp (L * S) - 1) / (L * τ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (C / L) * (Real.exp (L * S) - 1) * τ := by
          field_simp [hL.ne', hτ.ne']
  · have hmul : Tendsto (fun τ : ℝ ↦ (C / L) * (Real.exp (L * S) - 1) * τ) (𝓝[>] (0 : ℝ))
        (𝓝 ((C / L) * (Real.exp (L * S) - 1) * (0 : ℝ))) :=
      (tendsto_const_nhds (x := (C / L) * (Real.exp (L * S) - 1))).mul
        (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rwa [mul_zero] at hmul

/-! ### Section 4.1: Initialization curve kinematics and lengths -/

/-- Velocity of the straight-line initialization curve $\gamma_0(t) = (1 - t)p + t q$ is
$q - p$ for all $t \in [0, 1]$ (Section 4.1). -/
theorem lineInitCurve_curveVel (p q : ℝ³) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curveVel (lineInitCurve p q) t = q - p := by
  have hd : HasDerivAt (lineInitCurve p q) (q - p) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • p) ((-1 : ℝ) • p) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).smul_const p
    have h2 : HasDerivAt (fun s : ℝ ↦ s • q) ((1 : ℝ) • q) t := by
      simpa using (hasDerivAt_id' t).smul_const q
    exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
  rw [curveVel_eq_deriv_of_differentiableAt ht hd.differentiableAt, hd.deriv]

/-- Acceleration of the straight-line initialization curve $\gamma_0(t) = (1 - t)p + t q$ vanishes
identically on $[0, 1]$ (Section 4.1). -/
theorem lineInitCurve_curveAccel (p q : ℝ³) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curveAccel (lineInitCurve p q) t = 0 := by
  have hC2 : ContDiff ℝ 2 (lineInitCurve p q) := by
    rw [lineInitCurve_def]
    exact ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  rw [curveAccel_eq_deriv_deriv_of_contDiff ht hC2]
  have hvel : deriv (lineInitCurve p q) = fun _ ↦ q - p := funext fun s ↦ by
    have hd : HasDerivAt (lineInitCurve p q) (q - p) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (1 - u) • p) ((-1 : ℝ) • p) s := by
        simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).smul_const p
      have h2 : HasDerivAt (fun u : ℝ ↦ u • q) ((1 : ℝ) • q) s := by
        simpa using (hasDerivAt_id' s).smul_const q
      exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
    exact hd.deriv
  rw [hvel, deriv_const]

/-- Arc length of the straight-line initialization curve $\gamma_0(t) = (1 - t)p + t q$ equals the
Euclidean chord distance $\|q - p\|$ (Section 4.1). -/
theorem lineInitCurve_curveLength (p q : ℝ³) :
    curveLength (lineInitCurve p q) = ‖q - p‖ := by
  rw [curveLength_def]
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ‖curveVel (lineInitCurve p q) t‖ = ‖q - p‖ := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    rw [lineInitCurve_curveVel p q ht]
  rw [intervalIntegral.integral_congr hcongr]
  simp

/-- Velocity of the perturbed quadratic initialization curve
$\gamma_0(t) = (1 - t)p + \tau_r (1 - t) t r + t q$ on $[0, 1]$ is
$(q - p) + \tau_r (1 - 2t) r$ (Section 4.1). -/
theorem randomQuadInitCurve_curveVel (p q r : ℝ³) (τr : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curveVel (randomQuadInitCurve p q r τr) t = (q - p) + (τr * (1 - 2 * t)) • r := by
  have hd : HasDerivAt (randomQuadInitCurve p q r τr)
      ((q - p) + (τr * (1 - 2 * t)) • r) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • p) ((-1 : ℝ) • p) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).smul_const p
    have h2 : HasDerivAt (fun s : ℝ ↦ (τr * (1 - s) * s) • r)
        ((τr * (1 - 2 * t)) • r) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ τr * (1 - s) * s) (τr * (1 - 2 * t)) t := by
        have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).const_mul τr).mul
          (hasDerivAt_id' t)
        exact h.congr_deriv (by simp only [Pi.sub_apply]; ring)
      exact hp.smul_const r
    have h3 : HasDerivAt (fun s : ℝ ↦ s • q) ((1 : ℝ) • q) t := by
      simpa using (hasDerivAt_id' t).smul_const q
    exact ((h1.add h2).add h3).congr_deriv (by
      simp only [neg_smul, one_smul, sub_eq_add_neg]; abel)
  rw [curveVel_eq_deriv_of_differentiableAt ht hd.differentiableAt, hd.deriv]

/-- Acceleration of the perturbed quadratic initialization curve
$\gamma_0(t) = (1 - t)p + \tau_r (1 - t) t r + t q$ on $[0, 1]$ is
$-2\tau_r r$ (Section 4.1). -/
theorem randomQuadInitCurve_curveAccel (p q r : ℝ³) (τr : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curveAccel (randomQuadInitCurve p q r τr) t = (-2 * τr) • r := by
  have hC2 : ContDiff ℝ 2 (randomQuadInitCurve p q r τr) := by
    rw [randomQuadInitCurve_def]
    exact (((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (((contDiff_const.mul (contDiff_const.sub contDiff_id)).mul contDiff_id).smul
        contDiff_const)).add (contDiff_id.smul contDiff_const)
  rw [curveAccel_eq_deriv_deriv_of_contDiff ht hC2]
  have hvel : deriv (randomQuadInitCurve p q r τr) =
      fun s ↦ (q - p) + (τr * (1 - 2 * s)) • r := funext fun s ↦ by
    have hd : HasDerivAt (randomQuadInitCurve p q r τr)
        ((q - p) + (τr * (1 - 2 * s)) • r) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (1 - u) • p) ((-1 : ℝ) • p) s := by
        simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).smul_const p
      have h2 : HasDerivAt (fun u : ℝ ↦ (τr * (1 - u) * u) • r)
          ((τr * (1 - 2 * s)) • r) s := by
        have hp : HasDerivAt (fun u : ℝ ↦ τr * (1 - u) * u) (τr * (1 - 2 * s)) s := by
          have h := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).const_mul τr).mul
            (hasDerivAt_id' s)
          exact h.congr_deriv (by simp only [Pi.sub_apply]; ring)
        exact hp.smul_const r
      have h3 : HasDerivAt (fun u : ℝ ↦ u • q) ((1 : ℝ) • q) s := by
        simpa using (hasDerivAt_id' s).smul_const q
      exact ((h1.add h2).add h3).congr_deriv (by
        simp only [neg_smul, one_smul, sub_eq_add_neg]; abel)
    exact hd.deriv
  rw [hvel]
  have hd2 : HasDerivAt (fun s : ℝ ↦ (q - p) + (τr * (1 - 2 * s)) • r) ((-2 * τr) • r) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ τr * (1 - 2 * s)) (-2 * τr) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul 2)).const_mul τr
      exact h.congr_deriv (by ring)
    exact (hp.smul_const r).const_add (q - p)
  exact hd2.deriv

/-! ### Section 4.2 & 4.5: Finite-difference scheme, error metrics, and PDHG variations -/

/-- Endpoint invariance at $i = 0$ for `discretePdhgIter`: if $\gamma_0(0) = p$, then
$\gamma_k(0) = p$ for all $k \in \mathbb{N}$ (Section 4.2). -/
theorem discretePdhgIter_zero_endpoint (φ : ℝ³ → ℝ) (m : ℕ) (ε τLam τGam ω : ℝ) (p q : ℝ³)
    {u₀ : (ℕ → ℝ) × (ℕ → ℝ³)} (hp : u₀.2 0 = p) (k : ℕ) :
    (discretePdhgIter φ m ε τLam τGam ω p q u₀ k).2 0 = p := by
  cases k with
  | zero => exact hp
  | succ k => simp [discretePdhgIter_succ]

/-- Endpoint invariance at $i = m$ for `discretePdhgIter`: if $m > 0$ and $\gamma_0(m) = q$, then
$\gamma_k(m) = q$ for all $k \in \mathbb{N}$ (Section 4.2). -/
theorem discretePdhgIter_last_endpoint (φ : ℝ³ → ℝ) {m : ℕ} (hm : 0 < m) (ε τLam τGam ω : ℝ)
    (p q : ℝ³) {u₀ : (ℕ → ℝ) × (ℕ → ℝ³)} (hq : u₀.2 m = q) (k : ℕ) :
    (discretePdhgIter φ m ε τLam τGam ω p q u₀ k).2 m = q := by
  cases k with
  | zero => exact hq
  | succ k => simp [discretePdhgIter_succ, hm.ne']

/-- Second-order consistency of the centered finite difference `discreteSecondDiff` under mesh
refinement $m = n \cdot m_0$ ($m_0 > 0$, $1 \le i_0 < m_0$): for any globally $C^3$ curve
$\gamma \colon \mathbb{R} \to \mathbb{R}^3$,
$\mathrm{discreteSecondDiff}\,(n m_0)\,(\gamma \circ t_\cdot)\,(n i_0) \to \ddot{\gamma}(i_0 / m_0)$
as $n \to \infty$ (Section 4.2). -/
theorem discreteSecondDiff_tendsto_curveAccel {γ : ℝ → ℝ³} (hγ : ContDiff ℝ 3 γ)
    {m₀ i₀ : ℕ} (hm₀ : 0 < m₀) (hi₀1 : 1 ≤ i₀) (hi₀2 : i₀ < m₀) :
    Tendsto
      (fun n : ℕ ↦ discreteSecondDiff (n * m₀) (fun j ↦ γ (discreteGridPoint (n * m₀) j)) (n * i₀))
      atTop (𝓝 (curveAccel γ (discreteGridPoint m₀ i₀))) := by
  set t₀ : ℝ := discreteGridPoint m₀ i₀
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [t₀, discreteGridPoint_apply, discreteGridStep_apply]
    refine ⟨by positivity, ?_⟩
    rw [mul_one_div, div_le_one (Nat.cast_pos.mpr hm₀)]
    exact Nat.cast_le.mpr hi₀2.le
  rw [curveAccel_eq_deriv_deriv_of_contDiff ht₀_mem (hγ.of_le (by norm_num))]
  let d1 : ℝ → ℝ³ := deriv γ
  let d2 : ℝ → ℝ³ := deriv d1
  let d3 : ℝ → ℝ³ := deriv d2
  have hd1 : ContDiff ℝ 2 d1 :=
    ((ContinuousLinearMap.apply ℝ ℝ³ (1 : ℝ)).contDiff).comp
      (hγ.fderiv_right (m := 2) (by norm_num))
  have hd2 : ContDiff ℝ 1 d2 :=
    ((ContinuousLinearMap.apply ℝ ℝ³ (1 : ℝ)).contDiff).comp
      (hd1.fderiv_right (m := 1) (by norm_num))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hd2.fderiv_right (m := 0) (by norm_num)).continuous.norm.continuousOn
      (s := Set.Icc (t₀ - 1) (t₀ + 1)))
  let M₃ : ℝ := max M 0
  have hM₃_nn : 0 ≤ M₃ := le_max_right M 0
  have hM₃_bdd : ∀ u ∈ Set.Icc (t₀ - 1) (t₀ + 1), ‖d3 u‖ ≤ M₃ := fun u hu ↦ by
    have h1 : ‖fderiv ℝ d2 u‖ ≤ M₃ := by
      have hm := hM u hu
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hm
      exact hm.trans (le_max_left M 0)
    have h2 : ‖d3 u‖ = ‖fderiv ℝ d2 u (1 : ℝ)‖ := rfl
    rw [h2]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa using h1)
  have htaylor3_dir : ∀ (σ : ℝ), |σ| = 1 → ∀ h : ℝ, 0 < h → h ≤ 1 →
      ‖γ (t₀ + σ * h) - (γ t₀ + (σ * h) • d1 t₀ + ((1 / 2 : ℝ) * h ^ 2) • d2 t₀)‖ ≤
        (1 / 6 : ℝ) * M₃ * h ^ 3 := fun σ hσ h hh hh1 ↦ by
    let ψ : ℝ → ℝ³ := fun u ↦ γ (t₀ + σ * u)
    have hψ_C2 : ContDiff ℝ 2 ψ :=
      hγ.of_le (by norm_num) |>.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    have hψ_d1 : ∀ u : ℝ, deriv ψ u = σ • d1 (t₀ + σ * u) := fun u ↦ by
      have hd : HasDerivAt ψ (σ • d1 (t₀ + σ * u)) u := by
        have hlin : HasDerivAt (fun x : ℝ ↦ t₀ + σ * x) σ u := by
          simpa using ((hasDerivAt_id' u).const_mul σ).const_add t₀
        have hg : HasDerivAt γ (d1 (t₀ + σ * u)) (t₀ + σ * u) :=
          ((hγ.contDiffAt (x := t₀ + σ * u)).differentiableAt (by norm_num)).hasDerivAt
        exact hg.scomp u hlin
      exact hd.deriv
    have hψ_d2 : ∀ u : ℝ, deriv (deriv ψ) u = (σ ^ 2) • d2 (t₀ + σ * u) := fun u ↦ by
      rw [show deriv ψ = fun x ↦ σ • d1 (t₀ + σ * x) from funext hψ_d1]
      have hd : HasDerivAt (fun x : ℝ ↦ σ • d1 (t₀ + σ * x)) ((σ ^ 2) • d2 (t₀ + σ * u)) u := by
        have hlin : HasDerivAt (fun x : ℝ ↦ t₀ + σ * x) σ u := by
          simpa using ((hasDerivAt_id' u).const_mul σ).const_add t₀
        have hg : HasDerivAt d1 (d2 (t₀ + σ * u)) (t₀ + σ * u) :=
          ((hd1.contDiffAt (x := t₀ + σ * u)).differentiableAt (by norm_num)).hasDerivAt
        have hc := (hg.scomp u hlin).const_smul σ
        refine hc.congr_deriv ?_
        rw [smul_smul, sq]
      exact hd.deriv
    have hψ1_C2 : ContDiff ℝ 2 (deriv ψ) := by
      rw [show deriv ψ = fun x ↦ σ • d1 (t₀ + σ * x) from funext hψ_d1]
      exact (contDiff_const (c := σ)).smul
        (hd1.comp ((contDiff_const (c := t₀)).add ((contDiff_const (c := σ)).mul contDiff_id)))
    have hψ1_bdd : ∀ u ∈ Set.Icc (0 : ℝ) h, ‖deriv (deriv (deriv ψ)) u‖ ≤ M₃ := fun u hu ↦ by
      rw [show deriv (deriv ψ) = fun x ↦ (σ ^ 2) • d2 (t₀ + σ * x) from funext hψ_d2]
      have hd : HasDerivAt (fun x : ℝ ↦ (σ ^ 2) • d2 (t₀ + σ * x))
          ((σ ^ 3) • d3 (t₀ + σ * u)) u := by
        have hlin : HasDerivAt (fun x : ℝ ↦ t₀ + σ * x) σ u := by
          simpa using ((hasDerivAt_id' u).const_mul σ).const_add t₀
        have hg : HasDerivAt d2 (d3 (t₀ + σ * u)) (t₀ + σ * u) :=
          ((hd2.contDiffAt (x := t₀ + σ * u)).differentiableAt one_ne_zero).hasDerivAt
        have hc := (hg.scomp u hlin).const_smul (σ ^ 2)
        refine hc.congr_deriv ?_
        rw [smul_smul, pow_succ']
        congr 1
        ring
      rw [hd.deriv, norm_smul, Real.norm_eq_abs, abs_pow, hσ, one_pow, one_mul]
      refine hM₃_bdd (t₀ + σ * u) ⟨?_, ?_⟩
      · have : -1 ≤ σ * u := by
          have habs : |σ * u| ≤ 1 := by
            rw [abs_mul, hσ, one_mul, abs_of_nonneg hu.1]; linarith [hu.2]
          linarith [(abs_le.mp habs).1]
        linarith
      · have : σ * u ≤ 1 := by
          have habs : |σ * u| ≤ 1 := by
            rw [abs_mul, hσ, one_mul, abs_of_nonneg hu.1]; linarith [hu.2]
          linarith [(abs_le.mp habs).2]
        linarith
    have hvel_taylor : ∀ u ∈ Set.Icc (0 : ℝ) h,
        ‖deriv ψ u - (deriv ψ 0 + u • deriv (deriv ψ) 0)‖ ≤ (1 / 2 : ℝ) * M₃ * u ^ 2 :=
      fun u hu ↦ by
        have h1 := norm_sub_taylor_one_le (f := deriv ψ) (s := 0) (τ := u) hu.1 hψ1_C2
          (fun x hx ↦ hψ1_bdd x ⟨hx.1, by linarith [hx.2, hu.2]⟩)
        simpa only [zero_add] using h1
    let g : ℝ → ℝ³ :=
      fun u ↦ ψ u - (ψ 0 + u • deriv ψ 0 + ((1 / 2 : ℝ) * u ^ 2) • deriv (deriv ψ) 0)
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (deriv ψ u - (deriv ψ 0 + u • deriv (deriv ψ) 0)) u :=
      fun u ↦ by
        have h1 :
            HasDerivAt (fun x : ℝ ↦ ψ 0 + x • deriv ψ 0 + ((1 / 2 : ℝ) * x ^ 2) • deriv (deriv ψ) 0)
              (deriv ψ 0 + u • deriv (deriv ψ) 0) u := by
          have ha : HasDerivAt (fun x : ℝ ↦ ψ 0 + x • deriv ψ 0) (deriv ψ 0) u := by
            simpa using ((hasDerivAt_id' u).smul_const (deriv ψ 0)).const_add (ψ 0)
          have hb : HasDerivAt (fun x : ℝ ↦ ((1 / 2 : ℝ) * x ^ 2) • deriv (deriv ψ) 0)
              (u • deriv (deriv ψ) 0) u := by
            have hp : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) u u := by
              simpa using ((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
            exact hp.smul_const (deriv (deriv ψ) 0)
          exact ha.add hb
        have hψ_diff : DifferentiableAt ℝ ψ u :=
          hψ_C2.contDiffAt.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
        exact hψ_diff.hasDerivAt.sub h1
    have hftc : ∫ u in (0 : ℝ)..h, (deriv ψ u - (deriv ψ 0 + u • deriv (deriv ψ) 0)) =
        g h - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hg_deriv u)
        (((hψ1_C2.of_le one_le_two).continuous.sub
          (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 h)
    have hg0 : g 0 = 0 := by simp [g]
    have hgh : g h = γ (t₀ + σ * h) - (γ t₀ + (σ * h) • d1 t₀ + ((1 / 2 : ℝ) * h ^ 2) • d2 t₀) := by
      dsimp only [g, ψ]
      rw [hψ_d1 0, hψ_d2 0]
      have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
      simp [hσ2, smul_smul, mul_comm h σ]
    rw [← hgh, ← sub_zero (g h), ← hg0, ← hftc]
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hh.le
      (Eventually.of_forall fun u hu ↦ hvel_taylor u ⟨hu.1.le, hu.2⟩)
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 h)
    have hval : ∫ u in (0 : ℝ)..h, (1 / 2 : ℝ) * M₃ * u ^ 2 = (1 / 6 : ℝ) * M₃ * h ^ 3 := by
      have hd : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ (1 / 6 : ℝ) * M₃ * x ^ 3)
          ((1 / 2 : ℝ) * M₃ * u ^ 2) u := fun u ↦ by
        have h := ((hasDerivAt_pow 3 u).const_mul ((1 / 6 : ℝ) * M₃))
        exact h.congr_deriv (by simp only [Nat.cast_ofNat]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
        ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 h)]
      ring
    linarith
  have hlim_step :
      Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) * M₃ * discreteGridStep (n * m₀)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ discreteGridStep (n * m₀)) atTop (𝓝 0) := by
      simp only [discreteGridStep_apply, Nat.cast_mul, one_div, mul_inv_rev,
        mul_comm ((m₀ : ℝ)⁻¹)]
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul
        (tendsto_const_nhds (x := (m₀ : ℝ)⁻¹))
    simpa using tendsto_const_nhds.mul h0
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_step)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀
  set h : ℝ := discreteGridStep (n * m₀)
  have hh_pos : 0 < h := by
    dsimp only [h, discreteGridStep_apply]; positivity
  have hh_le1 : h ≤ 1 := by
    dsimp only [h, discreteGridStep_apply, Nat.cast_mul]
    rw [div_le_one (by positivity)]
    have h1 : 1 ≤ n * m₀ := Nat.mul_pos (by omega) hm₀
    have h1' : (1 : ℝ) ≤ ((n * m₀ : ℕ) : ℝ) := Nat.one_le_cast.mpr h1
    simpa [Nat.cast_mul] using h1'
  have hpt_mid : discreteGridPoint (n * m₀) (n * i₀) = t₀ := by
    dsimp only [t₀, discreteGridPoint_apply, discreteGridStep_apply, Nat.cast_mul]
    field_simp [hn_pos.ne', hm₀_pos.ne']
    push_cast
    ring
  have hpt_plus : discreteGridPoint (n * m₀) (n * i₀ + 1) = t₀ + h := by
    dsimp only [discreteGridPoint_apply, h]
    push_cast
    rw [← Nat.cast_mul n i₀, add_mul, one_mul, ← discreteGridPoint_apply, hpt_mid]
  have hpt_minus : discreteGridPoint (n * m₀) (n * i₀ - 1) = t₀ - h := by
    have hge1 : 1 ≤ n * i₀ := Nat.mul_pos (by omega) hi₀1
    dsimp only [discreteGridPoint_apply, h]
    rw [Nat.cast_sub hge1, Nat.cast_one, sub_mul, one_mul, ← discreteGridPoint_apply, hpt_mid]
  have hp := htaylor3_dir 1 (by norm_num) h hh_pos hh_le1
  have hm := htaylor3_dir (-1) (by norm_num) h hh_pos hh_le1
  simp only [one_mul, neg_one_mul, neg_smul, ← sub_eq_add_neg] at hp hm
  rw [discreteSecondDiff_apply, hpt_mid, hpt_plus, hpt_minus]
  have hcomb : ‖(γ (t₀ + h) - (2 : ℝ) • γ t₀ + γ (t₀ - h)) - (h ^ 2) • d2 t₀‖ ≤
      (1 / 3 : ℝ) * M₃ * h ^ 3 := by
    have hid : (γ (t₀ + h) - (2 : ℝ) • γ t₀ + γ (t₀ - h)) - (h ^ 2) • d2 t₀ =
        (γ (t₀ + h) - (γ t₀ + h • d1 t₀ + ((1 / 2 : ℝ) * h ^ 2) • d2 t₀)) +
        (γ (t₀ - h) - (γ t₀ - h • d1 t₀ + ((1 / 2 : ℝ) * h ^ 2) • d2 t₀)) := by
      rw [two_smul]
      module
    rw [hid]
    exact (norm_add_le _ _).trans (by linarith)
  have hrew_diff : (1 / h ^ 2) • (γ (t₀ + h) - (2 : ℝ) • γ t₀ + γ (t₀ - h)) - d2 t₀ =
      (1 / h ^ 2) • ((γ (t₀ + h) - (2 : ℝ) • γ t₀ + γ (t₀ - h)) - (h ^ 2) • d2 t₀) := by
    rw [smul_sub, smul_smul, one_div_mul_cancel (pow_ne_zero 2 hh_pos.ne'), one_smul]
  rw [hrew_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / h ^ 2)]
  calc (1 / h ^ 2) * ‖(γ (t₀ + h) - (2 : ℝ) • γ t₀ + γ (t₀ - h)) - (h ^ 2) • d2 t₀‖
      ≤ (1 / h ^ 2) * ((1 / 3 : ℝ) * M₃ * h ^ 3) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = (1 / 3 : ℝ) * M₃ * h := by
        field_simp [hh_pos.ne']

/-- `geodesicAbsError γ d = 0` if and only if `curveLength γ = d` (Section 4.2). -/
theorem geodesicAbsError_eq_zero_iff (γ : ℝ → ℝ³) (d : ℝ) :
    geodesicAbsError γ d = 0 ↔ curveLength γ = d := by
  rw [geodesicAbsError_apply, abs_eq_zero, sub_eq_zero]

/-- If every grid point $\gamma_i$ ($0 \le i \le m$) lies on the zero level set $\{\varphi = 0\}$,
then `discreteSurfaceError φ m lam γ = 0` (Section 4.2). -/
theorem discreteSurfaceError_eq_zero_of_mem_levelSet {φ : ℝ³ → ℝ} {m : ℕ} (lam : ℕ → ℝ)
    {γ : ℕ → ℝ³} (h0 : ∀ i ≤ m, φ (γ i) = 0) :
    discreteSurfaceError φ m lam γ = 0 := by
  rw [discreteSurfaceError_apply, abs_eq_zero]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [h0 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), mul_zero]

/-- Fixed-point characterization of the base semi-discrete PDHG update `pdhgStep` (Section 4.5):
when $\tau_\lambda \ne 0$, $\tau_\gamma \ne 0$, $1 + \varepsilon\tau_\lambda \ne 0$,
and $\alpha = (1 + \omega)\frac{\tau_\lambda}{1 + \varepsilon\tau_\lambda}$, a regular pair
$(\lambda, \gamma)$ with endpoints $\gamma(0) = p, \gamma(1) = q$ is a fixed point of `pdhgStep` on
$[0, 1]$ if and only if it satisfies `IsPdhgEquilibrium φ ε α p q lam γ`. -/
theorem fixedPoint_pdhgStep_iff_isPdhgEquilibrium {φ : ℝ³ → ℝ} {ε τLam τGam ω α : ℝ}
    (hτLam : τLam ≠ 0) (hτGam : τGam ≠ 0) (hden : 1 + ε * τLam ≠ 0)
    (hα : α = (1 + ω) * (τLam / (1 + ε * τLam))) {p q : ℝ³} {lam : ℝ → ℝ} {γ : ℝ → ℝ³}
    (hp : γ 0 = p) (hq : γ 1 = q) (hlam : ContinuousOn lam (Set.Icc 0 1))
    (hγ : ContDiffOn ℝ 2 γ (Set.Icc 0 1)) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (pdhgStep φ ε τLam τGam ω (lam, γ)).1 t = lam t ∧
        (pdhgStep φ ε τLam τGam ω (lam, γ)).2 t = γ t) ↔
      IsPdhgEquilibrium φ ε α p q lam γ := by
  rw [isPdhgEquilibrium_iff_multiplier_eq]
  refine ⟨fun hfix ↦ ⟨hp, hq, hlam, hγ, fun t ht ↦ ?_⟩, fun ⟨_, _, _, _, heq⟩ t ht ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hfix t ht
    simp only [pdhgStep_apply, regDualStep_apply, pdhgPrimalStep_apply] at h1 h2
    have hphi : φ (γ t) = ε * lam t := by
      have hmul : lam t + τLam * φ (γ t) = (1 + ε * τLam) * lam t := by
        have h1' := congrArg ((1 + ε * τLam) * ·) h1
        rwa [← mul_assoc, mul_one_div_cancel hden, one_mul] at h1'
      have hmul' : τLam * (φ (γ t) - ε * lam t) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul').resolve_left hτLam)
    have hextrap : pdhgExtrapolatedDual φ ε τLam ω lam γ t = lam t := by
      rw [pdhgExtrapolatedDual_eq_convex_comb φ hden hα, hphi]; ring
    rw [hextrap, sub_eq_self, smul_eq_zero, neg_add_eq_zero] at h2
    exact ⟨hphi, h2.resolve_left hτGam⟩
  · obtain ⟨hphi, hacc⟩ := heq t ht
    have h1 : regDualStep φ ε τLam lam γ t = lam t := by
      rw [regDualStep_apply, hphi]; field_simp [hden]
    have hextrap : pdhgExtrapolatedDual φ ε τLam ω lam γ t = lam t := by
      rw [pdhgExtrapolatedDual_eq_convex_comb φ hden hα, hphi]; ring
    refine ⟨h1, ?_⟩
    simp only [pdhgStep_apply, pdhgPrimalStep_apply, hextrap, hacc, neg_add_cancel, smul_zero,
      sub_zero]

/-- Fixed-point characterization of the first modified PDHG scheme `pdhgVar1Step` (Section 4.5):
when $\tau_\lambda \ne 0$, $\tau_\gamma \ne 0$, $1 + \varepsilon\tau_\lambda \ne 0$,
$2 + \omega + \varepsilon\tau_\lambda \ne 0$, and
$\alpha = (1 + \omega)\frac{\tau_\lambda}{1 + \varepsilon\tau_\lambda}$, a regular pair
$(\lambda, \gamma)$ with endpoints $\gamma(0) = p, \gamma(1) = q$ is a fixed point of
`pdhgVar1Step` on $[0, 1]$ if and only if it satisfies `IsPdhgEquilibrium φ ε α p q lam γ`. -/
theorem fixedPoint_pdhgVar1Step_iff_isPdhgEquilibrium {φ : ℝ³ → ℝ} {ε τLam τGam ω α : ℝ}
    (hτLam : τLam ≠ 0) (hτGam : τGam ≠ 0) (hden : 1 + ε * τLam ≠ 0)
    (hden2 : 2 + ω + ε * τLam ≠ 0) (hα : α = (1 + ω) * (τLam / (1 + ε * τLam)))
    {p q : ℝ³} {lam : ℝ → ℝ} {γ : ℝ → ℝ³} (hp : γ 0 = p) (hq : γ 1 = q)
    (hlam : ContinuousOn lam (Set.Icc 0 1)) (hγ : ContDiffOn ℝ 2 γ (Set.Icc 0 1)) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (pdhgVar1Step φ ε τLam τGam ω (lam, γ)).1 t = lam t ∧
        (pdhgVar1Step φ ε τLam τGam ω (lam, γ)).2 t = γ t) ↔
      IsPdhgEquilibrium φ ε α p q lam γ := by
  rw [isPdhgEquilibrium_iff_multiplier_eq]
  refine ⟨fun hfix ↦ ⟨hp, hq, hlam, hγ, fun t ht ↦ ?_⟩, fun ⟨_, _, _, _, heq⟩ t ht ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hfix t ht
    simp only [pdhgVar1Step_apply, pdhgVar1BarDual_apply, pdhgPrimalStep_apply,
      pdhgExtrapolatedDual_apply, extrapolatedDual_apply, regDualStep_apply] at h1 h2
    have hmul1 : pdhgExtrapolatedDual φ ε τLam ω lam γ t + τLam * φ (γ t) =
        (1 + ε * τLam) * lam t := by
      have h1' := congrArg ((1 + ε * τLam) * ·) h1
      rw [← mul_assoc, mul_one_div_cancel hden, one_mul] at h1'
      simpa only [pdhgExtrapolatedDual_apply, extrapolatedDual_apply, regDualStep_apply] using h1'
    have hmul2 : pdhgExtrapolatedDual φ ε τLam ω lam γ t - lam t =
        ((1 + ω) * τLam / (1 + ε * τLam)) * (φ (γ t) - ε * lam t) := by
      rw [pdhgExtrapolatedDual_eq_convex_comb φ hden hα, hα]
      field_simp [hden]
      ring
    have hcomb : (τLam * (2 + ω + ε * τLam) / (1 + ε * τLam)) * (φ (γ t) - ε * lam t) = 0 := by
      have hsub : (pdhgExtrapolatedDual φ ε τLam ω lam γ t - lam t) +
          τLam * (φ (γ t) - ε * lam t) = 0 := by linarith
      rw [hmul2] at hsub
      have hid : ((1 + ω) * τLam / (1 + ε * τLam)) * (φ (γ t) - ε * lam t) +
          τLam * (φ (γ t) - ε * lam t) =
          (τLam * (2 + ω + ε * τLam) / (1 + ε * τLam)) * (φ (γ t) - ε * lam t) := by
        apply mul_right_cancel₀ hden
        calc (((1 + ω) * τLam / (1 + ε * τLam)) * (φ (γ t) - ε * lam t) +
              τLam * (φ (γ t) - ε * lam t)) * (1 + ε * τLam)
            = ((1 + ω) * τLam / (1 + ε * τLam) * (1 + ε * τLam)) * (φ (γ t) - ε * lam t) +
              τLam * (φ (γ t) - ε * lam t) * (1 + ε * τLam) := by ring
          _ = ((1 + ω) * τLam) * (φ (γ t) - ε * lam t) +
              τLam * (φ (γ t) - ε * lam t) * (1 + ε * τLam) := by rw [div_mul_cancel₀ _ hden]
          _ = (τLam * (2 + ω + ε * τLam)) * (φ (γ t) - ε * lam t) := by ring
          _ = (τLam * (2 + ω + ε * τLam) / (1 + ε * τLam) * (1 + ε * τLam)) *
              (φ (γ t) - ε * lam t) := by rw [div_mul_cancel₀ _ hden]
          _ = (τLam * (2 + ω + ε * τLam) / (1 + ε * τLam)) * (φ (γ t) - ε * lam t) *
              (1 + ε * τLam) := by ring
      rwa [hid] at hsub
    have hcoeff_ne : τLam * (2 + ω + ε * τLam) / (1 + ε * τLam) ≠ 0 :=
      div_ne_zero (mul_ne_zero hτLam hden2) hden
    have hphi : φ (γ t) = ε * lam t :=
      sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hcoeff_ne)
    have hextrap : pdhgExtrapolatedDual φ ε τLam ω lam γ t = lam t := by
      rw [pdhgExtrapolatedDual_eq_convex_comb φ hden hα, hphi]; ring
    have hextrap_raw :
        1 / (1 + ε * τLam) * (lam t + τLam * φ (γ t)) +
          ω * (1 / (1 + ε * τLam) * (lam t + τLam * φ (γ t)) - lam t) = lam t := by
      simpa only [pdhgExtrapolatedDual_apply, extrapolatedDual_apply, regDualStep_apply]
        using hextrap
    rw [hextrap_raw, sub_eq_self, smul_eq_zero, neg_add_eq_zero] at h2
    exact ⟨hphi, h2.resolve_left hτGam⟩
  · obtain ⟨hphi, hacc⟩ := heq t ht
    have hbar : pdhgVar1BarDual φ ε τLam ω lam γ t = lam t := by
      rw [pdhgVar1BarDual_apply, pdhgExtrapolatedDual_eq_convex_comb φ hden hα, hphi]
      field_simp [hden]; ring
    have hextrap : pdhgExtrapolatedDual φ ε τLam ω lam γ t = lam t := by
      rw [pdhgExtrapolatedDual_eq_convex_comb φ hden hα, hphi]; ring
    refine ⟨hbar, ?_⟩
    simp only [pdhgVar1Step_apply, pdhgPrimalStep_apply, hextrap, hacc, neg_add_cancel, smul_zero,
      sub_zero]

/-- Fixed-point characterization of the second modified PDHG scheme `pdhgVar2Step` (Section 4.5):
when $\tau_\lambda \ne 0$, $\tau_\gamma \ne 0$, and $1 + \varepsilon\tau_\lambda \ne 0$,
a regular pair $(\lambda, \gamma)$ with endpoints $\gamma(0) = p, \gamma(1) = q$ is a fixed point
of `pdhgVar2Step` on $[0, 1]$ if and only if it satisfies `IsPdhgEquilibrium φ ε α p q lam γ`. -/
theorem fixedPoint_pdhgVar2Step_iff_isPdhgEquilibrium {φ : ℝ³ → ℝ} {ε τLam τGam α : ℝ}
    (hτLam : τLam ≠ 0) (hτGam : τGam ≠ 0) (hden : 1 + ε * τLam ≠ 0)
    {p q : ℝ³} {lam : ℝ → ℝ} {γ : ℝ → ℝ³} (hp : γ 0 = p) (hq : γ 1 = q)
    (hlam : ContinuousOn lam (Set.Icc 0 1)) (hγ : ContDiffOn ℝ 2 γ (Set.Icc 0 1)) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (pdhgVar2Step φ ε τLam τGam α (lam, γ)).1 t = lam t ∧
        (pdhgVar2Step φ ε τLam τGam α (lam, γ)).2 t = γ t) ↔
      IsPdhgEquilibrium φ ε α p q lam γ := by
  rw [isPdhgEquilibrium_iff_multiplier_eq]
  refine ⟨fun hfix ↦ ⟨hp, hq, hlam, hγ, fun t ht ↦ ?_⟩, fun ⟨_, _, _, _, heq⟩ t ht ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hfix t ht
    simp only [pdhgVar2Step_apply, regDualStep_apply, pdhgVar2PrimalStep_apply,
      pdhgVar2ExtrapolatedDual_apply] at h1 h2
    have hphi : φ (γ t) = ε * lam t := by
      have hmul : lam t + τLam * φ (γ t) = (1 + ε * τLam) * lam t := by
        have h1' := congrArg ((1 + ε * τLam) * ·) h1
        rwa [← mul_assoc, mul_one_div_cancel hden, one_mul] at h1'
      have hmul' : τLam * (φ (γ t) - ε * lam t) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul').resolve_left hτLam)
    rw [h1, hphi, show (1 - α * ε) * lam t + α * (ε * lam t) = lam t by ring,
      sub_eq_self, smul_eq_zero, neg_add_eq_zero] at h2
    exact ⟨hphi, h2.resolve_left hτGam⟩
  · obtain ⟨hphi, hacc⟩ := heq t ht
    have h1 : regDualStep φ ε τLam lam γ t = lam t := by
      rw [regDualStep_apply, hphi]; field_simp [hden]
    refine ⟨h1, ?_⟩
    simp only [pdhgVar2Step_apply, pdhgVar2PrimalStep_apply, pdhgVar2ExtrapolatedDual_apply,
      h1, hphi, show (1 - α * ε) * lam t + α * (ε * lam t) = lam t by ring,
      hacc, neg_add_cancel, smul_zero, sub_zero]

/-! ### Remark 6: Verification of Assumption A on quadratic and signed-distance sphere models -/

/-- Quadratic unit-sphere level-set function $\varphi(x) = \frac{1}{2}(\|x\|^2 - 1)$ on
$\mathbb{R}^3$. -/
noncomputable def halfNormSqSubOne (x : ℝ³) : ℝ := (1 / 2 : ℝ) * (‖x‖ ^ 2 - 1)
lemma halfNormSqSubOne_def (x : ℝ³) :
    halfNormSqSubOne x = (1 / 2 : ℝ) * (‖x‖ ^ 2 - 1) := rfl
@[simp, grind =]
lemma halfNormSqSubOne_apply (x : ℝ³) :
    halfNormSqSubOne x = (1 / 2 : ℝ) * (‖x‖ ^ 2 - 1) := rfl

/-- The gradient of `halfNormSqSubOne` at any $x \in \mathbb{R}^3$ is $x$ (Remark 6). -/
@[simp]
theorem gradient_halfNormSqSubOne (x : ℝ³) : gradient halfNormSqSubOne x = x := by
  have hfd : HasFDerivAt halfNormSqSubOne (InnerProductSpace.toDual ℝ ℝ³ x) x := by
    have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (1 : ℝ)).const_mul (1 / 2 : ℝ)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply]
    ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

/-- The Fréchet derivative of `gradient halfNormSqSubOne` at any $x \in \mathbb{R}^3$ is the
identity operator $\mathrm{id}_{\mathbb{R}^3}$ (Remark 6). -/
@[simp]
theorem fderiv_gradient_halfNormSqSubOne (x : ℝ³) :
    fderiv ℝ (gradient halfNormSqSubOne) x = ContinuousLinearMap.id ℝ ℝ³ := by
  have heq : gradient halfNormSqSubOne = id := funext gradient_halfNormSqSubOne
  rw [heq, fderiv_id]

/-- Verification of Assumption A for $\varphi(x) = \frac{1}{2}(\|x\|^2 - 1)$ (Remark 6): for every
$0 < a \le 1/4$, `halfNormSqSubOne` satisfies `IsLevelSetTubeRegular halfNormSqSubOne a (1 - 2 * a)`
on $\Sigma = \{x \mid |\varphi(x)| \le a\}$. -/
theorem isLevelSetTubeRegular_halfNormSqSubOne {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 4) :
    IsLevelSetTubeRegular halfNormSqSubOne a (1 - 2 * a) := by
  have hC2 : ContDiff ℝ 2 halfNormSqSubOne := by
    rw [show halfNormSqSubOne = fun x : ℝ³ ↦ (1 / 2 : ℝ) * (‖x‖ ^ 2 - 1) from rfl]
    exact contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)
  refine isLevelSetTubeRegular_iff.mpr ⟨ha0, by linarith, hC2.contDiffOn, fun x hx ↦ ?_⟩
  have htube : |(1 / 2 : ℝ) * (‖x‖ ^ 2 - 1)| ≤ a := mem_closedTube_iff.mp hx
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htube
  have htube_le : |‖x‖ ^ 2 - 1| ≤ 2 * a := by linarith
  rw [abs_le] at htube_le
  have hnorm_sq : 1 - 2 * a ≤ ‖x‖ ^ 2 := by linarith [htube_le.1]
  refine ⟨by simpa using hnorm_sq, ?_⟩
  rw [← norm_fderiv_gradient_eq_norm_toEuclideanCLM_euclideanHessian hC2.contDiffAt,
    fderiv_gradient_halfNormSqSubOne]
  have hid_le : ‖ContinuousLinearMap.id ℝ ℝ³‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  nlinarith

/-- Verification of Assumption A for the signed distance function $\varphi(x) = \|x\| - 1$ of the
unit sphere (Remark 6): for every $0 < a \le 1/3$, `sphereSignedDist 1` satisfies
`IsLevelSetTubeRegular (sphereSignedDist 1) a 1` on $\Sigma = \{x \mid |\|x\| - 1| \le a\}$. -/
theorem isLevelSetTubeRegular_sphereSignedDist {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 3) :
    IsLevelSetTubeRegular (sphereSignedDist 1) a 1 := by
  have hne : ∀ x ∈ closedTube (sphereSignedDist 1) a, x ≠ (0 : ℝ³) := fun x hx h0 ↦ by
    have ht := mem_closedTube_iff.mp hx
    rw [sphereSignedDist_apply, h0, norm_zero, zero_sub, abs_neg, abs_one] at ht
    linarith
  have hC2 : ∀ x ∈ closedTube (sphereSignedDist 1) a, ContDiffAt ℝ 2 (sphereSignedDist 1) x :=
    fun x hx ↦ (contDiffAt_norm ℝ (hne x hx)).sub contDiffAt_const
  refine isLevelSetTubeRegular_iff.mpr
    ⟨ha0, zero_lt_one, fun x hx ↦ (hC2 x hx).contDiffWithinAt, fun x hx ↦ ?_⟩
  have hx0 := hne x hx
  have ht := mem_closedTube_iff.mp hx
  rw [sphereSignedDist_apply, abs_le] at ht
  have hx_lb : 1 - a ≤ ‖x‖ := by linarith [ht.1]
  have hx_pos : 0 < ‖x‖ := by linarith
  have heik : ‖gradient (sphereSignedDist 1) x‖ = 1 :=
    (isEikonalOn_sphereSignedDist 1).2 x hx0
  refine ⟨by rw [heik, one_pow], ?_⟩
  rw [← norm_fderiv_gradient_eq_norm_toEuclideanCLM_euclideanHessian (hC2 x hx)]
  have hop : ‖fderiv ℝ (gradient (sphereSignedDist 1)) x‖ ≤ ‖x‖⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (norm_nonneg x)) fun v ↦ ?_
    rw [fderiv_gradient_sphereSignedDist 1 hx0 v, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg x))
    set n : ℝ³ := ‖x‖⁻¹ • x
    have hn1 : ‖n‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ hx_pos.ne']
    have hproj_sq : ‖v - ⟪n, v⟫_ℝ • n‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hn1, mul_one, sq_abs,
        real_inner_smul_right, real_inner_comm]
      nlinarith [sq_nonneg ⟪n, v⟫_ℝ]
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hproj_sq
  have hdiv : 2 * a * ‖x‖⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hx_pos]
    linarith
  nlinarith

/-- Verification of Assumption A for the signed distance function $\varphi(x) = 1 - \|x\|$ of the
unit sphere with the exact sign of Remark 6 (`l. 674`): for every $0 < a \le 1/3$,
`fun x : ℝ³ ↦ 1 - ‖x‖` satisfies `IsLevelSetTubeRegular (fun x : ℝ³ ↦ 1 - ‖x‖) a 1` on
$\Sigma = \{x \mid |1 - \|x\|| \le a\}$. -/
theorem isLevelSetTubeRegular_oneSubNorm {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 3) :
    IsLevelSetTubeRegular (fun x : ℝ³ ↦ 1 - ‖x‖) a 1 := by
  obtain ⟨_, _, hC2_s, hreg_s⟩ :=
    isLevelSetTubeRegular_iff.mp (isLevelSetTubeRegular_sphereSignedDist ha0 ha1)
  have hfun : (fun x : ℝ³ ↦ 1 - ‖x‖) = fun x ↦ -sphereSignedDist 1 x :=
    funext fun x ↦ by simp [sphereSignedDist_apply]
  have htube : closedTube (fun x : ℝ³ ↦ 1 - ‖x‖) a = closedTube (sphereSignedDist 1) a := by
    ext x
    simp [mem_closedTube_iff, sphereSignedDist_apply, abs_sub_comm]
  have hC2 : ContDiffOn ℝ 2 (fun x : ℝ³ ↦ 1 - ‖x‖) (closedTube (fun x : ℝ³ ↦ 1 - ‖x‖) a) := by
    rw [htube, hfun]
    exact hC2_s.neg
  refine isLevelSetTubeRegular_iff.mpr ⟨ha0, zero_lt_one, hC2, fun x hx ↦ ?_⟩
  have hxs : x ∈ closedTube (sphereSignedDist 1) a := htube ▸ hx
  have hx0 : x ≠ (0 : ℝ³) := fun h0 ↦ by
    have ht := mem_closedTube_iff.mp hxs
    rw [sphereSignedDist_apply, h0, norm_zero, zero_sub, abs_neg, abs_one] at ht
    linarith
  have hC2_at_s : ContDiffAt ℝ 2 (sphereSignedDist 1) x :=
    (contDiffAt_norm ℝ hx0).sub contDiffAt_const
  have hC2_at : ContDiffAt ℝ 2 (fun y : ℝ³ ↦ 1 - ‖y‖) x := by
    rw [hfun]
    exact hC2_at_s.neg
  have hgrad_at : ∀ y : ℝ³, y ≠ 0 →
      gradient (fun z : ℝ³ ↦ 1 - ‖z‖) y = -gradient (sphereSignedDist 1) y := fun y hy ↦ by
    have hds : DifferentiableAt ℝ (sphereSignedDist 1) y :=
      ((contDiffAt_norm ℝ (n := 2) hy).sub contDiffAt_const).differentiableAt (by norm_num)
    have hdg : HasGradientAt (fun z : ℝ³ ↦ 1 - ‖z‖) (-gradient (sphereSignedDist 1) y) y := by
      rw [hfun, hasGradientAt_iff_hasFDerivAt, map_neg]
      exact hds.hasGradientAt.hasFDerivAt.neg
    exact hdg.gradient
  have hgrad_ev :
      gradient (fun z : ℝ³ ↦ 1 - ‖z‖) =ᶠ[𝓝 x] fun y ↦ -gradient (sphereSignedDist 1) y := by
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy using hgrad_at y hy
  have hfderiv_eq :
      fderiv ℝ (gradient (fun y : ℝ³ ↦ 1 - ‖y‖)) x =
        -fderiv ℝ (gradient (sphereSignedDist 1)) x := by
    rw [hgrad_ev.fderiv_eq]
    let L := (InnerProductSpace.toDual ℝ ℝ³).symm.toLinearIsometry.toContinuousLinearMap
    have hdiff_g : DifferentiableAt ℝ (gradient (sphereSignedDist 1)) x :=
      (L.contDiff.contDiffAt.comp x
        (hC2_at_s.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
    exact hdiff_g.hasFDerivAt.neg.fderiv
  have hnorm_grad : ‖gradient (fun y : ℝ³ ↦ 1 - ‖y‖) x‖ = ‖gradient (sphereSignedDist 1) x‖ := by
    rw [hgrad_at x hx0, norm_neg]
  have hnorm_hess :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanHessian (fun y : ℝ³ ↦ 1 - ‖y‖) x)‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanHessian (sphereSignedDist 1) x)‖ := by
    rw [← norm_fderiv_gradient_eq_norm_toEuclideanCLM_euclideanHessian hC2_at,
      ← norm_fderiv_gradient_eq_norm_toEuclideanCLM_euclideanHessian hC2_at_s,
      hfderiv_eq, norm_neg]
  obtain ⟨h1, h2⟩ := hreg_s x hxs
  exact ⟨by simpa only [hnorm_grad] using h1, by simpa only [hnorm_hess] using h2⟩

/-- Witness on the unit sphere $\{\|x\| - 1 = 0\} \subseteq \mathbb{R}^3$ showing that
$\langle \nabla\varphi(x), v\rangle^2 < \|\nabla\varphi(x)\|^2 \|v\|^2$ whenever $v \perp x$ is
nonzero (Section 3.3, proof of Theorem 5, `l. 592`). -/
theorem sphere_tangential_inner_gradient_sq_lt :
    let x := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let v := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    x ∈ levelSet (sphereSignedDist 1) 0 ∧
      ⟪gradient (sphereSignedDist 1) x, v⟫_ℝ ^ 2 <
        ‖gradient (sphereSignedDist 1) x‖ ^ 2 * ‖v‖ ^ 2 := by
  intro x v
  have hx_norm : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [x]
  have hv_norm : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [v]
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx_norm
  have hgrad : gradient (sphereSignedDist 1) x = x := by
    rw [gradient_sphereSignedDist 1 hx0, hx_norm, inv_one, one_smul]
  have hinner : ⟪x, v⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [x, v]
  refine ⟨by simp [hx_norm], ?_⟩
  rw [hgrad, hinner, hx_norm, hv_norm]
  norm_num

end Papers.arxiv_2601_23244
