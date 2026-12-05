module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisio Juvenal Muchave, Pedro Henrique
   Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić, "Extremum Seeking Control for Wave-PDE
   Actuation with Distributed Effects", arXiv:2601.02607v1, https://arxiv.org/abs/2601.02607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02607.LyapunovStability

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Exponential Stability and Solution Uniqueness of the Averaged Closed-Loop System

Formalization under standard Lean axioms of the exponential stability and solution uniqueness
results in Section 3.1 (`\eqref{eq:V1dot}`, `\eqref{eq:34}`, Lemma 2 `\label{Lema:2}`),
Section 3.2 (`\eqref{eq:output4}`), and Section 5 (`\ref{sec:results}`) of Muchave, Coutinho,
Oliveira, and Krstić (`arXiv:2601.02607v1`), *Extremum Seeking Control for Wave-PDE Actuation with
Distributed Effects*:
- Differential dissipation and exponential decay (`\eqref{eq:V1dot}`, `\eqref{eq:34}`):
  `hasDerivAt_lyapunovEnergyE`, `hasDerivAt_lyapunovV_le`, `lyapunovV_exp_decay`, and
  `stateEnergyOmega_exp_decay`.
- Uniqueness of classical solutions of the closed-loop backstepping PDE–ODE system
  (`Lemma 2`): `unique_classical_ideal_closedLoop`.
- Exponential stability of the averaged closed-loop system (`\eqref{eq:output4}`):
  `averagedStateEnergyOmega_exp_decay`.
- Admissibility of the Section 5 simulation parameter set (`\ref{sec:results}`):
  `section5_simulation_params_valid`.

## Main declarations

- `Papers.arxiv_2601_02607.hasDerivAt_lyapunovEnergyE`,
  `Papers.arxiv_2601_02607.hasDerivAt_lyapunovV_le`:
  exact wave-energy dissipation identity and differential inequality $\dot{V}(t) \le -\rho V(t)$
  (`\eqref{eq:V1dot}`).
- `Papers.arxiv_2601_02607.lyapunovV_exp_decay`,
  `Papers.arxiv_2601_02607.stateEnergyOmega_exp_decay`:
  exponential decay of $V(t)$ and $\Omega(t)$ (`\eqref{eq:34}`).
- `Papers.arxiv_2601_02607.unique_classical_ideal_closedLoop`:
  uniqueness of classical solutions of the closed-loop system (`Lemma 2`).
- `Papers.arxiv_2601_02607.averagedStateEnergyOmega_exp_decay`:
  exponential stability of the averaged closed-loop system (`\eqref{eq:output4}`).
- `Papers.arxiv_2601_02607.section5_simulation_params_valid`:
  admissibility of the Section 5 simulation parameters (`\ref{sec:results}`).

## Source correspondence

- `SCL_two_column_template.tex` (`arXiv:2601.02607v1`):
  Section 3.1 (`\label{Lema:2}`, `\eqref{eq:V1dot}`, `\eqref{eq:34}`), Section 3.2
  (`\eqref{eq:output4}`), and Section 5 (`\ref{sec:results}`).

## Formalization Notes

- Differentiates `lyapunovEnergyE` with the repaired cross-term weight $(y - 2D)$ (instead of
  $(y - 2)$ in `\eqref{eq:64}`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_02607

open MeasureTheory Set Filter Topology
open scoped Interval

noncomputable section

/-! ### Section 1: Lyapunov Time Derivative and Exponential Decay -/

private theorem mul_exp_le_of_hasDerivAt_le {f : ℝ → ℝ} {ρ : ℝ}
    (hCont : ContinuousOn f (Ici (0 : ℝ)))
    (hDeriv : ∀ s > 0, HasDerivAt f (deriv f s) s ∧ deriv f s ≤ -ρ * f s)
    {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ f 0 * Real.exp (-ρ * t) := by
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (ρ * s) * f s
  have hPhiCont : ContinuousOn Φ (Ici (0 : ℝ)) :=
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (ρ * s)).continuousOn).mul hCont
  have hPhiDiff : ∀ s ∈ interior (Ici (0 : ℝ)),
      HasDerivAt Φ (Real.exp (ρ * s) * (ρ * f s + deriv f s)) s := fun s hs ↦ by
    have hsPos : 0 < s := by rwa [interior_Ici, mem_Ioi] at hs
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (ρ * r)) (Real.exp (ρ * s) * ρ) s :=
      (Real.hasDerivAt_exp (ρ * s)).comp s (hasDerivAt_const_mul ρ)
    exact (he.mul (hDeriv s hsPos).1).congr_deriv (by ring)
  have hAnti : AntitoneOn Φ (Ici (0 : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hPhiCont
      (fun s hs ↦ (hPhiDiff s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hsPos : 0 < s := by rwa [interior_Ici, mem_Ioi] at hs
        rw [(hPhiDiff s hs).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [(hDeriv s hsPos).2]))
  have hLe0 : Φ t ≤ Φ 0 := hAnti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  dsimp only [Φ] at hLe0; rw [mul_zero, Real.exp_zero, one_mul] at hLe0
  calc
    f t = (Real.exp (ρ * t) * f t) * Real.exp (-ρ * t) := by
      rw [mul_assoc, mul_comm (f t), ← mul_assoc, ← Real.exp_add,
        show ρ * t + -ρ * t = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ f 0 * Real.exp (-ρ * t) := mul_le_mul_of_nonneg_right hLe0 (Real.exp_pos _).le

/-- Closed-form exponential decay $Z(t) = Z(0) e^{-\lambda t}$ for $t \ge 0$ (`\eqref{eq:37}`). -/
private theorem backsteppingZ_eq_mul_exp {D c₀ KBar : ℝ} (hD : 0 ≤ D)
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u)) {t : ℝ} (ht : 0 ≤ t) :
    backsteppingZ D c₀ ϑ u t = backsteppingZ D c₀ ϑ u 0 * Real.exp (-(-D * KBar) * t) := by
  set lam : ℝ := -D * KBar
  have hCont : ContinuousOn (backsteppingZ D c₀ ϑ u) (Ici (0 : ℝ)) := fun s hs ↦
    (hasDerivAt_backsteppingZ hD hSys hSmooth hs).continuousAt.continuousWithinAt
  have hPos := mul_exp_le_of_hasDerivAt_le (ρ := lam) hCont (fun s hs ↦ by
    have hd := hasDerivAt_backsteppingZ hD hSys hSmooth hs.le
    exact ⟨hd.deriv ▸ hd, by rw [hd.deriv]⟩) ht
  have hNeg := mul_exp_le_of_hasDerivAt_le (ρ := lam) hCont.neg (fun s hs ↦ by
    have hd := (hasDerivAt_backsteppingZ hD hSys hSmooth hs.le).neg
    refine ⟨hd.deriv ▸ hd, ?_⟩
    rw [hd.deriv]; dsimp only [Pi.neg_apply, lam]; linarith) ht
  dsimp only [Pi.neg_apply] at hNeg
  exact le_antisymm hPos (by linarith)

private lemma hasDerivAt_pair_left (y t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (z, t)) ((1 : ℝ), (0 : ℝ)) y :=
  (hasDerivAt_id y).prodMk (hasDerivAt_const y t)

private lemma hasDerivAt_pair_right (y t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (y, s)) ((0 : ℝ), (1 : ℝ)) t :=
  (hasDerivAt_const t y).prodMk (hasDerivAt_id t)

private lemma hasDerivAt_fst_of_contDiff1 {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (y τ : ℝ) :
    HasDerivAt (fun z ↦ g z τ) (deriv (fun z ↦ g z τ) y) y :=
  (((hg.differentiable (by decide)).comp
    (differentiable_id.prodMk (differentiable_const τ))).differentiableAt).hasDerivAt

private lemma hasDerivAt_snd_of_contDiff1 {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (y τ : ℝ) :
    HasDerivAt (fun r ↦ g y r) (deriv (fun r ↦ g y r) τ) τ :=
  (((hg.differentiable (by decide)).comp
    ((differentiable_const y).prodMk differentiable_id)).differentiableAt).hasDerivAt

private lemma contDiff_fderiv_dir {f : ℝ × ℝ → ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m + 1) f) (v : ℝ × ℝ) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ fderiv ℝ f p v) :=
  ((hf.fderiv_right (m := m) (by exact_mod_cast le_rfl)).clm_apply contDiff_const)

private lemma continuous_deriv_fst_of_contDiff2 {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (t : ℝ) :
    Continuous fun y ↦ deriv (fun z ↦ g z t) y := by
  have heq : (fun y ↦ deriv (fun z ↦ g z t) y) =
      fun y ↦ fderiv ℝ (Function.uncurry g) (y, t) (1, 0) := funext fun y ↦ by
    change deriv (Function.uncurry g ∘ fun z ↦ (z, t)) y = _
    exact ((hg.differentiable (by decide) (y, t)).hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_pair_left y t)).deriv
  rw [heq]; exact (contDiff_fderiv_dir (m := 1) hg (1, 0)).continuous.comp
    (continuous_id.prodMk continuous_const)

/-- Differentiation under the integral sign for globally $C^1$ integrands. -/
private theorem hasDerivAt_integral_of_contDiff1 {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (a b t : ℝ) :
    HasDerivAt (fun s ↦ ∫ y in a..b, g y s) (∫ y in a..b, deriv (fun s ↦ g y s) t) t := by
  have hgSwap : ContDiff ℝ 1 (Function.uncurry fun s y ↦ g y s) :=
    hg.comp (contDiff_snd.prodMk contDiff_fst)
  have hIntDeriv := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun s y ↦ g y s) (x₀ := t) (u := univ) Filter.univ_mem
    (a := a) (b := b) hgSwap.contDiffOn).hasDerivAt
  have hFderivInt : IntervalIntegrable (fun y ↦ fderiv ℝ (fun s ↦ g y s) t) volume a b := by
    have heq : (fun y ↦ fderiv ℝ (fun s ↦ g y s) t) =
        fun y ↦ (fderiv ℝ (Function.uncurry g) (y, t)).comp
          (ContinuousLinearMap.inr ℝ ℝ ℝ) := funext fun y ↦
      ((hg.differentiable (by decide) (y, t)).hasFDerivAt.comp t
        ((hasFDerivAt_const y t).prodMk (hasFDerivAt_id t))).fderiv
    rw [heq]
    exact (((hg.fderiv_right (m := 0) le_rfl).continuous.comp
      (continuous_id.prodMk (continuous_const (y := t)))).clm_comp
      continuous_const).intervalIntegrable a b
  have hEval : (∫ y in a..b, fderiv ℝ (fun s ↦ g y s) t) 1 =
      ∫ y in a..b, deriv (fun s ↦ g y s) t := by
    have hpt : ∀ y, (fderiv ℝ (fun s ↦ g y s) t) 1 = deriv (fun s ↦ g y s) t := fun y ↦
      (hasDerivAt_snd_of_contDiff1 hg y t).deriv.symm
    simp only [intervalIntegral, sub_apply,
      ContinuousLinearMap.integral_apply hFderivInt.1,
      ContinuousLinearMap.integral_apply hFderivInt.2, hpt]
  rwa [hEval] at hIntDeriv

/-- Symmetry of mixed second partial derivatives for $C^2$ functions on $\mathbb{R}^2$. -/
private theorem deriv_x_dt_comm_of_contDiff2 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x t : ℝ) :
    deriv (fun z ↦ deriv (fun s ↦ f (z, s)) t) x =
      deriv (fun s ↦ deriv (fun z ↦ f (z, s)) x) t := by
  have hsymm : IsSymmSndFDerivAt ℝ f (x, t) := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have hdt : ∀ z, deriv (fun s ↦ f (z, s)) t = fderiv ℝ f (z, t) (0, 1) := fun z ↦ by
    change deriv (f ∘ fun s ↦ (z, s)) t = _
    exact ((hf.differentiable (by decide) (z, t)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pair_right z t)).deriv
  have hdx : ∀ s, deriv (fun z ↦ f (z, s)) x = fderiv ℝ f (x, s) (1, 0) := fun s ↦ by
    change deriv (f ∘ fun z ↦ (z, s)) x = _
    exact ((hf.differentiable (by decide) (x, s)).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_pair_left x s)).deriv
  have hd1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) le_rfl
  have h1 : HasDerivAt (fun z ↦ fderiv ℝ f (z, t) (0, 1))
      (fderiv ℝ (fderiv ℝ f) (x, t) (1, 0) (0, 1)) x := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
        (x, t) (hd1.differentiable (by decide) (x, t)).hasFDerivAt).comp_hasDerivAt x
        (hasDerivAt_pair_left x t)
  have h2 : HasDerivAt (fun s ↦ fderiv ℝ f (x, s) (1, 0))
      (fderiv ℝ (fderiv ℝ f) (x, t) (0, 1) (1, 0)) t := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
        (x, t) (hd1.differentiable (by decide) (x, t)).hasFDerivAt).comp_hasDerivAt t
        (hasDerivAt_pair_right x t)
  simp_rw [hdt, hdx]; rw [h1.deriv, h2.deriv, hsymm.eq (1, 0) (0, 1)]

/-- Integration by parts identity
$\int_0^D (y - 2D) f'(y) f(y)\,dy = -\frac{D}{2} f(D)^2 + D f(0)^2 -
\frac{1}{2} \int_0^D f(y)^2\,dy$. -/
private theorem integral_weighted_deriv_mul_self {D : ℝ} (hD : 0 ≤ D) {f : ℝ → ℝ}
    (hfCont : Continuous f) (hf'Cont : Continuous (deriv f))
    (hfDeriv : ∀ y, HasDerivAt f (deriv f y) y) :
    (∫ y in (0 : ℝ)..D, (y - 2 * D) * deriv f y * f y) =
      -(D / 2) * f D ^ 2 + D * f 0 ^ 2 - (1 / 2) * ∫ y in (0 : ℝ)..D, f y ^ 2 := by
  have hcongr : (∫ y in (0 : ℝ)..D, (y - 2 * D) * deriv f y * f y) =
      ∫ y in (0 : ℝ)..D, ((y - 2 * D) * f y) * deriv f y :=
    intervalIntegral.integral_congr fun y _ ↦ by ring
  have huDeriv : ∀ y, HasDerivAt (fun z ↦ (z - 2 * D) * f z)
      (f y + (y - 2 * D) * deriv f y) y := fun y ↦
    (((hasDerivAt_id y).sub_const (2 * D)).mul (hfDeriv y)).congr_deriv (by simp)
  have hu'Cont : Continuous fun y ↦ f y + (y - 2 * D) * deriv f y :=
    hfCont.add ((continuous_id.sub continuous_const).mul hf'Cont)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y _ ↦ huDeriv y) (fun y _ ↦ hfDeriv y)
    (hu'Cont.intervalIntegrable 0 D) (hf'Cont.intervalIntegrable 0 D)
  have hi1 : IntervalIntegrable (fun y ↦ f y ^ 2) volume 0 D :=
    (hfCont.pow 2).intervalIntegrable 0 D
  have hi2 : IntervalIntegrable (fun y ↦ ((y - 2 * D) * f y) * deriv f y) volume 0 D :=
    (((continuous_id.sub continuous_const).mul hfCont).mul hf'Cont).intervalIntegrable 0 D
  have hsplit : (∫ y in (0 : ℝ)..D, (f y + (y - 2 * D) * deriv f y) * f y) =
      (∫ y in (0 : ℝ)..D, f y ^ 2) +
        ∫ y in (0 : ℝ)..D, ((y - 2 * D) * f y) * deriv f y := by
    rw [show (fun y ↦ (f y + (y - 2 * D) * deriv f y) * f y) =
          fun y ↦ f y ^ 2 + ((y - 2 * D) * f y) * deriv f y from funext fun y ↦ by ring,
      intervalIntegral.integral_add hi1 hi2]
  have _ := hD; rw [hcongr]; rw [hsplit] at hibp; linarith

/-- Global $C^2$ surrogate models matching $\partial_x w$ and $\partial_t w$ on
$[0, D] \times [0, \infty)$ for $C^3$ closed-loop states. -/
private theorem exists_smooth_backsteppingW_models {D c₀ KBar : ℝ} (hD : 0 ≤ D)
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 3 (Function.uncurry u)) :
    ∃ (wxM wtM : ℝ → ℝ → ℝ),
      ContDiff ℝ 2 (Function.uncurry wxM) ∧
      ContDiff ℝ 2 (Function.uncurry wtM) ∧
      (∀ y : ℝ, ∀ τ ≥ 0, deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z τ) y = wxM y τ) ∧
      (∀ y ∈ Icc (0 : ℝ) D, ∀ τ ≥ 0,
        deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) τ = wtM y τ) ∧
      (∀ y ∈ Icc (0 : ℝ) D, ∀ τ ≥ 0,
        deriv (fun s ↦ wxM y s) τ = deriv (fun z ↦ wtM z τ) y) ∧
      (∀ y ∈ Icc (0 : ℝ) D, ∀ τ ≥ 0,
        deriv (fun s ↦ wtM y s) τ = deriv (fun z ↦ wxM z τ) y) := by
  have hSmooth2 : ContDiff ℝ 2 (Function.uncurry u) := hSmooth.of_le (by decide)
  set lam : ℝ := -D * KBar
  set Z₀ : ℝ := backsteppingZ D c₀ ϑ u 0
  let zM : ℝ → ℝ := fun τ ↦ Z₀ * Real.exp (-lam * τ)
  let uxM : ℝ → ℝ → ℝ := fun y τ ↦ deriv (fun z ↦ u z τ) y
  let utM : ℝ → ℝ → ℝ := fun y τ ↦ deriv (fun s ↦ u y s) τ
  have huxSmooth : ContDiff ℝ 2 (Function.uncurry uxM) := by
    have heq : Function.uncurry uxM =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (1, 0) := funext fun p ↦ by
      change deriv (Function.uncurry u ∘ fun z ↦ (z, p.2)) p.1 = _
      exact ((hSmooth.differentiable (by decide) p).hasFDerivAt.comp_hasDerivAt p.1
        (hasDerivAt_pair_left p.1 p.2)).deriv
    rw [heq]; exact contDiff_fderiv_dir (m := 2) hSmooth (1, 0)
  have hutSmooth : ContDiff ℝ 2 (Function.uncurry utM) := by
    have heq : Function.uncurry utM =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (0, 1) := funext fun p ↦ by
      change deriv (Function.uncurry u ∘ fun s ↦ (p.1, s)) p.2 = _
      exact ((hSmooth.differentiable (by decide) p).hasFDerivAt.comp_hasDerivAt p.2
        (hasDerivAt_pair_right p.1 p.2)).deriv
    rw [heq]; exact contDiff_fderiv_dir (m := 2) hSmooth (0, 1)
  have hux1 : ContDiff ℝ 1 (Function.uncurry uxM) := huxSmooth.of_le (by decide)
  have hut1 : ContDiff ℝ 1 (Function.uncurry utM) := hutSmooth.of_le (by decide)
  have hzMSmooth : ContDiff ℝ 2 zM := by dsimp only [zM]; fun_prop
  have hGammaSmooth : ContDiff ℝ 3 (backsteppingGamma D c₀ KBar) := by
    rw [backsteppingGamma_def, backsteppingR_def]; fun_prop
  have hGamma'Smooth : ContDiff ℝ 2 (deriv (backsteppingGamma D c₀ KBar)) := by
    have hfn : deriv (backsteppingGamma D c₀ KBar) = fun y ↦
        KBar * (-D * KBar) *
            (Real.exp ((-D * KBar) * y) - backsteppingR c₀ * Real.exp (-(-D * KBar) * y)) /
          (Real.exp ((-D * KBar) * D) + backsteppingR c₀ * Real.exp (-(-D * KBar) * D)) :=
      funext (deriv_backsteppingGamma D c₀ KBar)
    rw [hfn, backsteppingR_def]; fun_prop
  let wxM : ℝ → ℝ → ℝ := fun y τ ↦
    uxM y τ - deriv (backsteppingGamma D c₀ KBar) y * zM τ + c₀ * utM y τ
  let wtM : ℝ → ℝ → ℝ := fun y τ ↦
    utM y τ + lam * backsteppingGamma D c₀ KBar y * zM τ + c₀ * uxM y τ
  have hwxSmooth : ContDiff ℝ 2 (Function.uncurry wxM) := by
    change ContDiff ℝ 2 fun p : ℝ × ℝ ↦
      Function.uncurry uxM p - deriv (backsteppingGamma D c₀ KBar) p.1 * zM p.2 +
        c₀ * Function.uncurry utM p
    exact (huxSmooth.sub ((hGamma'Smooth.comp contDiff_fst).mul (hzMSmooth.comp contDiff_snd))).add
      (contDiff_const.mul hutSmooth)
  have hwtSmooth : ContDiff ℝ 2 (Function.uncurry wtM) := by
    change ContDiff ℝ 2 fun p : ℝ × ℝ ↦
      Function.uncurry utM p + lam * backsteppingGamma D c₀ KBar p.1 * zM p.2 +
        c₀ * Function.uncurry uxM p
    exact (hutSmooth.add
      ((contDiff_const.mul ((hGammaSmooth.of_le (by decide)).comp contDiff_fst)).mul
        (hzMSmooth.comp contDiff_snd))).add (contDiff_const.mul huxSmooth)
  have hzDeriv : ∀ τ, HasDerivAt zM (-lam * zM τ) τ := fun τ ↦ by
    dsimp only [zM]
    exact (((Real.hasDerivAt_exp (-lam * τ)).comp τ
      (hasDerivAt_const_mul (-lam))).const_mul Z₀).congr_deriv (by ring)
  refine ⟨wxM, wtM, hwxSmooth, hwtSmooth, ?_, ?_, ?_, ?_⟩
  · intro y τ hτ
    rw [deriv_backsteppingW_x D c₀ KBar ϑ hSmooth2 y τ,
      backsteppingZ_eq_mul_exp hD hSys hSmooth2 hτ]
  · intro y hy τ hτ
    rw [deriv_backsteppingW_t hSys hSmooth2 hy hτ, backsteppingZ_eq_mul_exp hD hSys hSmooth2 hτ]
  · intro y hy τ hτ
    have h1 : HasDerivAt (fun r ↦ wxM y r)
        (deriv (fun r ↦ uxM y r) τ - deriv (backsteppingGamma D c₀ KBar) y * (-lam * zM τ) +
          c₀ * deriv (fun r ↦ utM y r) τ) τ :=
      ((hasDerivAt_snd_of_contDiff1 hux1 y τ).sub ((hzDeriv τ).const_mul _)).add
        ((hasDerivAt_snd_of_contDiff1 hut1 y τ).const_mul c₀)
    have h2 : HasDerivAt (fun z ↦ wtM z τ)
        (deriv (fun z ↦ utM z τ) y + lam * deriv (backsteppingGamma D c₀ KBar) y * zM τ +
          c₀ * deriv (fun z ↦ uxM z τ) y) y := by
      have hb : HasDerivAt (fun z ↦ lam * backsteppingGamma D c₀ KBar z * zM τ)
          (lam * deriv (backsteppingGamma D c₀ KBar) y * zM τ) y :=
        (((hasDerivAt_backsteppingGamma D c₀ KBar y).congr_deriv
          (deriv_backsteppingGamma D c₀ KBar y).symm).const_mul lam).mul_const (zM τ)
      exact ((hasDerivAt_fst_of_contDiff1 hut1 y τ).add hb).add
        ((hasDerivAt_fst_of_contDiff1 hux1 y τ).const_mul c₀)
    have hcomm : deriv (fun r ↦ uxM y r) τ = deriv (fun z ↦ utM z τ) y := by
      change deriv (fun r ↦ deriv (fun z ↦ Function.uncurry u (z, r)) y) τ =
        deriv (fun z ↦ deriv (fun r ↦ Function.uncurry u (z, r)) τ) y
      exact (deriv_x_dt_comm_of_contDiff2 hSmooth2 y τ).symm
    have hwave : deriv (fun r ↦ utM y r) τ = deriv (fun z ↦ uxM z τ) y :=
      hSys.wave_eq y hy τ hτ
    rw [h1.deriv, h2.deriv, hcomm, hwave]; ring
  · intro y hy τ hτ
    have h1 : HasDerivAt (fun r ↦ wtM y r)
        (deriv (fun r ↦ utM y r) τ + lam * backsteppingGamma D c₀ KBar y * (-lam * zM τ) +
          c₀ * deriv (fun r ↦ uxM y r) τ) τ :=
      ((hasDerivAt_snd_of_contDiff1 hut1 y τ).add ((hzDeriv τ).const_mul _)).add
        ((hasDerivAt_snd_of_contDiff1 hux1 y τ).const_mul c₀)
    have h2 : HasDerivAt (fun z ↦ wxM z τ)
        (deriv (fun z ↦ uxM z τ) y - deriv (deriv (backsteppingGamma D c₀ KBar)) y * zM τ +
          c₀ * deriv (fun z ↦ utM z τ) y) y := by
      have hb : HasDerivAt (fun z ↦ deriv (backsteppingGamma D c₀ KBar) z * zM τ)
          (deriv (deriv (backsteppingGamma D c₀ KBar)) y * zM τ) y :=
        ((hasDerivAt_deriv_backsteppingGamma D c₀ KBar y).congr_deriv
          (deriv_deriv_backsteppingGamma D c₀ KBar y).symm).mul_const (zM τ)
      exact ((hasDerivAt_fst_of_contDiff1 hux1 y τ).sub hb).add
        ((hasDerivAt_fst_of_contDiff1 hut1 y τ).const_mul c₀)
    have hcomm : deriv (fun r ↦ uxM y r) τ = deriv (fun z ↦ utM z τ) y := by
      change deriv (fun r ↦ deriv (fun z ↦ Function.uncurry u (z, r)) y) τ =
        deriv (fun z ↦ deriv (fun r ↦ Function.uncurry u (z, r)) τ) y
      exact (deriv_x_dt_comm_of_contDiff2 hSmooth2 y τ).symm
    have hwave : deriv (fun r ↦ utM y r) τ = deriv (fun z ↦ uxM z τ) y :=
      hSys.wave_eq y hy τ hτ
    rw [h1.deriv, h2.deriv, deriv_deriv_backsteppingGamma, hcomm, hwave]; ring

/-- Exact time derivative of the repaired wave-PDE energy functional `lyapunovEnergyE` along
$w = \text{backsteppingW } D\ c_0\ \overline{K}\ \vartheta\ u$:
$$\dot{E}(t) = -\frac{\delta}{2}(\|\partial_x w(t)\|^2 + \|\partial_t w(t)\|^2)
  - \big(c_0 - \delta D(1 + c_0^2)\big)\,\partial_t w(0, t)^2
  - \frac{\delta D}{2}\,\partial_x w(D, t)^2.$$ -/
theorem hasDerivAt_lyapunovEnergyE {D c₀ KBar : ℝ}
    (hParams : IsAdmissibleBacksteppingParams D c₀ KBar) (δ : ℝ)
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 3 (Function.uncurry u))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lyapunovEnergyE D δ (backsteppingW D c₀ KBar ϑ u))
      (-(δ / 2) *
          ((∫ y in (0 : ℝ)..D, deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y ^ 2) +
            (∫ y in (0 : ℝ)..D, deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t ^ 2)) -
        (c₀ - δ * D * (1 + c₀ ^ 2)) *
          deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u 0 s) t ^ 2 -
        (δ * D / 2) * deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) D ^ 2) t := by
  rcases hParams with ⟨hD, _, hc1, _, hDenom⟩
  have hSmooth2 : ContDiff ℝ 2 (Function.uncurry u) := hSmooth.of_le (by decide)
  obtain ⟨wxM, wtM, hwxSmooth, hwtSmooth, hwxEq, hwtEq, hWaveCross1, hWaveCross2⟩ :=
    exists_smooth_backsteppingW_models hD.le hSys hSmooth
  have hwx1 : ContDiff ℝ 1 (Function.uncurry wxM) := hwxSmooth.of_le (by decide)
  have hwt1 : ContDiff ℝ 1 (Function.uncurry wtM) := hwtSmooth.of_le (by decide)
  have huIcc : [[(0 : ℝ), D]] = Icc (0 : ℝ) D := uIcc_of_le hD.le
  let modelE : ℝ → ℝ := fun τ ↦
    (1 / 2) * ((∫ y in (0 : ℝ)..D, wxM y τ ^ 2) + (∫ y in (0 : ℝ)..D, wtM y τ ^ 2)) +
      δ * ∫ y in (0 : ℝ)..D, (y - 2 * D) * wxM y τ * wtM y τ
  have hModelEq : lyapunovEnergyE D δ (backsteppingW D c₀ KBar ϑ u) =ᶠ[𝓝 t] modelE := by
    refine Filter.Eventually.mono (Ioi_mem_nhds ht) fun τ (hτ : 0 < τ) ↦ ?_
    rw [lyapunovEnergyE_apply]; dsimp only [modelE]
    congr 1
    · congr 1; congr 1
      · exact intervalIntegral.integral_congr fun y _ ↦ by rw [hwxEq y τ hτ.le]
      · exact intervalIntegral.integral_congr fun y hy ↦ by rw [hwtEq y (huIcc ▸ hy) τ hτ.le]
    · congr 1; exact intervalIntegral.integral_congr fun y hy ↦ by
        rw [hwxEq y τ hτ.le, hwtEq y (huIcc ▸ hy) τ hτ.le]
  have hd1 := hasDerivAt_integral_of_contDiff1 (g := fun y τ ↦ wxM y τ ^ 2) (hwx1.pow 2) 0 D t
  have hd2 := hasDerivAt_integral_of_contDiff1 (g := fun y τ ↦ wtM y τ ^ 2) (hwt1.pow 2) 0 D t
  have hCrossSmooth : ContDiff ℝ 1
      (Function.uncurry fun y τ ↦ (y - 2 * D) * wxM y τ * wtM y τ) := by
    change ContDiff ℝ 1 fun p : ℝ × ℝ ↦
      (p.1 - 2 * D) * Function.uncurry wxM p * Function.uncurry wtM p
    exact ((contDiff_fst.sub contDiff_const).mul hwx1).mul hwt1
  have hd3 := hasDerivAt_integral_of_contDiff1 hCrossSmooth 0 D t
  have hModelDeriv : HasDerivAt modelE
      ((1 / 2) * ((∫ y in (0 : ℝ)..D, 2 * wxM y t * deriv (fun τ ↦ wxM y τ) t) +
          (∫ y in (0 : ℝ)..D, 2 * wtM y t * deriv (fun τ ↦ wtM y τ) t)) +
        δ * ∫ y in (0 : ℝ)..D, (y - 2 * D) *
          (deriv (fun τ ↦ wxM y τ) t * wtM y t + wxM y t * deriv (fun τ ↦ wtM y τ) t)) t := by
    rw [intervalIntegral.integral_congr (fun y _ ↦ by
        have d1 := hasDerivAt_snd_of_contDiff1 hwx1 y t
        have hmul : HasDerivAt (fun τ ↦ wxM y τ * wxM y τ)
            (deriv (fun τ ↦ wxM y τ) t * wxM y t + wxM y t * deriv (fun τ ↦ wxM y τ) t) t :=
          d1.mul d1
        have hm0 : HasDerivAt (fun τ ↦ wxM y τ ^ 2)
            (deriv (fun τ ↦ wxM y τ) t * wxM y t + wxM y t * deriv (fun τ ↦ wxM y τ) t) t := by
          simpa only [sq] using hmul
        exact (hm0.congr_deriv (by ring)).deriv :
      EqOn (fun y ↦ deriv (fun τ ↦ wxM y τ ^ 2) t)
        (fun y ↦ 2 * wxM y t * deriv (fun τ ↦ wxM y τ) t) [[(0 : ℝ), D]])] at hd1
    rw [intervalIntegral.integral_congr (fun y _ ↦ by
        have d2 := hasDerivAt_snd_of_contDiff1 hwt1 y t
        have hmul : HasDerivAt (fun τ ↦ wtM y τ * wtM y τ)
            (deriv (fun τ ↦ wtM y τ) t * wtM y t + wtM y t * deriv (fun τ ↦ wtM y τ) t) t :=
          d2.mul d2
        have hm0 : HasDerivAt (fun τ ↦ wtM y τ ^ 2)
            (deriv (fun τ ↦ wtM y τ) t * wtM y t + wtM y t * deriv (fun τ ↦ wtM y τ) t) t := by
          simpa only [sq] using hmul
        exact (hm0.congr_deriv (by ring)).deriv :
      EqOn (fun y ↦ deriv (fun τ ↦ wtM y τ ^ 2) t)
        (fun y ↦ 2 * wtM y t * deriv (fun τ ↦ wtM y τ) t) [[(0 : ℝ), D]])] at hd2
    rw [intervalIntegral.integral_congr (fun y _ ↦ by
        have d1 := hasDerivAt_snd_of_contDiff1 hwx1 y t
        have d2 := hasDerivAt_snd_of_contDiff1 hwt1 y t
        have hm : HasDerivAt (fun τ ↦ (y - 2 * D) * wxM y τ * wtM y τ)
            ((y - 2 * D) * (deriv (fun τ ↦ wxM y τ) t * wtM y t +
              wxM y t * deriv (fun τ ↦ wtM y τ) t)) t :=
          ((d1.const_mul (y - 2 * D)).mul d2).congr_deriv (by ring)
        exact hm.deriv :
      EqOn (fun y ↦ deriv (fun τ ↦ (y - 2 * D) * wxM y τ * wtM y τ) t)
        (fun y ↦ (y - 2 * D) *
          (deriv (fun τ ↦ wxM y τ) t * wtM y t + wxM y t * deriv (fun τ ↦ wtM y τ) t))
        [[(0 : ℝ), D]])] at hd3
    exact ((hd1.add hd2).const_mul (1 / 2)).add (hd3.const_mul δ)
  have hwxContY : Continuous fun y ↦ wxM y t :=
    hwxSmooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hwtContY : Continuous fun y ↦ wtM y t :=
    hwtSmooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hwx'ContY := continuous_deriv_fst_of_contDiff2 hwxSmooth t
  have hwt'ContY := continuous_deriv_fst_of_contDiff2 hwtSmooth t
  have hwxHasDerivY : ∀ y, HasDerivAt (fun z ↦ wxM z t) (deriv (fun z ↦ wxM z t) y) y :=
    fun y ↦ hasDerivAt_fst_of_contDiff1 hwx1 y t
  have hwtHasDerivY : ∀ y, HasDerivAt (fun z ↦ wtM z t) (deriv (fun z ↦ wtM z t) y) y :=
    fun y ↦ hasDerivAt_fst_of_contDiff1 hwt1 y t
  have hIBP_energy :
      (∫ y in (0 : ℝ)..D, 2 * wxM y t * deriv (fun τ ↦ wxM y τ) t) +
        (∫ y in (0 : ℝ)..D, 2 * wtM y t * deriv (fun τ ↦ wtM y τ) t) =
      2 * (wxM D t * wtM D t - wxM 0 t * wtM 0 t) := by
    have hc1 : (∫ y in (0 : ℝ)..D, 2 * wxM y t * deriv (fun τ ↦ wxM y τ) t) =
        2 * ∫ y in (0 : ℝ)..D, wxM y t * deriv (fun z ↦ wtM z t) y := by
      rw [intervalIntegral.integral_congr (fun y hy ↦ by
            dsimp only; rw [hWaveCross1 y (huIcc ▸ hy) t ht.le]; ring :
          EqOn (fun y ↦ 2 * wxM y t * deriv (fun τ ↦ wxM y τ) t)
            (fun y ↦ 2 * (wxM y t * deriv (fun z ↦ wtM z t) y)) [[(0 : ℝ), D]]),
        intervalIntegral.integral_const_mul]
    have hc2 : (∫ y in (0 : ℝ)..D, 2 * wtM y t * deriv (fun τ ↦ wtM y τ) t) =
        2 * ∫ y in (0 : ℝ)..D, deriv (fun z ↦ wxM z t) y * wtM y t := by
      rw [intervalIntegral.integral_congr (fun y hy ↦ by
            dsimp only; rw [hWaveCross2 y (huIcc ▸ hy) t ht.le]; ring :
          EqOn (fun y ↦ 2 * wtM y t * deriv (fun τ ↦ wtM y τ) t)
            (fun y ↦ 2 * (deriv (fun z ↦ wxM z t) y * wtM y t)) [[(0 : ℝ), D]]),
        intervalIntegral.integral_const_mul]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ hwxHasDerivY y) (fun y _ ↦ hwtHasDerivY y)
      (hwx'ContY.intervalIntegrable 0 D) (hwt'ContY.intervalIntegrable 0 D)
    rw [hc1, hc2, hibp]; ring
  have hIBP_wt :
      (∫ y in (0 : ℝ)..D, (y - 2 * D) * deriv (fun τ ↦ wtM y τ) t * wxM y t) =
      -(D / 2) * wxM D t ^ 2 + D * wxM 0 t ^ 2 - (1 / 2) * ∫ y in (0 : ℝ)..D, wxM y t ^ 2 := by
    rw [intervalIntegral.integral_congr (fun y hy ↦ by
          dsimp only; rw [hWaveCross2 y (huIcc ▸ hy) t ht.le] :
          EqOn (fun y ↦ (y - 2 * D) * deriv (fun τ ↦ wtM y τ) t * wxM y t)
            (fun y ↦ (y - 2 * D) * deriv (fun z ↦ wxM z t) y * wxM y t) [[(0 : ℝ), D]]),
      integral_weighted_deriv_mul_self hD.le hwxContY hwx'ContY hwxHasDerivY]
  have hIBP_wx :
      (∫ y in (0 : ℝ)..D, (y - 2 * D) * deriv (fun τ ↦ wxM y τ) t * wtM y t) =
      -(D / 2) * wtM D t ^ 2 + D * wtM 0 t ^ 2 - (1 / 2) * ∫ y in (0 : ℝ)..D, wtM y t ^ 2 := by
    rw [intervalIntegral.integral_congr (fun y hy ↦ by
          dsimp only; rw [hWaveCross1 y (huIcc ▸ hy) t ht.le] :
          EqOn (fun y ↦ (y - 2 * D) * deriv (fun τ ↦ wxM y τ) t * wtM y t)
            (fun y ↦ (y - 2 * D) * deriv (fun z ↦ wtM z t) y * wtM y t) [[(0 : ℝ), D]]),
      integral_weighted_deriv_mul_self hD.le hwtContY hwt'ContY hwtHasDerivY]
  have hIBP_cross :
      (∫ y in (0 : ℝ)..D, (y - 2 * D) *
        (deriv (fun τ ↦ wxM y τ) t * wtM y t + wxM y t * deriv (fun τ ↦ wtM y τ) t)) =
      -(1 / 2) * ((∫ y in (0 : ℝ)..D, wxM y t ^ 2) + (∫ y in (0 : ℝ)..D, wtM y t ^ 2)) -
        (D / 2) * (wxM D t ^ 2 + wtM D t ^ 2) + D * (wxM 0 t ^ 2 + wtM 0 t ^ 2) := by
    have hfn : (fun y ↦ (y - 2 * D) *
        (deriv (fun τ ↦ wxM y τ) t * wtM y t + wxM y t * deriv (fun τ ↦ wtM y τ) t)) =
        fun y ↦ (y - 2 * D) * deriv (fun τ ↦ wxM y τ) t * wtM y t +
          (y - 2 * D) * deriv (fun τ ↦ wtM y τ) t * wxM y t := funext fun y ↦ by ring
    have hi1 : IntervalIntegrable
        (fun y ↦ (y - 2 * D) * deriv (fun τ ↦ wxM y τ) t * wtM y t) volume 0 D :=
      ((((continuous_id'.sub (continuous_const (y := 2 * D))).mul hwtContY).mul
        hwt'ContY).intervalIntegrable 0 D).congr
        fun y hy ↦ by
          rw [hWaveCross1 y (huIcc ▸ Set.uIoc_subset_uIcc hy) t ht.le]
          simp only [Pi.sub_apply, Pi.mul_apply]; ring
    have hi2 : IntervalIntegrable
        (fun y ↦ (y - 2 * D) * deriv (fun τ ↦ wtM y τ) t * wxM y t) volume 0 D :=
      ((((continuous_id'.sub (continuous_const (y := 2 * D))).mul hwxContY).mul
        hwx'ContY).intervalIntegrable 0 D).congr
        fun y hy ↦ by
          rw [hWaveCross2 y (huIcc ▸ Set.uIoc_subset_uIcc hy) t ht.le]
          simp only [Pi.sub_apply, Pi.mul_apply]; ring
    rw [hfn, intervalIntegral.integral_add hi1 hi2, hIBP_wx, hIBP_wt]; ring
  have hDenom' : Real.exp ((-D * KBar) * D) +
      backsteppingR c₀ * Real.exp (-(-D * KBar) * D) ≠ 0 := by
    rw [← neg_mul] at hDenom
    exact hDenom
  have hwtD : wtM D t = 0 := by
    rw [← hwtEq D ⟨hD.le, le_rfl⟩ t ht.le]
    have hwD0 : (fun s ↦ backsteppingW D c₀ KBar ϑ u D s) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.mono (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦
        backsteppingW_dirichlet_D hDenom' hSys hs.le
    exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hwD0).deriv
  have hwx0 : wxM 0 t = c₀ * wtM 0 t := by
    rw [← hwxEq 0 t ht.le, ← hwtEq 0 ⟨le_rfl, hD.le⟩ t ht.le]
    exact backsteppingW_robin_zero hD.le hc1 hSys hSmooth2 ht.le
  have hIntWxEq : (∫ y in (0 : ℝ)..D, wxM y t ^ 2) =
      ∫ y in (0 : ℝ)..D, deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y ^ 2 :=
    intervalIntegral.integral_congr fun y _ ↦ by rw [hwxEq y t ht.le]
  have hIntWtEq : (∫ y in (0 : ℝ)..D, wtM y t ^ 2) =
      ∫ y in (0 : ℝ)..D, deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t ^ 2 :=
    intervalIntegral.integral_congr fun y hy ↦ by rw [hwtEq y (huIcc ▸ hy) t ht.le]
  refine (hModelDeriv.congr_of_eventuallyEq hModelEq).congr_deriv ?_
  rw [hIBP_energy, hIBP_cross, hwtD, hwx0, hIntWxEq, hIntWtEq,
    ← hwxEq D t ht.le, ← hwtEq 0 ⟨le_rfl, hD.le⟩ t ht.le]
  ring

private lemma continuous_deriv_snd_fst {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) :
    Continuous fun y ↦ deriv (fun s ↦ u y s) t := by
  have heq : (fun y ↦ deriv (fun s ↦ u y s) t) =
      (fun p ↦ fderiv ℝ (Function.uncurry u) p (0, 1)) ∘ fun y ↦ (y, t) :=
    funext fun y ↦ by
      change deriv (Function.uncurry u ∘ fun s ↦ (y, s)) t = _
      exact ((hu.differentiable (by decide) (y, t)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_pair_right y t)).deriv
  rw [heq]
  exact (contDiff_fderiv_dir (m := 1) hu (0, 1)).continuous.comp
    (continuous_id'.prodMk continuous_const)

/-- Lyapunov differential inequality $\dot{V}(t) \le -\rho V(t)$ (`\eqref{eq:V1dot}`) for all
$t > 0$ when $0 < \delta \le \min\big(\frac{1}{4D}, \frac{c_0}{D(1 + c_0^2)}\big)$. -/
theorem hasDerivAt_lyapunovV_le {D c₀ KBar δ : ℝ}
    (hParams : IsAdmissibleBacksteppingParams D c₀ KBar)
    (hδ_pos : 0 < δ) (hδ1 : δ ≤ 1 / (4 * D)) (hδ2 : δ ≤ c₀ / (D * (1 + c₀ ^ 2)))
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 3 (Function.uncurry u)) :
    ∃ ρ > 0, ∀ t > 0,
      HasDerivAt (lyapunovV D c₀ KBar δ ϑ u) (deriv (lyapunovV D c₀ KBar δ ϑ u) t) t ∧
      deriv (lyapunovV D c₀ KBar δ ϑ u) t ≤ -ρ * lyapunovV D c₀ KBar δ ϑ u t := by
  rcases hParams with ⟨hD, hc₀, hc1, hK, hDenom⟩
  have hSmooth2 : ContDiff ℝ 2 (Function.uncurry u) := hSmooth.of_le (by decide)
  set lam : ℝ := -D * KBar
  have hLamPos : 0 < lam := backsteppingLambda_pos hD hK
  set ρ : ℝ := min (2 * lam) (δ / 2)
  refine ⟨ρ, lt_min (by linarith) (half_pos hδ_pos), fun t ht ↦ ?_⟩
  have hZ0 := hasDerivAt_backsteppingZ hD.le hSys hSmooth2 ht.le
  have hmul : HasDerivAt (fun s ↦ (1 / 2) * backsteppingZ D c₀ ϑ u s ^ 2)
      ((1 / 2) * (-(-D * KBar) * backsteppingZ D c₀ ϑ u t * backsteppingZ D c₀ ϑ u t +
        backsteppingZ D c₀ ϑ u t * (-(-D * KBar) * backsteppingZ D c₀ ϑ u t))) t := by
    simpa only [sq, Pi.mul_apply] using (hZ0.mul hZ0).const_mul (1 / 2)
  have hZ' : HasDerivAt (fun s ↦ (1 / 2) * backsteppingZ D c₀ ϑ u s ^ 2)
      (-lam * backsteppingZ D c₀ ϑ u t ^ 2) t :=
    hmul.congr_deriv (by dsimp only [lam]; ring)
  have hV := hZ'.add
    (hasDerivAt_lyapunovEnergyE ⟨hD, hc₀, hc1, hK, hDenom⟩ δ hSys hSmooth ht)
  have hVeq : lyapunovV D c₀ KBar δ ϑ u =
      (fun s ↦ (1 / 2) * backsteppingZ D c₀ ϑ u s ^ 2) +
        lyapunovEnergyE D δ (backsteppingW D c₀ KBar ϑ u) :=
    funext fun s ↦ lyapunovV_apply D c₀ KBar δ ϑ u s
  have hV' : HasDerivAt (lyapunovV D c₀ KBar δ ϑ u) _ t := hVeq ▸ hV
  refine ⟨hV'.deriv ▸ hV', ?_⟩
  rw [hV'.deriv]
  have hwxCont : ContinuousOn
      (fun y ↦ deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y) (Icc (0 : ℝ) D) := by
    have heq : (fun y ↦ deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y) =
        fun y ↦ deriv (fun z ↦ u z t) y -
          deriv (backsteppingGamma D c₀ KBar) y * backsteppingZ D c₀ ϑ u t +
          c₀ * deriv (fun s ↦ u y s) t :=
      funext fun y ↦ deriv_backsteppingW_x D c₀ KBar ϑ hSmooth2 y t
    rw [heq]
    have huxCont : ContinuousOn (fun y ↦ deriv (fun z ↦ u z t) y) (Icc (0 : ℝ) D) :=
      (continuous_deriv_fst_of_contDiff2 hSmooth2 t).continuousOn
    have hutCont : ContinuousOn (fun y ↦ deriv (fun s ↦ u y s) t) (Icc (0 : ℝ) D) :=
      (continuous_deriv_snd_fst hSmooth2 t).continuousOn
    have hGpCont : ContinuousOn (deriv (backsteppingGamma D c₀ KBar)) (Icc (0 : ℝ) D) :=
      fun y _ ↦ (hasDerivAt_deriv_backsteppingGamma D c₀ KBar y).continuousAt.continuousWithinAt
    exact (huxCont.sub (hGpCont.mul continuousOn_const)).add (continuousOn_const.mul hutCont)
  have hwtCont : ContinuousOn
      (fun y ↦ deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t) (Icc (0 : ℝ) D) := by
    have heq : EqOn (fun y ↦ deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t)
        (fun y ↦ deriv (fun s ↦ u y s) t +
          (-D * KBar) * backsteppingGamma D c₀ KBar y * backsteppingZ D c₀ ϑ u t +
          c₀ * deriv (fun z ↦ u z t) y) (Icc (0 : ℝ) D) :=
      fun y hy ↦ deriv_backsteppingW_t hSys hSmooth2 hy ht.le
    have hutCont : ContinuousOn (fun y ↦ deriv (fun s ↦ u y s) t) (Icc (0 : ℝ) D) :=
      (continuous_deriv_snd_fst hSmooth2 t).continuousOn
    have hGCont : ContinuousOn (backsteppingGamma D c₀ KBar) (Icc (0 : ℝ) D) :=
      fun y _ ↦ (hasDerivAt_backsteppingGamma D c₀ KBar y).continuousAt.continuousWithinAt
    exact ((hutCont.add ((continuousOn_const.mul hGCont).mul continuousOn_const)).add
      (continuousOn_const.mul
        (continuous_deriv_fst_of_contDiff2 hSmooth2 t).continuousOn)).congr heq
  have hELower := quarter_mul_norm_sq_le_lyapunovEnergyE hD hδ_pos.le hδ1 hwxCont hwtCont
  have hEUpper := (lyapunovEnergyE_bounds hD.le hδ_pos.le hwxCont hwtCont).2
  have hδD : δ * D ≤ 1 / 4 := by
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * D)).mp hδ1
    linarith [show δ * (4 * D) = 4 * (δ * D) by ring]
  have hWxNn : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun ξ ↦ backsteppingW D c₀ KBar ϑ u ξ t) y ^ 2 :=
    intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
  have hWtNn : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t ^ 2 :=
    intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
  have hELeNorm : lyapunovEnergyE D δ (backsteppingW D c₀ KBar ϑ u) t ≤
      (∫ y in (0 : ℝ)..D, deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y ^ 2) +
        (∫ y in (0 : ℝ)..D, deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t ^ 2) := by
    nlinarith
  have hENn : 0 ≤ lyapunovEnergyE D δ (backsteppingW D c₀ KBar ϑ u) t := by linarith
  have hBoundary0 : 0 ≤ c₀ - δ * D * (1 + c₀ ^ 2) := by
    have hmul := (le_div_iff₀ (mul_pos hD (by positivity) : 0 < D * (1 + c₀ ^ 2))).mp hδ2
    linarith [show δ * D * (1 + c₀ ^ 2) = δ * (D * (1 + c₀ ^ 2)) by ring]
  have hB0Term : 0 ≤ (c₀ - δ * D * (1 + c₀ ^ 2)) *
      deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u 0 s) t ^ 2 := mul_nonneg hBoundary0 (sq_nonneg _)
  have hBDTerm : 0 ≤ (δ * D / 2) *
      deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) D ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hρ1 : ρ ≤ 2 * lam := min_le_left _ _
  have hρ2 : ρ ≤ δ / 2 := min_le_right _ _
  rw [lyapunovV_apply]; nlinarith [sq_nonneg (backsteppingZ D c₀ ϑ u t)]

/-- Exponential decay $V(t) \le V(0) e^{-\rho t}$ for all $t \ge 0$ (`\eqref{eq:V1dot}`). -/
theorem lyapunovV_exp_decay {D c₀ KBar δ : ℝ}
    (hParams : IsAdmissibleBacksteppingParams D c₀ KBar)
    (hδ_pos : 0 < δ) (hδ1 : δ ≤ 1 / (4 * D)) (hδ2 : δ ≤ c₀ / (D * (1 + c₀ ^ 2)))
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 3 (Function.uncurry u)) :
    ∃ ρ > 0, ∀ t ≥ 0,
      lyapunovV D c₀ KBar δ ϑ u t ≤ lyapunovV D c₀ KBar δ ϑ u 0 * Real.exp (-ρ * t) := by
  obtain ⟨ρ, hρPos, hVdot⟩ := hasDerivAt_lyapunovV_le hParams hδ_pos hδ1 hδ2 hSys hSmooth
  refine ⟨ρ, hρPos, fun t ht ↦ ?_⟩
  have hD := hParams.1
  have hSmooth2 : ContDiff ℝ 2 (Function.uncurry u) := hSmooth.of_le (by decide)
  obtain ⟨wxM, wtM, hwxSmooth, hwtSmooth, hwxEq, hwtEq, _, _⟩ :=
    exists_smooth_backsteppingW_models hD.le hSys hSmooth
  have hZCont : ContinuousOn (fun s ↦ (1 / 2) * backsteppingZ D c₀ ϑ u s ^ 2) (Ici (0 : ℝ)) :=
    fun s hs ↦ by
      have hZ0 := hasDerivAt_backsteppingZ hD.le hSys hSmooth2 hs
      have hmul : HasDerivAt (fun τ ↦ (1 / 2) * backsteppingZ D c₀ ϑ u τ ^ 2)
          ((1 / 2) * (-(-D * KBar) * backsteppingZ D c₀ ϑ u s * backsteppingZ D c₀ ϑ u s +
            backsteppingZ D c₀ ϑ u s * (-(-D * KBar) * backsteppingZ D c₀ ϑ u s))) s := by
        simpa only [sq, Pi.mul_apply] using (hZ0.mul hZ0).const_mul (1 / 2)
      exact hmul.continuousAt.continuousWithinAt
  have hIntCont1 : Continuous fun τ ↦ ∫ y in (0 : ℝ)..D, wxM y τ ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hwxSmooth.continuous.comp (continuous_snd.prodMk continuous_fst)).pow 2) 0 D
  have hIntCont2 : Continuous fun τ ↦ ∫ y in (0 : ℝ)..D, wtM y τ ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hwtSmooth.continuous.comp (continuous_snd.prodMk continuous_fst)).pow 2) 0 D
  have hIntCont3 : Continuous fun τ ↦ ∫ y in (0 : ℝ)..D, (y - 2 * D) * wxM y τ * wtM y τ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((continuous_snd.sub continuous_const).mul
        (hwxSmooth.continuous.comp (continuous_snd.prodMk continuous_fst))).mul
        (hwtSmooth.continuous.comp (continuous_snd.prodMk continuous_fst))) 0 D
  have huIcc : [[(0 : ℝ), D]] = Icc (0 : ℝ) D := uIcc_of_le hD.le
  have hECont : ContinuousOn (lyapunovEnergyE D δ (backsteppingW D c₀ KBar ϑ u)) (Ici (0 : ℝ)) :=
    (((hIntCont1.add hIntCont2).const_mul (1 / 2)).add (hIntCont3.const_mul δ)).continuousOn.congr
      fun τ hτ ↦ by
        rw [lyapunovEnergyE_apply]; congr 1
        · congr 1; congr 1
          · exact intervalIntegral.integral_congr fun y _ ↦ by rw [hwxEq y τ hτ]
          · exact intervalIntegral.integral_congr fun y hy ↦ by rw [hwtEq y (huIcc ▸ hy) τ hτ]
        · congr 1; exact intervalIntegral.integral_congr fun y hy ↦ by
            rw [hwxEq y τ hτ, hwtEq y (huIcc ▸ hy) τ hτ]
  have hVCont : ContinuousOn (lyapunovV D c₀ KBar δ ϑ u) (Ici (0 : ℝ)) :=
    (hZCont.add hECont).congr fun τ _ ↦ lyapunovV_apply D c₀ KBar δ ϑ u τ
  exact mul_exp_le_of_hasDerivAt_le hVCont hVdot ht

/-- Exponential stability of the closed-loop distributed error energy $\Omega(t) \le
\kappa\,\Omega(0)\,e^{-\rho t}$ (`\eqref{eq:34}`). -/
theorem stateEnergyOmega_exp_decay {D c₀ KBar : ℝ}
    (hParams : IsAdmissibleBacksteppingParams D c₀ KBar)
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 3 (Function.uncurry u)) :
    ∃ κ > 0, ∃ ρ > 0, ∀ t ≥ 0,
      stateEnergyOmega D ϑ u t ≤ κ * stateEnergyOmega D ϑ u 0 * Real.exp (-ρ * t) := by
  rcases hParams with ⟨hD, hc₀, hc1, hK, hDenom⟩
  have hParams' : IsAdmissibleBacksteppingParams D c₀ KBar := ⟨hD, hc₀, hc1, hK, hDenom⟩
  have hSmooth2 : ContDiff ℝ 2 (Function.uncurry u) := hSmooth.of_le (by decide)
  set δ : ℝ := min (1 / (4 * D)) (c₀ / (D * (1 + c₀ ^ 2)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hc₀ (mul_pos hD (by positivity)))
  have hδ1 : δ ≤ 1 / (4 * D) := min_le_left _ _
  have hδ2 : δ ≤ c₀ / (D * (1 + c₀ ^ 2)) := min_le_right _ _
  obtain ⟨MUnder, hMUnderPos, hLower⟩ :=
    const_mul_stateEnergyOmega_le_lyapunovV hParams' hδ_pos.le hδ1 hSys hSmooth2
  obtain ⟨MBar, hMBarPos, hUpper⟩ :=
    lyapunovV_le_const_mul_stateEnergyOmega hParams' hδ_pos.le hSys hSmooth2
  obtain ⟨ρ, hρPos, hDecay⟩ := lyapunovV_exp_decay hParams' hδ_pos hδ1 hδ2 hSys hSmooth
  refine ⟨MBar / MUnder, div_pos hMBarPos hMUnderPos, ρ, hρPos, fun t ht ↦ ?_⟩
  have hChain : MUnder * stateEnergyOmega D ϑ u t ≤
      (MBar * stateEnergyOmega D ϑ u 0) * Real.exp (-ρ * t) :=
    (hLower t ht).trans ((hDecay t ht).trans
      (mul_le_mul_of_nonneg_right (hUpper 0 le_rfl) (Real.exp_pos _).le))
  rw [← mul_div_cancel_left₀ (stateEnergyOmega D ϑ u t) hMUnderPos.ne']
  exact (div_le_div_of_nonneg_right hChain hMUnderPos.le).trans_eq (by ring)

/-! ### Section 2: Uniqueness of Classical Closed-Loop Solutions (Lemma 2) -/

private lemma continuous_deriv_snd_snd {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (y : ℝ) :
    Continuous fun t ↦ deriv (fun s ↦ u y s) t := by
  have heq : (fun t ↦ deriv (fun s ↦ u y s) t) =
      (fun p ↦ fderiv ℝ (Function.uncurry u) p (0, 1)) ∘ fun t ↦ (y, t) :=
    funext fun t ↦ by
      change deriv (Function.uncurry u ∘ fun s ↦ (y, s)) t = _
      exact ((hu.differentiable (by decide) (y, t)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_pair_right y t)).deriv
  rw [heq]
  exact (contDiff_fderiv_dir (m := 1) hu (0, 1)).continuous.comp
    (continuous_const.prodMk continuous_id')

private lemma isDistributedErrorSystem_sub_ideal {D c₀ KBar : ℝ}
    {ϑ₁ ϑ₂ : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hSys₁ : IsDistributedErrorSystem D ϑ₁ u₁ (idealControlLaw D c₀ KBar ϑ₁ u₁))
    (hSys₂ : IsDistributedErrorSystem D ϑ₂ u₂ (idealControlLaw D c₀ KBar ϑ₂ u₂))
    (hSmooth₁ : ContDiff ℝ 3 (Function.uncurry u₁))
    (hSmooth₂ : ContDiff ℝ 3 (Function.uncurry u₂)) :
    IsDistributedErrorSystem D (fun t ↦ ϑ₁ t - ϑ₂ t) (fun y t ↦ u₁ y t - u₂ y t)
      (idealControlLaw D c₀ KBar (fun t ↦ ϑ₁ t - ϑ₂ t) (fun y t ↦ u₁ y t - u₂ y t)) := by
  have hDiffX1 : ∀ y t, DifferentiableAt ℝ (fun z ↦ u₁ z t) y := fun y t ↦
    ((hSmooth₁.differentiable (by decide)).comp
      (differentiable_id.prodMk (differentiable_const t))).differentiableAt
  have hDiffX2 : ∀ y t, DifferentiableAt ℝ (fun z ↦ u₂ z t) y := fun y t ↦
    ((hSmooth₂.differentiable (by decide)).comp
      (differentiable_id.prodMk (differentiable_const t))).differentiableAt
  have hDiffT1 : ∀ y t, DifferentiableAt ℝ (fun s ↦ u₁ y s) t := fun y t ↦
    ((hSmooth₁.differentiable (by decide)).comp
      ((differentiable_const y).prodMk differentiable_id)).differentiableAt
  have hDiffT2 : ∀ y t, DifferentiableAt ℝ (fun s ↦ u₂ y s) t := fun y t ↦
    ((hSmooth₂.differentiable (by decide)).comp
      ((differentiable_const y).prodMk differentiable_id)).differentiableAt
  have hDxSub : ∀ y t,
      deriv (fun z ↦ u₁ z t - u₂ z t) y = deriv (fun z ↦ u₁ z t) y - deriv (fun z ↦ u₂ z t) y :=
    fun y t ↦ deriv_sub (hDiffX1 y t) (hDiffX2 y t)
  have hDtSub : ∀ y t,
      deriv (fun s ↦ u₁ y s - u₂ y s) t = deriv (fun s ↦ u₁ y s) t - deriv (fun s ↦ u₂ y s) t :=
    fun y t ↦ deriv_sub (hDiffT1 y t) (hDiffT2 y t)
  refine
    { dot_vartheta := fun t ht ↦ ?_
      integrable_space := fun t ht ↦
        (hSys₁.integrable_space t ht).sub (hSys₂.integrable_space t ht)
      integrable_dt := fun t ht ↦ by
        rw [show (fun y ↦ deriv (fun s ↦ u₁ y s - u₂ y s) t) =
            fun y ↦ deriv (fun s ↦ u₁ y s) t - deriv (fun s ↦ u₂ y s) t from
          funext fun y ↦ hDtSub y t]
        exact (hSys₁.integrable_dt t ht).sub (hSys₂.integrable_dt t ht)
      hasDeriv_xx := fun x hx t ht ↦ ?_
      hasDeriv_tt := fun x hx t ht ↦ ?_
      wave_eq := fun x hx t ht ↦ ?_
      neumann_zero := fun t ht ↦ by
        rw [hDxSub 0 t, hSys₁.neumann_zero t ht, hSys₂.neumann_zero t ht, sub_self]
      dirichlet_D := fun t ht ↦ ?_ }
  · rw [intervalIntegral.integral_sub (hSys₁.integrable_space t ht) (hSys₂.integrable_space t ht)]
    exact (hSys₁.dot_vartheta t ht).sub (hSys₂.dot_vartheta t ht)
  · have hsub := (hSys₁.hasDeriv_xx x hx t ht).sub (hSys₂.hasDeriv_xx x hx t ht)
    have hfn : (fun ξ ↦ deriv (fun z ↦ u₁ z t - u₂ z t) ξ) =
        (fun ξ ↦ deriv (fun z ↦ u₁ z t) ξ) - (fun ξ ↦ deriv (fun z ↦ u₂ z t) ξ) :=
      funext fun ξ ↦ hDxSub ξ t
    rw [hfn, hsub.deriv]
    exact hsub
  · have hsub := (hSys₁.hasDeriv_tt x hx t ht).sub (hSys₂.hasDeriv_tt x hx t ht)
    have hfn : (fun τ ↦ deriv (fun s ↦ u₁ x s - u₂ x s) τ) =
        (fun τ ↦ deriv (fun s ↦ u₁ x s) τ) - (fun τ ↦ deriv (fun s ↦ u₂ x s) τ) :=
      funext fun τ ↦ hDtSub x τ
    rw [hfn, hsub.deriv]
    exact hsub
  · have hsub_tt := (hSys₁.hasDeriv_tt x hx t ht).sub (hSys₂.hasDeriv_tt x hx t ht)
    have hsub_xx := (hSys₁.hasDeriv_xx x hx t ht).sub (hSys₂.hasDeriv_xx x hx t ht)
    have hfnT : (fun s ↦ deriv (fun r ↦ u₁ x r - u₂ x r) s) =
        (fun s ↦ deriv (fun r ↦ u₁ x r) s) - (fun s ↦ deriv (fun r ↦ u₂ x r) s) :=
      funext fun s ↦ hDtSub x s
    have hfnX : (fun z ↦ deriv (fun w ↦ u₁ w t - u₂ w t) z) =
        (fun z ↦ deriv (fun w ↦ u₁ w t) z) - (fun z ↦ deriv (fun w ↦ u₂ w t) z) :=
      funext fun z ↦ hDxSub z t
    rw [hfnT, hfnX, hsub_tt.deriv, hsub_xx.deriv,
      hSys₁.wave_eq x hx t ht, hSys₂.wave_eq x hx t ht]
  · rw [hSys₁.dirichlet_D t ht, hSys₂.dirichlet_D t ht, idealControlLaw_apply,
      idealControlLaw_apply, idealControlLaw_apply, backsteppingZ_apply, backsteppingZ_apply,
      backsteppingZ_apply,
      intervalIntegral.integral_sub (hSys₁.integrable_space t ht) (hSys₂.integrable_space t ht),
      show (fun y ↦ deriv (fun s ↦ u₁ y s - u₂ y s) t) =
          fun y ↦ deriv (fun s ↦ u₁ y s) t - deriv (fun s ↦ u₂ y s) t from
        funext fun y ↦ hDtSub y t,
      intervalIntegral.integral_sub (hSys₁.integrable_dt t ht) (hSys₂.integrable_dt t ht)]
    have hGInt : (∫ y in (0 : ℝ)..D, backsteppingG D y *
          deriv (fun s ↦ u₁ y s - u₂ y s) t) =
        (∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u₁ y s) t) -
          ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u₂ y s) t := by
      have hGCont : Continuous (backsteppingG D) := by rw [backsteppingG_def]; fun_prop
      have hdt1Cont : Continuous fun y ↦ deriv (fun s ↦ u₁ y s) t :=
        continuous_deriv_snd_fst (hSmooth₁.of_le (by decide)) t
      have hdt2Cont : Continuous fun y ↦ deriv (fun s ↦ u₂ y s) t :=
        continuous_deriv_snd_fst (hSmooth₂.of_le (by decide)) t
      have hInt1 : IntervalIntegrable (fun y ↦ backsteppingG D y * deriv (fun s ↦ u₁ y s) t)
          volume 0 D := (hGCont.mul hdt1Cont).intervalIntegrable 0 D
      have hInt2 : IntervalIntegrable (fun y ↦ backsteppingG D y * deriv (fun s ↦ u₂ y s) t)
          volume 0 D := (hGCont.mul hdt2Cont).intervalIntegrable 0 D
      rw [show (fun y ↦ backsteppingG D y * deriv (fun s ↦ u₁ y s - u₂ y s) t) =
          fun y ↦ backsteppingG D y * deriv (fun s ↦ u₁ y s) t -
            backsteppingG D y * deriv (fun s ↦ u₂ y s) t from funext fun y ↦ by
            rw [hDtSub y t]; ring,
        intervalIntegral.integral_sub hInt1 hInt2]
    rw [hGInt]; ring

private lemma eq_zero_on_Icc_of_integral_nonneg_eq_zero {D : ℝ} (hD : 0 < D) {f : ℝ → ℝ}
    (hfCont : Continuous f) (hfNonneg : ∀ y, 0 ≤ f y)
    (hIntZero : (∫ y in (0 : ℝ)..D, f y) = 0) :
    ∀ y ∈ Icc (0 : ℝ) D, f y = 0 := by
  intro y hy
  by_contra hne
  have hfyPos : 0 < f y := lt_of_le_of_ne (hfNonneg y) (Ne.symm hne)
  obtain ⟨δ, hδPos, hδBall⟩ := Metric.continuousAt_iff.mp hfCont.continuousAt (f y / 2)
    (half_pos hfyPos)
  set r : ℝ := min (δ / 2) (D / 2)
  have hrPos : 0 < r := lt_min (half_pos hδPos) (half_pos hD)
  have hSub : ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ D ∧ ∀ z ∈ Icc a b, f y / 2 ≤ f z := by
    rcases le_or_gt y (D / 2) with hyL | hyR
    · refine ⟨y, y + r, hy.1, by linarith, by linarith [min_le_right (δ / 2) (D / 2)], ?_⟩
      intro z hz
      have hdist : dist z y < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hz.1])]
        linarith [hz.2, min_le_left (δ / 2) (D / 2)]
      have habs := hδBall hdist
      rw [Real.dist_eq, abs_lt] at habs
      linarith
    · refine ⟨y - r, y, by linarith [min_le_right (δ / 2) (D / 2)], by linarith, hy.2, ?_⟩
      intro z hz
      have hdist : dist z y < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hz.2])]
        linarith [hz.1, min_le_left (δ / 2) (D / 2)]
      have habs := hδBall hdist
      rw [Real.dist_eq, abs_lt] at habs
      linarith
  obtain ⟨a, b, ha0, hab, hbD, hLower⟩ := hSub
  have hIntSubPos : 0 < ∫ z in a..b, f z := by
    have hMono := intervalIntegral.integral_mono_on hab.le
      (intervalIntegrable_const (μ := volume)) (hfCont.intervalIntegrable a b) hLower
    rw [intervalIntegral.integral_const, smul_eq_mul] at hMono
    have hProdPos : 0 < (b - a) * (f y / 2) := mul_pos (by linarith) (half_pos hfyPos)
    linarith
  have hIntLe : (∫ z in a..b, f z) ≤ ∫ z in (0 : ℝ)..D, f z := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hfCont.intervalIntegrable (μ := volume) 0 a) (hfCont.intervalIntegrable (μ := volume) a b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hfCont.intervalIntegrable (μ := volume) 0 b) (hfCont.intervalIntegrable (μ := volume) b D)
    have hn1 : 0 ≤ ∫ z in (0 : ℝ)..a, f z :=
      intervalIntegral.integral_nonneg ha0 fun z _ ↦ hfNonneg z
    have hn2 : 0 ≤ ∫ z in b..D, f z :=
      intervalIntegral.integral_nonneg hbD fun z _ ↦ hfNonneg z
    linarith
  linarith

/-- **Lemma 2, uniqueness of classical solutions**: under
`IsAdmissibleBacksteppingParams D c₀ KBar`, any two $C^3$ solutions $(\vartheta_1, u_1)$ and
$(\vartheta_2, u_2)$ of the closed-loop error system `\eqref{eq:20}`–`\eqref{eq:23}` with
control law `\eqref{eq:30}` sharing the same initial data $\vartheta_1(0) = \vartheta_2(0)$,
$u_1(y, 0) = u_2(y, 0)$, and $\partial_t u_1(y, 0) = \partial_t u_2(y, 0)$ on $[0, D]$ agree
identically for all $y \in [0, D]$ and $t \ge 0$. -/
theorem unique_classical_ideal_closedLoop {D c₀ KBar : ℝ}
    (hParams : IsAdmissibleBacksteppingParams D c₀ KBar)
    {ϑ₁ ϑ₂ : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hSys₁ : IsDistributedErrorSystem D ϑ₁ u₁ (idealControlLaw D c₀ KBar ϑ₁ u₁))
    (hSys₂ : IsDistributedErrorSystem D ϑ₂ u₂ (idealControlLaw D c₀ KBar ϑ₂ u₂))
    (hSmooth₁ : ContDiff ℝ 3 (Function.uncurry u₁))
    (hSmooth₂ : ContDiff ℝ 3 (Function.uncurry u₂))
    (hInitTheta : ϑ₁ 0 = ϑ₂ 0)
    (hInitU : ∀ y ∈ Icc (0 : ℝ) D, u₁ y 0 = u₂ y 0)
    (hInitUt : ∀ y ∈ Icc (0 : ℝ) D, deriv (fun s ↦ u₁ y s) 0 = deriv (fun s ↦ u₂ y s) 0) :
    (∀ t ≥ 0, ϑ₁ t = ϑ₂ t) ∧ (∀ y ∈ Icc (0 : ℝ) D, ∀ t ≥ 0, u₁ y t = u₂ y t) := by
  have hD := hParams.1
  let δϑ : ℝ → ℝ := fun t ↦ ϑ₁ t - ϑ₂ t
  let δu : ℝ → ℝ → ℝ := fun y t ↦ u₁ y t - u₂ y t
  have hSmoothDelta : ContDiff ℝ 3 (Function.uncurry δu) := hSmooth₁.sub hSmooth₂
  have hSysDelta := isDistributedErrorSystem_sub_ideal hSys₁ hSys₂ hSmooth₁ hSmooth₂
  have hInitZero : stateEnergyOmega D δϑ δu 0 = 0 := by
    rw [stateEnergyOmega_apply]
    have hTh0 : δϑ 0 = 0 := sub_eq_zero.mpr hInitTheta
    have hUt0 : ∀ y ∈ Icc (0 : ℝ) D, deriv (fun s ↦ δu y s) 0 ^ 2 = 0 := fun y hy ↦ by
      have hd : deriv (fun s ↦ δu y s) 0 =
          deriv (fun s ↦ u₁ y s) 0 - deriv (fun s ↦ u₂ y s) 0 :=
        deriv_sub
          (((hSmooth₁.differentiable (by decide)).comp
            ((differentiable_const y).prodMk differentiable_id)).differentiableAt)
          (((hSmooth₂.differentiable (by decide)).comp
            ((differentiable_const y).prodMk differentiable_id)).differentiableAt)
      dsimp only [δu]; rw [hd, hInitUt y hy, sub_self, sq, zero_mul]
    have hUx0 : ∀ y ∈ Ioo (0 : ℝ) D, deriv (fun z ↦ δu z 0) y ^ 2 = 0 := fun y hy ↦ by
      have hev : (fun z ↦ δu z 0) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.Eventually.mono (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦
          sub_eq_zero.mpr (hInitU z ⟨hz.1.le, hz.2.le⟩)
      rw [hev.deriv_eq, deriv_const, sq, zero_mul]
    have hIntUt0 : (∫ y in (0 : ℝ)..D, deriv (fun s ↦ δu y s) 0 ^ 2) = 0 :=
      (intervalIntegral.integral_congr fun y hy ↦ hUt0 y (uIcc_of_le hD.le ▸ hy)).trans
        intervalIntegral.integral_zero
    have hIntUx0 : (∫ y in (0 : ℝ)..D, deriv (fun z ↦ δu z 0) y ^ 2) = 0 := by
      rw [intervalIntegral.integral_of_le hD.le, integral_Ioc_eq_integral_Ioo]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact hUx0 y hy
    rw [hTh0, hIntUx0, hIntUt0]; ring
  obtain ⟨κ, _, ρ, _, hDecay⟩ := stateEnergyOmega_exp_decay hParams hSysDelta hSmoothDelta
  have hOmegaZero : ∀ t ≥ 0, stateEnergyOmega D δϑ δu t = 0 := fun t ht ↦ by
    have hle := hDecay t ht
    rw [hInitZero, mul_zero, zero_mul] at hle
    exact le_antisymm hle (stateEnergyOmega_nonneg hD.le δϑ δu t)
  have hThetaEq : ∀ t ≥ 0, ϑ₁ t = ϑ₂ t := fun t ht ↦ by
    have h0 := hOmegaZero t ht
    rw [stateEnergyOmega_apply] at h0
    have h2 : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun z ↦ δu z t) y ^ 2 :=
      intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun s ↦ δu y s) t ^ 2 :=
      intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
    have hsq : (δϑ t) ^ 2 = 0 := by linarith [sq_nonneg (δϑ t)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  refine ⟨hThetaEq, fun y hy t ht ↦ ?_⟩
  have hIntDtZero : ∀ s ≥ 0, (∫ z in (0 : ℝ)..D, deriv (fun r ↦ δu z r) s ^ 2) = 0 := fun s hs ↦ by
    have h0 := hOmegaZero s hs
    rw [stateEnergyOmega_apply] at h0
    change (δϑ s ^ 2 + ∫ z in (0 : ℝ)..D, deriv (fun w ↦ δu w s) z ^ 2) +
      ∫ z in (0 : ℝ)..D, deriv (fun r ↦ δu z r) s ^ 2 = 0 at h0
    have h2 : 0 ≤ ∫ z in (0 : ℝ)..D, deriv (fun w ↦ δu w s) z ^ 2 :=
      intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ ∫ z in (0 : ℝ)..D, deriv (fun r ↦ δu z r) s ^ 2 :=
      intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
    linarith [sq_nonneg (δϑ s)]
  have hDtZero : ∀ s ≥ 0, deriv (fun r ↦ δu y r) s = 0 := fun s hs ↦ by
    have hContDt : Continuous fun z ↦ deriv (fun r ↦ δu z r) s ^ 2 :=
      (continuous_deriv_snd_fst (hSmoothDelta.of_le (by decide)) s).pow 2
    exact sq_eq_zero_iff.mp
      (eq_zero_on_Icc_of_integral_nonneg_eq_zero hD hContDt (fun _ ↦ sq_nonneg _)
        (hIntDtZero s hs) y hy)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_snd_of_contDiff1 (hSmoothDelta.of_le (by decide)) y s)
    ((continuous_deriv_snd_snd (hSmoothDelta.of_le (by decide)) y).intervalIntegrable 0 t)
  have hInt0 : (∫ s in (0 : ℝ)..t, deriv (fun r ↦ δu y r) s) = 0 :=
    (intervalIntegral.integral_congr fun s hs ↦ hDtZero s (uIcc_of_le ht ▸ hs).1).trans
      intervalIntegral.integral_zero
  have hDelta0 : δu y 0 = 0 := sub_eq_zero.mpr (hInitU y hy)
  exact sub_eq_zero.mp (by linarith)

/-! ### Section 3: Exponential Stability of the Averaged Closed-Loop System -/

/-- Exponential stability of the averaged closed-loop system (`\eqref{eq:78}`–`\eqref{eq:81}` with
controller `\eqref{eq:75..}` and $\overline{K} = K H < 0$, `\eqref{eq:output4}`). -/
theorem averagedStateEnergyOmega_exp_decay {D c₀ K H : ℝ}
    (hAdm : IsAdmissibleBacksteppingParams D c₀ (K * H))
    {ϑAv : ℝ → ℝ} {uAv : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑAv uAv
      (averagedControlLaw D c₀ K (fun s ↦ H * ϑAv s) (fun _ ↦ H) uAv))
    (hSmooth : ContDiff ℝ 3 (Function.uncurry uAv)) :
    ∃ κ > 0, ∃ ρ > 0, ∀ t ≥ 0,
      stateEnergyOmega D ϑAv uAv t ≤ κ * stateEnergyOmega D ϑAv uAv 0 * Real.exp (-ρ * t) := by
  rw [show averagedControlLaw D c₀ K (fun s ↦ H * ϑAv s) (fun _ ↦ H) uAv =
      idealControlLaw D c₀ (K * H) ϑAv uAv from
    funext fun t ↦ averagedControlLaw_eq_idealControlLaw D c₀ K H ϑAv uAv t] at hSys
  exact stateEnergyOmega_exp_decay hAdm hSys hSmooth

/-! ### Section 4: Section 5 Numerical Simulation Parameter Witness -/

/-- Verification of the Section 5 numerical simulation parameter set (`\ref{sec:results}`):
$H = -2 < 0$, $\Theta^\ast = 2$, $y^\ast = 5$, $D = 1 > 0$, $K = 0.1 > 0$, $c = 10 > 0$,
$a = 0.1 > 0$, $\omega = 7.5 > 0$, and $c_0 = 0.5 \in (0, 1)$ satisfy non-resonance
`IsNonResonantFreq 1 7.5`, negative averaged gain $\overline{K} = K H = -0.2 < 0$, and
backstepping admissibility `IsAdmissibleBacksteppingParams 1 0.5 (-0.2)`. -/
theorem section5_simulation_params_valid :
    let H : ℝ := -2; let thetaStar : ℝ := 2; let yStar : ℝ := 5
    let D : ℝ := 1; let K : ℝ := 0.1; let c : ℝ := 10
    let a : ℝ := 0.1; let ω : ℝ := 7.5; let c₀ : ℝ := 0.5
    H < 0 ∧ 0 < D ∧ 0 < K ∧ 0 < c ∧ 0 < a ∧ 0 < ω ∧ 0 < c₀ ∧ c₀ < 1 ∧
      staticMap yStar thetaStar H thetaStar = yStar ∧
      IsNonResonantFreq D ω ∧ K * H = -0.2 ∧
      IsAdmissibleBacksteppingParams D c₀ (K * H) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by simp [staticMap_apply], ?_, by norm_num, ?_⟩
  · refine ⟨by norm_num, by norm_num, fun k hk ↦ ?_⟩
    rw [div_one] at hk
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi4 : Real.pi < (3.2 : ℝ) := by linarith [Real.pi_lt_d2]
    rcases le_or_gt k 2 with hk2 | hk3
    · have hkR : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
      have hmul : (k : ℝ) * Real.pi ≤ 2 * 3.2 := by nlinarith [Real.pi_pos]
      linarith
    · have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have hmul : 3 * 3 < (k : ℝ) * Real.pi := by nlinarith
      linarith
  · rw [show (0.1 : ℝ) * (-2 : ℝ) = -0.2 by norm_num]
    exact isAdmissibleBacksteppingParams_of_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

end

end Papers.arxiv_2601_02607
