module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomei Sun, Anqiang Zhu, "A note on the
   first variation of the total mass", arXiv:2607.07094, https://arxiv.org/abs/2607.07094.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07094.AppendixDiffIntegral
public import Papers.arxiv_2607_07094.UniformEstimates

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# $L_p$ First Variation Formula for the Total Mass of Log-Concave Functions

Formalization of the main variational results from Sun and Zhu's note on the first variation of
the total mass of log-concave functions (`arXiv:2607.07094`):

1. Uniform convergence of the variation integral
   $I(s) = \frac{1}{p} \int_E e^{-\varphi_s(x)} F(s, x) \, d\mu(x)$ for $s \in [0, 1]$,
   established via spherical polar decomposition
   (`TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi` and
   `TauCeti.integral_eq_integral_toSphere_integral_Ioi`) and the one-dimensional radial integration
   by parts identity on $(R, \infty)$.
2. The main first variation theorem (`\label{thm:main}` / `\eqref{eq:mainformula}`): for
   $f = e^{-\varphi} \in \mathscr{A}_0'$ and $g = e^{-\psi} \in \mathscr{A}_0'$ with $p > 1$ such
   that $g$ is an admissible $p$-perturbation of $f$,
   $$\delta J_p(f, g)
     = \frac{1}{p} \int_E (\psi^*(\nabla \varphi(x)))^p (\varphi^*(\nabla \varphi(x)))^{1 - p}
         e^{-\varphi(x)} \, d\mu(x)
     = \frac{1}{p} \int_E (\psi^*(y))^p (\varphi^*(y))^{1 - p} \, d\mu(f, y),$$
   removing the extra Hessian determinant compatibility condition (`\eqref{eq:compcond}`) of Fang,
   Xing, and Ye.
3. Non-vacuous domain instantiation of $\mathscr{L}_0'$ and admissible $p$-perturbations on the
   standard Gaussian potential $\varphi(x) = \frac{1}{2} \|x\|^2$, together with a formal
   counterexample for the unboundedness of $u^*$ when $0 \notin \mathrm{dom}(u)$ in Lemma 2.6.

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `integrable_exp_neg_mul_perturbationIntegrand`: integrability of
  $x \mapsto e^{-\varphi_s(x)} \frac{1}{p} F(s, x)$ for $s \in [0, 1]$.
- `tendstoUniformly_setIntegral_compl_ball_perturbationIntegrand`: uniform tail convergence.
- `hasFirstVariationLp_of_inClassL0Prime`, `firstVariationLp_eq_integral`, and
  `firstVariationLp_eq_integral_legendreMeasure`: the $L_p$-first variation formula.
- `SatisfiesDetCompatibilityCondition`: the determinant compatibility condition
  (`\eqref{eq:compcond}`) from `\label{thm:oldvar}`.
- `halfNormSqPotential`, `inClassL0Prime_halfNormSqPotential`,
  `isAdmissiblePerturbation_halfNormSqPotential`: non-vacuous Gaussian domain instantiation.
- `not_bddBelow_fenchelConjugate_indicator_singleton`: formal counterexample for the
  lower-boundedness claim on general $u \in \mathscr{L}$ in `\label{lem:linearlower}`.

## Source correspondence

- `A_note_on_first_variation_of_logconcave_mass.tex`
  (`arXiv:2607.07094`): Section 1 (`\label{thm:oldvar}`, `\eqref{eq:compcond}`,
  `\eqref{eq:mainformula}`), Section 2, and
  Section 3 (`\label{lem:intunifconv}` and Proof of Theorem `\ref{thm:main}`).

## Formalization Notes

- In Lemma 2.6, the source claims that for every $u \in \mathscr{L}$,
  its conjugate $u^*$ is bounded below everywhere on $\mathbb{R}^n$. For $u = \iota_{\{x_0\}} \in
  \mathscr{L}$ with $x_0 \neq 0$, $u^*(y) = \langle x_0, y \rangle$ is unbounded below;
  `not_bddBelow_fenchelConjugate_indicator_singleton` records this counterexample.
-/

public section

open Filter MeasureTheory Metric Set Topology
open PaperLib
open Optimization (legendreConj)
open TauCeti (fenchelConjugate)
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2607_07094

/-! ### 1. Uniform Convergence of the Variation Integral -/

section UniformIntegralConvergence

/-- Continuity of the gradient of a `ContDiff ℝ 1` function on a complete inner product space. -/
private lemma continuous_gradient_of_contDiff_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) := by
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have heq : gradient f = fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) := rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp hfd

/-- On `[1, ∞)`, the function `z ↦ z * exp (-z)` is antitone. -/
private lemma mul_exp_neg_antitoneOn_Ici_one :
    AntitoneOn (fun z : ℝ ↦ z * Real.exp (-z)) (Set.Ici (1 : ℝ)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (fun z _ ↦ (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousWithinAt)
    (fun z _ ↦
      ((hasDerivAt_id z).mul (hasDerivAt_id z).neg.exp).differentiableAt.differentiableWithinAt)
    fun z hz ↦ ?_
  rw [interior_Ici] at hz
  have hz1 : 1 ≤ z := le_of_lt hz
  have hd : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t)) ((1 - z) * Real.exp (-z)) z := by
    convert (hasDerivAt_id z).mul (hasDerivAt_id z).neg.exp using 1
    · ext t; rfl
    · simp only [id_eq, Pi.neg_apply]; ring
  rw [hd.deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)

/-- Radial derivative of `r ↦ (φ_s (r • u)).toReal`. -/
private lemma hasDerivAt_radial_lpAsplundPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p s : ℝ} (hp : 1 < p) (hs : 0 ≤ s)
    (u : E) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (lpAsplundPath p φ ψ s (t • u)).toReal)
      ⟪gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) (r • u), u⟫_ℝ r := by
  have hφs := inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp hs
  have hd :=
    (hφs.contDiff_one.differentiable one_ne_zero (r • u)).hasGradientAt.hasFDerivAt.comp_hasDerivAt
      r ((hasDerivAt_id r).smul_const u)
  rw [InnerProductSpace.toDual_apply_apply, one_smul] at hd
  exact hd

/-- Radial Legendre integration-by-parts identity along a unit vector `u` at radius `r > 0`. -/
private lemma radial_legendre_integrand_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p s : ℝ} (hp : 1 < p) (hs : 0 ≤ s)
    (k : ℕ) (u : sphere (0 : E) 1) {r : ℝ} :
    let h : ℝ → ℝ := fun t ↦ (lpAsplundPath p φ ψ s (t • (u : E))).toReal
    let h' : ℝ → ℝ := fun t ↦
      ⟪gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) (t • (u : E)), (u : E)⟫_ℝ
    r ^ k * (Real.exp (-h r) *
      lpRadialPath p φ ψ s (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) (r • (u : E)))) =
      (r ^ (k + 1) * h' r * Real.exp (-h r) - ((k + 1 : ℕ) : ℝ) * r ^ k * Real.exp (-h r)) +
        (((k + 1 : ℕ) : ℝ) - h r) * (r ^ k * Real.exp (-h r)) := by
  intro h h'
  have hφs := inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp hs
  have hx_int : r • (u : E) ∈ interior {z : E | lpAsplundPath p φ ψ s z ≠ ⊤} := by
    rw [eq_univ_of_forall (s := {z : E | lpAsplundPath p φ ψ s z ≠ ⊤}) hφs.ne_top, interior_univ]
    exact mem_univ _
  have hfy := Optimization.toReal_add_legendreConj_gradient_eq hφs.inClassL0.inGamma0
    (isLegendre_of_inClassL0Prime hφs) hx_int
  rw [legendreConj_lpAsplundPath hφ hψ hp hs, real_inner_smul_right] at hfy
  change h r + lpRadialPath p φ ψ s
    (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) (r • (u : E))) = r * h' r at hfy
  have hrad_eq : lpRadialPath p φ ψ s
      (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) (r • (u : E))) = r * h' r - h r :=
    eq_sub_of_add_eq' hfy
  rw [hrad_eq, pow_succ]
  ring

/-- Derivative of `t ↦ -(t ^ (k + 1) * exp (-h t))`. -/
private lemma hasDerivAt_neg_pow_mul_exp_neg_radial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p s : ℝ} (hp : 1 < p) (hs : 0 ≤ s)
    (k : ℕ) (u : E) (r : ℝ) :
    let h : ℝ → ℝ := fun t ↦ (lpAsplundPath p φ ψ s (t • u)).toReal
    let h' : ℝ → ℝ := fun t ↦
      ⟪gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) (t • u), u⟫_ℝ
    HasDerivAt (fun t : ℝ ↦ -(t ^ (k + 1) * Real.exp (-h t)))
      (r ^ (k + 1) * h' r * Real.exp (-h r) - ((k + 1 : ℕ) : ℝ) * r ^ k * Real.exp (-h r)) r := by
  intro h h'
  have hd1 := hasDerivAt_pow (k + 1) r
  have hd2 := (hasDerivAt_radial_lpAsplundPath hφ hψ hp hs u r).neg.exp
  convert (hd1.mul hd2).neg using 1
  dsimp only [h, h', Pi.neg_apply]
  simp only [Nat.add_sub_cancel]
  ring

/-- Decay at `+∞` of `-(t ^ (k + 1) * exp (-h t))` under linear lower growth of `h`. -/
private lemma tendsto_neg_pow_mul_exp_neg_atTop {k : ℕ} {a b : ℝ} (ha : 0 < a) {h : ℝ → ℝ}
    (hh : ∀ t : ℝ, 0 < t → a * t + b ≤ h t) :
    Tendsto (fun t : ℝ ↦ -(t ^ (k + 1) * Real.exp (-h t))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ ↦ t ^ (k + 1) * Real.exp (-h t)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ (Real.exp (-b) / a ^ (k + 1)) *
        ((a * t) ^ (k + 1) * Real.exp (-(a * t)))) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).comp
        (tendsto_id.const_mul_atTop ha)).const_mul (Real.exp (-b) / a ^ (k + 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦
        mul_nonneg (pow_nonneg ht.le _) (Real.exp_nonneg _))
      (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
    have hexp : Real.exp (-h t) ≤ Real.exp (-b) * Real.exp (-(a * t)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hh t ht])
    have hpow : t ^ (k + 1) = (a ^ (k + 1))⁻¹ * (a * t) ^ (k + 1) := by
      rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_pos ha _).ne', one_mul]
    calc t ^ (k + 1) * Real.exp (-h t)
        ≤ t ^ (k + 1) * (Real.exp (-b) * Real.exp (-(a * t))) :=
          mul_le_mul_of_nonneg_left hexp (pow_nonneg ht.le _)
      _ = (Real.exp (-b) / a ^ (k + 1)) * ((a * t) ^ (k + 1) * Real.exp (-(a * t))) := by
          rw [hpow, div_eq_mul_inv]; ring
  simpa using h0.neg

/-- One-dimensional radial tail bound on `(R, ∞)` uniform in `s ∈ [0, 1]` and `u ∈ sphere 0 1`. -/
private lemma radial_setIntegral_Ioi_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p : ℝ} (hp : 1 < p)
    {a b : ℝ} (ha : 0 < a)
    (hab : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, a * ‖x‖ + b ≤ (lpAsplundPath p φ ψ s x).toReal)
    (k : ℕ) {R : ℝ} (hR1 : 1 ≤ R) (hRab : 1 ≤ a * R + b)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (u : sphere (0 : E) 1) :
    let g : ℝ → ℝ := fun r ↦ r ^ k * (Real.exp (-(lpAsplundPath p φ ψ s (r • (u : E))).toReal) *
      lpRadialPath p φ ψ s
        (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) (r • (u : E))))
    IntegrableOn g (Set.Ioi R) ∧
      ∫ r in Set.Ioi R, g r ≤
        R ^ (k + 1) * Real.exp (-(a * R + b)) +
          ∫ r in Set.Ioi R, (((k + 1 : ℕ) : ℝ) + a * r + b) * r ^ k * Real.exp (-(a * r + b)) := by
  intro g
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hφs := inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp hs.1
  let h : ℝ → ℝ := fun t ↦ (lpAsplundPath p φ ψ s (t • (u : E))).toReal
  let h' : ℝ → ℝ := fun t ↦
    ⟪gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) (t • (u : E)), (u : E)⟫_ℝ
  let G : ℝ → ℝ := fun t ↦ -(t ^ (k + 1) * Real.exp (-h t))
  let G' : ℝ → ℝ := fun t ↦
    t ^ (k + 1) * h' t * Real.exp (-h t) - ((k + 1 : ℕ) : ℝ) * t ^ k * Real.exp (-h t)
  let domPoly : ℝ → ℝ := fun r ↦
    (((k + 1 : ℕ) : ℝ) + a * r + b) * r ^ k * Real.exp (-(a * r + b))
  have hh_lin : ∀ r : ℝ, 0 < r → a * r + b ≤ h r := by
    intro r hr
    have h1 := hab s hs (r • (u : E))
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one] at h1
    exact h1
  have h_cont : Continuous h :=
    hφs.contDiff_one.continuous.comp (continuous_id.smul continuous_const)
  have hh'_cont : Continuous h' :=
    ((continuous_gradient_of_contDiff_one hφs.contDiff_one).comp
      (continuous_id.smul continuous_const)).inner continuous_const
  have hrem_cont : Continuous (fun r : ℝ ↦ ((k + 1 : ℕ) : ℝ) * r ^ k * Real.exp (-h r)) :=
    (continuous_const.mul (continuous_pow k)).mul (Real.continuous_exp.comp h_cont.neg)
  have hdomPoly_int : IntegrableOn domPoly (Set.Ioi (0 : ℝ)) := by
    have h1 := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k ha).const_mul
      ((((k + 1 : ℕ) : ℝ) + b) * Real.exp (-b))
    have h2 := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (k + 1) ha).const_mul
      (a * Real.exp (-b))
    refine IntegrableOn.congr_fun (h1.add h2) (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp only [domPoly, Pi.add_apply]
    rw [neg_add, Real.exp_add, pow_succ]
    ring
  have hrem_int : IntegrableOn (fun r : ℝ ↦ ((k + 1 : ℕ) : ℝ) * r ^ k * Real.exp (-h r))
      (Set.Ioi (0 : ℝ)) := by
    refine ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k ha).const_mul
      (((k + 1 : ℕ) : ℝ) * Real.exp (-b))).mono' hrem_cont.aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioi |>.mono fun r (hr : 0 < r) ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp : Real.exp (-h r) ≤ Real.exp (-b) * Real.exp (-(a * r)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hh_lin r hr])
    calc ((k + 1 : ℕ) : ℝ) * r ^ k * Real.exp (-h r)
        ≤ ((k + 1 : ℕ) : ℝ) * r ^ k * (Real.exp (-b) * Real.exp (-(a * r))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) * Real.exp (-b) * (r ^ k * Real.exp (-(a * r))) := by ring
  have hG'_nonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ r ^ (k + 1) * h' r * Real.exp (-h r) := by
    intro r (hr : 0 < r)
    have hx_int : r • (u : E) ∈ interior {z : E | lpAsplundPath p φ ψ s z ≠ ⊤} := by
      rw [eq_univ_of_forall (s := {z : E | lpAsplundPath p φ ψ s z ≠ ⊤}) hφs.ne_top, interior_univ]
      exact mem_univ _
    have hfy := Optimization.toReal_add_legendreConj_gradient_eq hφs.inClassL0.inGamma0
      (isLegendre_of_inClassL0Prime hφs) hx_int
    rw [legendreConj_lpAsplundPath hφ hψ hp hs.1, real_inner_smul_right] at hfy
    have hr_h' : 0 ≤ r * h' r := by
      have h1 : 0 ≤ (lpAsplundPath p φ ψ s (r • (u : E))).toReal :=
        EReal.toReal_nonneg (hφs.inClassL0.nonneg _)
      have h2 : 0 ≤ lpRadialPath p φ ψ s
          (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) (r • (u : E))) :=
        lpRadialPath_nonneg hφ hψ hs.1 _
      linarith
    have hh'_nn : 0 ≤ h' r := nonneg_of_mul_nonneg_right hr_h' hr
    exact mul_nonneg (mul_nonneg (pow_nonneg hr.le _) hh'_nn) (Real.exp_nonneg _)
  have hG_deriv : ∀ r ∈ Set.Ici R, HasDerivAt G (G' r) r := fun r _ ↦
    hasDerivAt_neg_pow_mul_exp_neg_radial hφ hψ hp hs.1 k (u : E) r
  have hG_tendsto : Tendsto G atTop (𝓝 0) :=
    tendsto_neg_pow_mul_exp_neg_atTop ha hh_lin
  have hrem_R :
      IntegrableOn (fun r : ℝ ↦ ((k + 1 : ℕ) : ℝ) * r ^ k * Real.exp (-h r)) (Set.Ioi R) :=
    hrem_int.mono_set (Set.Ioi_subset_Ioi hR_pos.le)
  have hf1_cont : Continuous (fun r : ℝ ↦ r ^ (k + 1) * h' r * Real.exp (-h r)) :=
    ((continuous_pow (k + 1)).mul hh'_cont).mul (Real.continuous_exp.comp h_cont.neg)
  have hG'_sub_int :
      IntegrableOn (fun r : ℝ ↦ r ^ (k + 1) * h' r * Real.exp (-h r)) (Set.Ioi R) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (R ^ (k + 1) * Real.exp (-h R) +
        ∫ r in Set.Ioi R, ((k + 1 : ℕ) : ℝ) * r ^ k * Real.exp (-h r)) R
      (fun _ ↦ hf1_cont.integrableOn_Ioc) tendsto_id ?_
    filter_upwards [eventually_gt_atTop R] with T (hRT : R < T)
    have hftc : ∫ r in R..T, G' r = G T - G R :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr ↦ hG_deriv r ((Set.uIcc_of_le hRT.le ▸ hr).1))
        ((hf1_cont.sub hrem_cont).intervalIntegrable R T)
    rw [intervalIntegral.integral_sub (hf1_cont.intervalIntegrable R T)
      (hrem_cont.intervalIntegrable R T)] at hftc
    have hGT_nonpos : G T ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg (pow_nonneg (hR_pos.trans hRT).le _) (Real.exp_nonneg _))
    have hrem_le : ∫ r in R..T, ((k + 1 : ℕ) : ℝ) * r ^ k * Real.exp (-h r) ≤
        ∫ r in Set.Ioi R, ((k + 1 : ℕ) : ℝ) * r ^ k * Real.exp (-h r) := by
      rw [intervalIntegral.integral_of_le hRT.le]
      exact setIntegral_mono_set hrem_R
        (ae_restrict_mem measurableSet_Ioi |>.mono fun r (hr : R < r) ↦ by
          have := Nat.cast_nonneg (α := ℝ) (k + 1)
          exact mul_nonneg (mul_nonneg this (pow_nonneg (hR_pos.trans hr).le k))
            (Real.exp_nonneg _))
        (ae_of_all _ fun r (hr : r ∈ Set.Ioc R T) ↦ hr.1)
    have hnorm_eq : ∫ r in R..T, ‖r ^ (k + 1) * h' r * Real.exp (-h r)‖ =
        ∫ r in R..T, r ^ (k + 1) * h' r * Real.exp (-h r) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hRT.le] at hr
      exact Real.norm_of_nonneg (hG'_nonneg r (hR_pos.trans_le hr.1))
    dsimp only [id]
    rw [hnorm_eq]
    dsimp only [G] at hftc hGT_nonpos
    linarith
  have hG'_int : IntegrableOn G' (Set.Ioi R) := hG'_sub_int.sub hrem_R
  have hG'_integral : ∫ r in Set.Ioi R, G' r = R ^ (k + 1) * Real.exp (-h R) := by
    have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv hG'_int hG_tendsto
    dsimp only [G] at h1
    linarith
  have hg_cont : Continuous g := by
    have hg_rad : Continuous (fun r : ℝ ↦ lpRadialPath p φ ψ s
        (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) (r • (u : E)))) := by
      have hp0 : 0 < p := by linarith
      have hφ_cont : Continuous (legendreConj φ) :=
        (inClassL0Prime_fenchelConjugate hφ).contDiff_one.continuous
      have hψ_cont : Continuous (legendreConj ψ) :=
        (inClassL0Prime_fenchelConjugate hψ).contDiff_one.continuous
      have hG_cont : Continuous (fun r : ℝ ↦
          gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) (r • (u : E))) :=
        (continuous_gradient_of_contDiff_one hφs.contDiff_one).comp
          (continuous_id.smul continuous_const)
      refine Continuous.rpow (Continuous.add
        ((hφ_cont.comp hG_cont).rpow_const fun _ ↦ Or.inr hp0.le)
        (continuous_const.mul ((hψ_cont.comp hG_cont).rpow_const fun _ ↦ Or.inr hp0.le)))
        continuous_const fun _ ↦ Or.inr (one_div_pos.mpr hp0)
    exact (continuous_pow k).mul ((Real.continuous_exp.comp h_cont.neg).mul hg_rad)
  have hg_le_maj : ∀ r ∈ Set.Ioi R, g r ≤ G' r + domPoly r := by
    intro r (hr : R < r)
    have hr_pos : 0 < r := hR_pos.trans hr
    have hab_r : 1 ≤ a * r + b := by nlinarith
    have hhr_ge : a * r + b ≤ h r := hh_lin r hr_pos
    have hhr_ge1 : 1 ≤ h r := hab_r.trans hhr_ge
    have hhr_nn : 0 ≤ h r := zero_le_one.trans hhr_ge1
    have hid := radial_legendre_integrand_eq hφ hψ hp hs.1 k u (r := r)
    dsimp only at hid
    have h1 : (((k + 1 : ℕ) : ℝ) - h r) * (r ^ k * Real.exp (-h r)) ≤
        (((k + 1 : ℕ) : ℝ) + h r) * (r ^ k * Real.exp (-h r)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (((k + 1 : ℕ) : ℝ) + h r) * (r ^ k * Real.exp (-h r)) =
        ((k + 1 : ℕ) : ℝ) * r ^ k * Real.exp (-h r) +
          r ^ k * (h r * Real.exp (-h r)) := by ring
    have h3 : h r * Real.exp (-h r) ≤ (a * r + b) * Real.exp (-(a * r + b)) :=
      mul_exp_neg_antitoneOn_Ici_one hab_r hhr_ge1 hhr_ge
    have h4 : Real.exp (-h r) ≤ Real.exp (-(a * r + b)) := Real.exp_le_exp.mpr (by linarith)
    have h5 : ((k + 1 : ℕ) : ℝ) * r ^ k * Real.exp (-h r) + r ^ k * (h r * Real.exp (-h r)) ≤
        domPoly r := by
      dsimp only [domPoly]
      have ha_term := mul_le_mul_of_nonneg_left h4
        (mul_nonneg (Nat.cast_nonneg (k + 1)) (pow_nonneg hr_pos.le k))
      have hb_term := mul_le_mul_of_nonneg_left h3 (pow_nonneg hr_pos.le k)
      linarith [show (((k + 1 : ℕ) : ℝ) + a * r + b) * r ^ k * Real.exp (-(a * r + b)) =
        ((k + 1 : ℕ) : ℝ) * r ^ k * Real.exp (-(a * r + b)) +
          r ^ k * ((a * r + b) * Real.exp (-(a * r + b))) by ring]
    change g r = G' r + (((k + 1 : ℕ) : ℝ) - h r) * (r ^ k * Real.exp (-h r)) at hid
    linarith
  have hmaj_int : IntegrableOn (fun r : ℝ ↦ G' r + domPoly r) (Set.Ioi R) :=
    hG'_int.add (hdomPoly_int.mono_set (Set.Ioi_subset_Ioi hR_pos.le))
  have hg_int : IntegrableOn g (Set.Ioi R) :=
    hmaj_int.mono' hg_cont.aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioi |>.mono fun r hr ↦ by
        have hg_nn : 0 ≤ g r :=
          mul_nonneg (pow_nonneg (hR_pos.trans hr).le k)
            (mul_nonneg (Real.exp_nonneg _) (lpRadialPath_nonneg hφ hψ hs.1 _))
        rw [Real.norm_of_nonneg hg_nn]
        exact hg_le_maj r hr)
  refine ⟨hg_int, ?_⟩
  have hmono_int : ∫ r in Set.Ioi R, g r ≤ ∫ r in Set.Ioi R, (G' r + domPoly r) :=
    setIntegral_mono_on hg_int hmaj_int measurableSet_Ioi hg_le_maj
  rw [integral_add hG'_int (hdomPoly_int.mono_set (Set.Ioi_subset_Ioi hR_pos.le)),
    hG'_integral] at hmono_int
  have hR_exp : R ^ (k + 1) * Real.exp (-h R) ≤ R ^ (k + 1) * Real.exp (-(a * R + b)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hh_lin R hR_pos]))
      (pow_nonneg hR_pos.le _)
  linarith

/-- Majorant radial function `x ↦ exp (-φ_s(x)) * φ_s^*(∇φ_s(x))`. -/
private noncomputable def radialDomIntegrand {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (p : ℝ) (φ ψ : E → EReal) (s : ℝ) (x : E) : ℝ :=
  Real.exp (-(lpAsplundPath p φ ψ s x).toReal) *
    lpRadialPath p φ ψ s (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) x)

/-- Integrability and uniform tail decay of `radialDomIntegrand` for `s ∈ [0, 1]`. -/
private theorem integrable_and_tendstoUniformly_radialDomIntegrand {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {φ ψ : E → EReal} (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p : ℝ} (hp : 1 < p)
    (hadm : IsAdmissiblePerturbation p φ ψ) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, Integrable (radialDomIntegrand p φ ψ s) μ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ R : ℝ, A₀ < R → ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∫ x in (ball (0 : E) R)ᶜ, radialDomIntegrand p φ ψ s x ∂μ < ε := by
  have hp0 : 0 < p := by linarith
  have hφ_cont : Continuous (legendreConj φ) :=
    (inClassL0Prime_fenchelConjugate hφ).contDiff_one.continuous
  have hψ_cont : Continuous (legendreConj ψ) :=
    (inClassL0Prime_fenchelConjugate hψ).contDiff_one.continuous
  have hdom_cont : ∀ s : ℝ, 0 ≤ s → Continuous (radialDomIntegrand p φ ψ s) := by
    intro s hs
    have hφs := inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp hs
    have hG_cont : Continuous (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal)) :=
      continuous_gradient_of_contDiff_one hφs.contDiff_one
    have hrad_cont : Continuous (fun x : E ↦
        lpRadialPath p φ ψ s (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) x)) :=
      Continuous.rpow (Continuous.add
        ((hφ_cont.comp hG_cont).rpow_const fun _ ↦ Or.inr hp0.le)
        (continuous_const.mul ((hψ_cont.comp hG_cont).rpow_const fun _ ↦ Or.inr hp0.le)))
        continuous_const fun _ ↦ Or.inr (one_div_pos.mpr hp0)
    exact (Real.continuous_exp.comp hφs.contDiff_one.continuous.neg).mul hrad_cont
  have hdom_nn : ∀ s : ℝ, 0 ≤ s → ∀ x : E, 0 ≤ radialDomIntegrand p φ ψ s x := fun s hs x ↦
    mul_nonneg (Real.exp_nonneg _) (lpRadialPath_nonneg hφ hψ hs _)
  by_cases hdim : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hdim
    refine ⟨fun s hs ↦ ?_, fun ε hε ↦ ⟨1, zero_lt_one, fun R hR s _ ↦ ?_⟩⟩
    · have huniv : (Set.univ : Set E) = closedBall (0 : E) 1 := by
        ext x; simp [Subsingleton.elim x 0]
      rw [← integrableOn_univ, huniv]
      exact (hdom_cont s hs.1).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    · have hempty : (ball (0 : E) R)ᶜ = ∅ := by
        ext x
        simp only [mem_compl_iff, mem_ball, dist_eq_norm, Subsingleton.elim x 0, sub_self,
          norm_zero, mem_empty_iff_false, iff_false, not_not]
        linarith
      rw [hempty, setIntegral_empty]
      exact hε
  · have hdim_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hdim
    have : Nontrivial E := Module.finrank_pos_iff.mp hdim_pos
    set k : ℕ := Module.finrank ℝ E - 1
    obtain ⟨a, ha_pos, b, hab⟩ :=
      exists_uniform_linear_lower_bound_lpAsplundPath hφ hψ hp hadm
    set R₀ : ℝ := max 1 ((1 - b) / a)
    have hR₀_1 : 1 ≤ R₀ := le_max_left _ _
    have hR₀_ab : 1 ≤ a * R₀ + b := by
      have h1 : (1 - b) / a ≤ R₀ := le_max_right _ _
      have h2 := (div_le_iff₀ ha_pos).mp h1
      linarith
    let domPoly : ℝ → ℝ := fun r ↦
      (((k + 1 : ℕ) : ℝ) + a * r + b) * r ^ k * Real.exp (-(a * r + b))
    let tailMajorant : ℝ → ℝ := fun R ↦
      R ^ (k + 1) * Real.exp (-(a * R + b)) + ∫ r in Set.Ioi R, domPoly r
    have hdomPoly_int : IntegrableOn domPoly (Set.Ioi (0 : ℝ)) := by
      have h1 := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k ha_pos).const_mul
        ((((k + 1 : ℕ) : ℝ) + b) * Real.exp (-b))
      have h2 := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (k + 1) ha_pos).const_mul
        (a * Real.exp (-b))
      refine IntegrableOn.congr_fun (h1.add h2) (fun r _ ↦ ?_) measurableSet_Ioi
      dsimp only [domPoly, Pi.add_apply]
      rw [neg_add, Real.exp_add, pow_succ]
      ring
    have htail_Ioi : ∀ {R : ℝ} (hR : R₀ ≤ R) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
        (u : sphere (0 : E) 1),
        IntegrableOn (fun r : ℝ ↦ r ^ k * radialDomIntegrand p φ ψ s (r • (u : E))) (Set.Ioi R) ∧
          ∫ r in Set.Ioi R, r ^ k * radialDomIntegrand p φ ψ s (r • (u : E)) ≤ tailMajorant R := by
      intro R hR s hs u
      have hR1 : 1 ≤ R := hR₀_1.trans hR
      have hRab : 1 ≤ a * R + b := by nlinarith
      exact radial_setIntegral_Ioi_le hφ hψ hp ha_pos hab k hR1 hRab hs u
    have hdom_int : ∀ s ∈ Set.Icc (0 : ℝ) 1, Integrable (radialDomIntegrand p φ ψ s) μ := by
      intro s hs
      have hcont_ball : ContinuousOn (fun q : sphere (0 : E) 1 × ℝ ↦
          q.2 ^ k * radialDomIntegrand p φ ψ s (q.2 • (q.1 : E)))
          (Set.univ ×ˢ Set.Icc (0 : ℝ) R₀) := by
        refine ((continuous_pow k).comp continuous_snd).continuousOn.mul ?_
        exact (hdom_cont s hs.1).continuousOn.comp
          (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).continuousOn
          fun _ _ ↦ mem_univ _
      have hcomp_sph : IsCompact ((Set.univ : Set (sphere (0 : E) 1)) ×ˢ Set.Icc (0 : ℝ) R₀) :=
        isCompact_univ.prod isCompact_Icc
      obtain ⟨M₀, hM₀⟩ := hcomp_sph.exists_bound_of_continuousOn hcont_ball
      have hM₀_nn : 0 ≤ M₀ := by
        obtain ⟨u₀, hu₀⟩ :=
          (NormedSpace.sphere_nonempty (x := (0 : E)) (r := (1 : ℝ))).mpr zero_le_one
        have hpt := hM₀ (⟨u₀, hu₀⟩, 0)
          ⟨mem_univ _, left_mem_Icc.mpr (by linarith : (0 : ℝ) ≤ R₀)⟩
        exact le_trans (norm_nonneg _) hpt
      have hslice_le : ∀ u : sphere (0 : E) 1,
          ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ k * radialDomIntegrand p φ ψ s (r • (u : E))) ≤
            ENNReal.ofReal (M₀ * R₀ + tailMajorant R₀) := by
        intro u
        have hsplit := lintegral_add_compl (f := fun r : ℝ ↦
            ENNReal.ofReal (r ^ k * radialDomIntegrand p φ ψ s (r • (u : E))))
          (s := Set.Ioc (0 : ℝ) R₀) measurableSet_Ioc
          (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_1
        have hI1 : Set.Ioc (0 : ℝ) R₀ ∩ Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) R₀ :=
          Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self
        have hI2 : (Set.Ioc (0 : ℝ) R₀)ᶜ ∩ Set.Ioi (0 : ℝ) = Set.Ioi R₀ := by
          ext r; simp only [mem_inter_iff, mem_Ioi, mem_compl_iff, mem_Ioc, not_and, not_le]
          exact ⟨fun ⟨hnot, hr0⟩ ↦ hnot hr0, fun hrR ↦ ⟨fun _ ↦ hrR, hR₀_pos.trans hrR⟩⟩
        rw [Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_restrict
          measurableSet_Ioc.compl, hI1, hI2] at hsplit
        have hpart1 : ∫⁻ r in Set.Ioc (0 : ℝ) R₀,
            ENNReal.ofReal (r ^ k * radialDomIntegrand p φ ψ s (r • (u : E))) ≤
            ENNReal.ofReal (M₀ * R₀) := by
          calc ∫⁻ r in Set.Ioc (0 : ℝ) R₀,
                ENNReal.ofReal (r ^ k * radialDomIntegrand p φ ψ s (r • (u : E)))
              ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) R₀, ENNReal.ofReal M₀ := by
                refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_
                apply ENNReal.ofReal_le_ofReal
                have hpt := hM₀ (u, r) ⟨mem_univ _, Set.Ioc_subset_Icc_self hr⟩
                rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le k)
                  (hdom_nn s hs.1 _))] at hpt
                exact hpt
            _ = ENNReal.ofReal (M₀ * R₀) := by
                rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
                  ENNReal.ofReal_mul hM₀_nn, mul_comm]
        have hpart2 : ∫⁻ r in Set.Ioi R₀,
            ENNReal.ofReal (r ^ k * radialDomIntegrand p φ ψ s (r • (u : E))) ≤
            ENNReal.ofReal (tailMajorant R₀) := by
          obtain ⟨hint_R₀, hle_R₀⟩ := htail_Ioi le_rfl hs u
          rw [← ofReal_integral_eq_lintegral_ofReal hint_R₀
            (ae_restrict_mem measurableSet_Ioi |>.mono fun r (hr : R₀ < r) ↦
              mul_nonneg (pow_nonneg (hR₀_pos.trans hr).le k) (hdom_nn s hs.1 _))]
          exact ENNReal.ofReal_le_ofReal hle_R₀
        rw [← hsplit, ENNReal.ofReal_add (mul_nonneg hM₀_nn hR₀_pos.le)
          (add_nonneg (mul_nonneg (pow_nonneg hR₀_pos.le _) (Real.exp_nonneg _))
            (setIntegral_nonneg measurableSet_Ioi fun r (hr : R₀ < r) ↦ by
              have h1 : 1 ≤ a * r + b := by nlinarith
              have h2 : 0 ≤ ((k + 1 : ℕ) : ℝ) + a * r + b := by
                have := Nat.cast_nonneg (α := ℝ) (k + 1)
                linarith
              exact mul_nonneg (mul_nonneg h2 (pow_nonneg (hR₀_pos.trans hr).le k))
                (Real.exp_nonneg _)))]
        exact add_le_add hpart1 hpart2
      have hlint_lt : ∫⁻ x, ENNReal.ofReal (radialDomIntegrand p φ ψ s x) ∂μ < ⊤ := by
        rw [show (fun x ↦ ENNReal.ofReal (radialDomIntegrand p φ ψ s x)) =
              ENNReal.ofReal ∘ radialDomIntegrand p φ ψ s from rfl,
          TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
            (ENNReal.measurable_ofReal.comp (hdom_cont s hs.1).measurable)]
        calc ∫⁻ u : sphere (0 : E) 1, (∫⁻ r in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (r ^ k) * ENNReal.ofReal (radialDomIntegrand p φ ψ s (r • (u : E))))
              ∂μ.toSphere
            = ∫⁻ u : sphere (0 : E) 1, (∫⁻ r in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (r ^ k * radialDomIntegrand p φ ψ s (r • (u : E)))) ∂μ.toSphere := by
              refine lintegral_congr fun u ↦ setLIntegral_congr_fun measurableSet_Ioi ?_
              intro r (hr : 0 < r)
              exact (ENNReal.ofReal_mul (pow_nonneg hr.le k)).symm
          _ ≤ ∫⁻ _ : sphere (0 : E) 1, ENNReal.ofReal (M₀ * R₀ + tailMajorant R₀) ∂μ.toSphere :=
              lintegral_mono hslice_le
          _ < ⊤ := by
              rw [lintegral_const]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ.toSphere Set.univ)
      refine ⟨(hdom_cont s hs.1).aestronglyMeasurable, ?_⟩
      rwa [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (hdom_nn s hs.1))]
    refine ⟨hdom_int, fun ε hε ↦ ?_⟩
    have hterm2_lim : Tendsto (fun R : ℝ ↦ ∫ r in Set.Ioi R, domPoly r) atTop (𝓝 0) := by
      have hanti : Antitone (fun n : ℕ ↦ Set.Ioi (n : ℝ)) := fun m n hmn ↦
        Set.Ioi_subset_Ioi (Nat.cast_le.mpr hmn)
      have hinter : (⋂ n : ℕ, Set.Ioi (n : ℝ)) = ∅ := by
        ext r; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
        exact exists_nat_ge r
      have hnat_lim : Tendsto (fun n : ℕ ↦ ∫ r in Set.Ioi (n : ℝ), domPoly r) atTop (𝓝 0) := by
        have ht := hanti.tendsto_setIntegral (fun _ ↦ measurableSet_Ioi)
          (hdomPoly_int.mono_set (Set.Ioi_subset_Ioi (Nat.cast_nonneg 0)))
        rwa [hinter, setIntegral_empty] at ht
      rw [Metric.tendsto_atTop] at hnat_lim ⊢
      intro δ hδ
      obtain ⟨N₀, hN₀⟩ := hnat_lim δ hδ
      let N : ℕ := max N₀ (Nat.ceil R₀)
      have hN_ge_R₀ : R₀ ≤ (N : ℝ) := (Nat.le_ceil R₀).trans (Nat.cast_le.mpr (le_max_right _ _))
      have hdom_nonneg_N : ∀ r : ℝ, (N : ℝ) < r → 0 ≤ domPoly r := by
        intro r hr
        have hR_lt : R₀ < r := lt_of_le_of_lt hN_ge_R₀ hr
        have h1 : 1 ≤ a * r + b := by nlinarith
        have h2 : 0 ≤ ((k + 1 : ℕ) : ℝ) + a * r + b := by
          have := Nat.cast_nonneg (α := ℝ) (k + 1); linarith
        exact mul_nonneg (mul_nonneg h2 (pow_nonneg ((Nat.cast_nonneg N).trans hr.le) k))
          (Real.exp_nonneg _)
      refine ⟨(N : ℝ), fun R hR ↦ ?_⟩
      have hle_N : ∫ r in Set.Ioi R, domPoly r ≤ ∫ r in Set.Ioi (N : ℝ), domPoly r :=
        setIntegral_mono_set (hdomPoly_int.mono_set (Set.Ioi_subset_Ioi (Nat.cast_nonneg N)))
          (ae_restrict_mem measurableSet_Ioi |>.mono fun r hr ↦ hdom_nonneg_N r hr)
          (ae_of_all _ fun r (hr : R < r) ↦ hR.trans_lt hr)
      have hnn_R : 0 ≤ ∫ r in Set.Ioi R, domPoly r :=
        setIntegral_nonneg measurableSet_Ioi fun r (hr : R < r) ↦ hdom_nonneg_N r (hR.trans_lt hr)
      have hN_lt := hN₀ N (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans hnn_R hle_N)] at hN_lt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_R]
      exact lt_of_le_of_lt hle_N hN_lt
    have htail_lim : Tendsto tailMajorant atTop (𝓝 0) := by
      have hterm1 : Tendsto (fun R : ℝ ↦ R ^ (k + 1) * Real.exp (-(a * R + b))) atTop (𝓝 0) := by
        simpa using (tendsto_neg_pow_mul_exp_neg_atTop (k := k) ha_pos
          (fun _ _ ↦ le_rfl)).neg
      simpa [tailMajorant] using hterm1.add hterm2_lim
    set C_sph : ℝ := μ.toSphere.real Set.univ + 1
    have hCsph_pos : 0 < C_sph := by
      have : 0 ≤ μ.toSphere.real Set.univ := ENNReal.toReal_nonneg
      linarith
    obtain ⟨A₁, hA₁⟩ :=
      eventually_atTop.mp (htail_lim.eventually (gt_mem_nhds (div_pos hε hCsph_pos)))
    set A₀ : ℝ := max R₀ A₁
    have hA₀_pos : 0 < A₀ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hR₀_1) (le_max_left _ _)
    refine ⟨A₀, hA₀_pos, fun R hR s hs ↦ ?_⟩
    have hR_R₀ : R₀ ≤ R := (le_max_left R₀ A₁).trans hR.le
    have hR_A₁ : A₁ ≤ R := (le_max_right R₀ A₁).trans hR.le
    have hR_pos : 0 < R := hA₀_pos.trans hR
    have hind_int : Integrable ((ball (0 : E) R)ᶜ.indicator (radialDomIntegrand p φ ψ s)) μ :=
      (hdom_int s hs).indicator isOpen_ball.isClosed_compl.measurableSet
    rw [← integral_indicator isOpen_ball.isClosed_compl.measurableSet,
      TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hind_int]
    have hslice_bound : ∀ u : sphere (0 : E) 1,
        ∫ r in Set.Ioi (0 : ℝ),
          r ^ k • (ball (0 : E) R)ᶜ.indicator (radialDomIntegrand p φ ψ s) (r • (u : E)) ≤
          tailMajorant R := by
      intro u
      have heq_ind : Set.EqOn
          (fun r : ℝ ↦
            r ^ k • (ball (0 : E) R)ᶜ.indicator (radialDomIntegrand p φ ψ s) (r • (u : E)))
          ((Set.Ici R).indicator
            (fun r : ℝ ↦ r ^ k * radialDomIntegrand p φ ψ s (r • (u : E))))
          (Set.Ioi (0 : ℝ)) := by
        intro r (hr : 0 < r)
        have hmem : r • (u : E) ∈ (ball (0 : E) R)ᶜ ↔ r ∈ Set.Ici R := by
          simp only [mem_compl_iff, mem_ball, dist_zero_right, norm_smul,
            Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one, mem_Ici, not_lt]
        dsimp only
        by_cases hrR : r ∈ Set.Ici R
        · rw [Set.indicator_of_mem (hmem.mpr hrR), Set.indicator_of_mem hrR, smul_eq_mul]
        · rw [Set.indicator_of_notMem (mt hmem.mp hrR), Set.indicator_of_notMem hrR, smul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi heq_ind,
        integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        Set.inter_eq_left.mpr (Set.Ici_subset_Ioi.mpr hR_pos),
        integral_Ici_eq_integral_Ioi]
      exact (htail_Ioi hR_R₀ hs u).2
    have hsph_int : Integrable (fun u : sphere (0 : E) 1 ↦ ∫ r in Set.Ioi (0 : ℝ),
        r ^ k • (ball (0 : E) R)ᶜ.indicator (radialDomIntegrand p φ ψ s) (r • (u : E)))
        μ.toSphere := by
      have h1 :=
        (TauCeti.integrable_and_integral_eq_integral_prod_toSphere _ hind_int).1.integral_prod_left
      refine h1.congr (Filter.Eventually.of_forall fun u ↦ ?_)
      exact TauCeti.integral_volumeIoiPow k
        (fun r : ℝ ↦ (ball (0 : E) R)ᶜ.indicator (radialDomIntegrand p φ ψ s) (r • (u : E)))
    calc ∫ u : sphere (0 : E) 1, (∫ r in Set.Ioi (0 : ℝ),
          r ^ k • (ball (0 : E) R)ᶜ.indicator (radialDomIntegrand p φ ψ s) (r • (u : E)))
          ∂μ.toSphere
        ≤ ∫ _ : sphere (0 : E) 1, tailMajorant R ∂μ.toSphere :=
          integral_mono hsph_int (integrable_const _) hslice_bound
      _ = μ.toSphere.real Set.univ * tailMajorant R := by
          rw [integral_const, Measure.real, smul_eq_mul]
      _ < ε := by
          have htm_lt := hA₁ R hR_A₁
          have hmul : μ.toSphere.real Set.univ * tailMajorant R ≤
              μ.toSphere.real Set.univ * (ε / C_sph) :=
            mul_le_mul_of_nonneg_left htm_lt.le ENNReal.toReal_nonneg
          have hlt2 : μ.toSphere.real Set.univ * (ε / C_sph) < ε := by
            rw [mul_div_assoc', div_lt_iff₀ hCsph_pos]
            dsimp only [C_sph]
            nlinarith
          exact lt_of_le_of_lt hmul hlt2

/-- Integrability of the $t$-derivative $\partial_t e^{-\varphi_t(x)} =
\frac{1}{p} e^{-\varphi_t(x)} F(t, x)$ for every $t \in [0, 1]$. -/
theorem integrable_exp_neg_mul_perturbationIntegrand {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p : ℝ} (hp : 1 < p)
    (hadm : IsAdmissiblePerturbation p φ ψ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x : E ↦
      Real.exp (-(lpAsplundPath p φ ψ s x).toReal) *
        ((1 / p) * perturbationIntegrand p φ ψ s x)) μ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_rpow_le_of_isAdmissiblePerturbation hφ hψ hp hadm
  obtain ⟨hdom_int, _⟩ := integrable_and_tendstoUniformly_radialDomIntegrand μ hφ hψ hp hadm
  have hcont := continuousOn_dt_exp_neg_lpAsplundPath hφ hψ hp hadm
  have hcont_s : Continuous (fun x : E ↦
      Real.exp (-(lpAsplundPath p φ ψ s x).toReal) *
        ((1 / p) * perturbationIntegrand p φ ψ s x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    have h1 : ContinuousWithinAt
        (fun q : E × ℝ ↦ Real.exp (-(lpAsplundPath p φ ψ q.2 q.1).toReal) *
          ((1 / p) * perturbationIntegrand p φ ψ q.2 q.1))
        (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) (x, s) :=
      hcont (x, s) ⟨mem_univ x, hs⟩
    have hslice : ContinuousWithinAt (fun z : E ↦ (z, s)) Set.univ x :=
      (continuous_id.prodMk continuous_const).continuousWithinAt
    have hcomp := ContinuousWithinAt.comp
      (g := fun q : E × ℝ ↦ Real.exp (-(lpAsplundPath p φ ψ q.2 q.1).toReal) *
        ((1 / p) * perturbationIntegrand p φ ψ q.2 q.1))
      (f := fun z : E ↦ (z, s))
      h1 hslice (fun z _ ↦ ⟨mem_univ z, hs⟩)
    exact hcomp.continuousAt Filter.univ_mem
  refine ((hdom_int s hs).const_mul ((1 / p) * c⁻¹)).mono' hcont_s.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ Real.exp (-(lpAsplundPath p φ ψ s x).toReal) *
      ((1 / p) * perturbationIntegrand p φ ψ s x) :=
    mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (one_div_nonneg.mpr hp0.le) (perturbationIntegrand_nonneg hφ hψ hp hs.1 x))
  rw [Real.norm_of_nonneg hnn]
  have hle := perturbationIntegrand_le_inv_mul_lpRadialPath hφ hψ hp hs.1 hc_pos hc x
  dsimp only [radialDomIntegrand]
  calc Real.exp (-(lpAsplundPath p φ ψ s x).toReal) *
        ((1 / p) * perturbationIntegrand p φ ψ s x)
      ≤ Real.exp (-(lpAsplundPath p φ ψ s x).toReal) *
          ((1 / p) * (c⁻¹ * lpRadialPath p φ ψ s
            (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) x))) := by
        gcongr
    _ = (1 / p) * c⁻¹ * (Real.exp (-(lpAsplundPath p φ ψ s x).toReal) *
          lpRadialPath p φ ψ s (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) x)) := by
        ring

/-- **Lemma 3.5**: The integral
$I(s) = \frac{1}{p} \int_E e^{-\varphi_s(x)} F(s, x) \, d\mu(x)$ converges uniformly for
$s \in [0, 1]$: for every $\varepsilon > 0$ there exists $A_0 > 0$ such that
$\left|\int_{B(0, R)^c} e^{-\varphi_s(x)} \frac{1}{p} F(s, x) \, d\mu(x)\right| < \varepsilon$
for all $R > A_0$ and all $s \in [0, 1]$. -/
theorem tendstoUniformly_setIntegral_compl_ball_perturbationIntegrand {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {φ ψ : E → EReal} (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p : ℝ} (hp : 1 < p)
    (hadm : IsAdmissiblePerturbation p φ ψ) :
    ∀ ε : ℝ, 0 < ε → ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ R : ℝ, A₀ < R → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |∫ x in (ball (0 : E) R)ᶜ,
        Real.exp (-(lpAsplundPath p φ ψ s x).toReal) *
          ((1 / p) * perturbationIntegrand p φ ψ s x) ∂μ| < ε := by
  have hp0 : 0 < p := by linarith
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_rpow_le_of_isAdmissiblePerturbation hφ hψ hp hadm
  obtain ⟨hdom_int, hdom_unif⟩ := integrable_and_tendstoUniformly_radialDomIntegrand μ hφ hψ hp hadm
  intro ε hε
  set κ : ℝ := (1 / p) * c⁻¹
  have hκ_pos : 0 < κ := by positivity
  obtain ⟨A₀, hA₀_pos, hA₀⟩ := hdom_unif (ε / κ) (div_pos hε hκ_pos)
  refine ⟨A₀, hA₀_pos, fun R hR s hs ↦ ?_⟩
  have hnn : 0 ≤ ∫ x in (ball (0 : E) R)ᶜ,
      Real.exp (-(lpAsplundPath p φ ψ s x).toReal) *
        ((1 / p) * perturbationIntegrand p φ ψ s x) ∂μ :=
    setIntegral_nonneg isOpen_ball.isClosed_compl.measurableSet fun x _ ↦
      mul_nonneg (Real.exp_nonneg _)
        (mul_nonneg (one_div_nonneg.mpr hp0.le) (perturbationIntegrand_nonneg hφ hψ hp hs.1 x))
  rw [abs_of_nonneg hnn]
  have hint_lhs : IntegrableOn (fun x : E ↦
      Real.exp (-(lpAsplundPath p φ ψ s x).toReal) *
        ((1 / p) * perturbationIntegrand p φ ψ s x)) (ball (0 : E) R)ᶜ μ :=
    (integrable_exp_neg_mul_perturbationIntegrand μ hφ hψ hp hadm hs).integrableOn
  have hint_rhs : IntegrableOn (fun x : E ↦ κ * radialDomIntegrand p φ ψ s x)
      (ball (0 : E) R)ᶜ μ :=
    ((hdom_int s hs).const_mul κ).integrableOn
  have hmono := setIntegral_mono_on hint_lhs hint_rhs isOpen_ball.isClosed_compl.measurableSet
    fun x _ ↦ by
      have hle := perturbationIntegrand_le_inv_mul_lpRadialPath hφ hψ hp hs.1 hc_pos hc x
      dsimp only [κ, radialDomIntegrand]
      calc Real.exp (-(lpAsplundPath p φ ψ s x).toReal) *
            ((1 / p) * perturbationIntegrand p φ ψ s x)
          ≤ Real.exp (-(lpAsplundPath p φ ψ s x).toReal) *
              ((1 / p) * (c⁻¹ * lpRadialPath p φ ψ s
                (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) x))) := by gcongr
        _ = (1 / p) * c⁻¹ * (Real.exp (-(lpAsplundPath p φ ψ s x).toReal) *
              lpRadialPath p φ ψ s (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) x)) := by
            ring
  rw [integral_const_mul] at hmono
  have hlt : κ * ∫ x in (ball (0 : E) R)ᶜ, radialDomIntegrand p φ ψ s x ∂μ < ε := by
    have h1 := mul_lt_mul_of_pos_left (hA₀ R hR s hs) hκ_pos
    rwa [mul_div_cancel₀ _ hκ_pos.ne'] at h1
  exact lt_of_le_of_lt hmono hlt

end UniformIntegralConvergence

/-! ### 2. Main First Variation Theorem (`\label{thm:main}` and `\label{thm:oldvar}`) -/

section MainFirstVariation

/-- **Theorem 1.2 (`\label{thm:main}`, existence and value of $\delta J_p(f, g)$)**:
For $f = e^{-\varphi} \in \mathscr{A}_0'$ and $g = e^{-\psi} \in \mathscr{A}_0'$ with $p > 1$ and
$g$ an admissible $p$-perturbation of $f$, the $L_p$-first variation $\delta J_p(f, g)$ exists
and equals
$$\frac{1}{p} \int_E (\psi^*(\nabla \varphi(x)))^p (\varphi^*(\nabla \varphi(x)))^{1 - p}
  e^{-\varphi(x)} \, d\mu(x).$$ -/
theorem hasFirstVariationLp_of_inClassL0Prime {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p : ℝ} (hp : 1 < p)
    (hadm : IsAdmissiblePerturbation p φ ψ) :
    HasFirstVariationLp μ p φ ψ
      ((1 / p) * ∫ x : E,
        (legendreConj ψ (gradient (fun z ↦ (φ z).toReal) x)) ^ p *
          (legendreConj φ (gradient (fun z ↦ (φ z).toReal) x)) ^ (1 - p) *
          Real.exp (-(φ x).toReal) ∂μ) := by
  let f : E → ℝ → ℝ := fun x t ↦ Real.exp (-(lpAsplundPath p φ ψ t x).toReal)
  let df : E → ℝ → ℝ := fun x t ↦
    Real.exp (-(lpAsplundPath p φ ψ t x).toReal) *
      ((1 / p) * perturbationIntegrand p φ ψ t x)
  have hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    (continuousOn_exp_neg_lpAsplundPath hφ hψ hp).mono
      (prod_mono Subset.rfl Set.Icc_subset_Ici_self)
  have hdf_cont : ContinuousOn (Function.uncurry df) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuousOn_dt_exp_neg_lpAsplundPath hφ hψ hp hadm
  have hd_Icc := hasDerivWithinAt_integral_of_tendstoUniformly (μ := μ) zero_lt_one
    hf_cont hdf_cont
    (fun x t ht ↦ hasDerivWithinAt_exp_neg_lpAsplundPath_Icc hφ hψ hp ht x)
    (fun t ht ↦ integrable_exp_neg_lpAsplundPath_of_mem_Icc μ hφ hψ hp hadm ht)
    (fun t ht ↦ integrable_exp_neg_mul_perturbationIntegrand μ hφ hψ hp hadm ht)
    (tendstoUniformly_setIntegral_compl_ball_perturbationIntegrand μ hφ hψ hp hadm)
    (left_mem_Icc.mpr zero_le_one)
  have hd_Ioi : HasDerivWithinAt (fun t : ℝ ↦ ∫ x : E, f x t ∂μ)
      (∫ x : E, df x 0 ∂μ) (Set.Ioi 0) 0 :=
    hd_Icc.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Set.Ioo_subset_Icc_self)
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (lt_irrefl 0)] at hd_Ioi
  have hval_eq : (∫ x : E, df x 0 ∂μ) =
      (1 / p) * ∫ x : E,
        (legendreConj ψ (gradient (fun z ↦ (φ z).toReal) x)) ^ p *
          (legendreConj φ (gradient (fun z ↦ (φ z).toReal) x)) ^ (1 - p) *
          Real.exp (-(φ x).toReal) ∂μ := by
    have h0_path : lpAsplundPath p φ ψ 0 = φ :=
      lpAsplundPath_zero_of_inClassL0 hφ.inClassL0 ψ hp
    dsimp only [df]
    simp only [h0_path, perturbationIntegrand_def]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  rw [hval_eq] at hd_Ioi
  rw [hasFirstVariationLp_def]
  refine hd_Ioi.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hφt := inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp ht.le
  dsimp only [f]
  rw [slope_def_field, sub_zero, totalMass_logConcaveOfPotential μ hφt.ne_top,
    totalMass_logConcaveOfPotential μ hφ.ne_top,
    lpAsplundPath_zero_of_inClassL0 hφ.inClassL0 ψ hp]

/-- **Theorem 1.2 (`\label{thm:main}`, first identity in `\eqref{eq:mainformula}`)**:
Under the hypotheses of `hasFirstVariationLp_of_inClassL0Prime`,
$$\delta J_p(f, g)
  = \frac{1}{p} \int_E (\psi^*(\nabla \varphi(x)))^p (\varphi^*(\nabla \varphi(x)))^{1 - p}
      e^{-\varphi(x)} \, d\mu(x).$$ -/
theorem firstVariationLp_eq_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p : ℝ} (hp : 1 < p)
    (hadm : IsAdmissiblePerturbation p φ ψ) :
    firstVariationLp μ p φ ψ =
      (1 / p) * ∫ x : E,
        (legendreConj ψ (gradient (fun z ↦ (φ z).toReal) x)) ^ p *
          (legendreConj φ (gradient (fun z ↦ (φ z).toReal) x)) ^ (1 - p) *
          Real.exp (-(φ x).toReal) ∂μ :=
  (hasFirstVariationLp_of_inClassL0Prime μ hφ hψ hp hadm).firstVariationLp_eq

/-- Change-of-variables identity along $\nabla \varphi$ for the Legendre pushforward measure
$\mu(f, \cdot) = (\nabla \varphi)_*(e^{-\varphi} d\mu)$ (`\eqref{eq:mainformula}`). -/
theorem integral_legendreMeasure_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) {φ ψ : E → EReal} (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ)
    (p : ℝ) :
    ∫ y : E, (legendreConj ψ y) ^ p * (legendreConj φ y) ^ (1 - p) ∂(legendreMeasure μ φ) =
      ∫ x : E,
        (legendreConj ψ (gradient (fun z ↦ (φ z).toReal) x)) ^ p *
          (legendreConj φ (gradient (fun z ↦ (φ z).toReal) x)) ^ (1 - p) *
          Real.exp (-(φ x).toReal) ∂μ := by
  have hgrad_cont : Continuous (gradient (fun x : E ↦ (φ x).toReal)) :=
    continuous_gradient_of_contDiff_one hφ.contDiff_one
  have hφ_cont : Continuous (legendreConj φ) :=
    (inClassL0Prime_fenchelConjugate hφ).contDiff_one.continuous
  have hψ_cont : Continuous (legendreConj ψ) :=
    (inClassL0Prime_fenchelConjugate hψ).contDiff_one.continuous
  have h_meas : Measurable (fun y : E ↦ (legendreConj ψ y) ^ p * (legendreConj φ y) ^ (1 - p)) :=
    ((hψ_cont.measurable.pow_const p).mul (hφ_cont.measurable.pow_const (1 - p)))
  have hdens_meas : Measurable (logConcaveOfPotential φ) := by
    have heq : logConcaveOfPotential φ =
        fun x : E ↦ ENNReal.ofReal (Real.exp (-(φ x).toReal)) :=
      funext fun x ↦ logConcaveOfPotential_apply_of_ne_top (hφ.ne_top x)
    rw [heq]
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp hφ.contDiff_one.continuous.neg).measurable
  have hdens_lt : ∀ᵐ x ∂μ, logConcaveOfPotential φ x < ⊤ :=
    Filter.Eventually.of_forall fun x ↦ by
      rw [logConcaveOfPotential_apply_of_ne_top (hφ.ne_top x)]
      exact ENNReal.ofReal_lt_top
  rw [legendreMeasure_def,
    MeasureTheory.integral_map hgrad_cont.aemeasurable h_meas.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [toReal_logConcaveOfPotential_of_ne_top (hφ.ne_top x), smul_eq_mul]
  ring

/-- **Theorem 1.2 (`\label{thm:main}`, second identity in `\eqref{eq:mainformula}`)**:
Under the hypotheses of `hasFirstVariationLp_of_inClassL0Prime`,
$$\delta J_p(f, g)
  = \frac{1}{p} \int_E (\psi^*(y))^p (\varphi^*(y))^{1 - p} \, d\mu(f, y).$$
This generalizes Theorem 1.1 of Fang, Xing, and Ye by removing the extra
determinant compatibility condition `SatisfiesDetCompatibilityCondition` (`\eqref{eq:compcond}`). -/
theorem firstVariationLp_eq_integral_legendreMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p : ℝ} (hp : 1 < p)
    (hadm : IsAdmissiblePerturbation p φ ψ) :
    firstVariationLp μ p φ ψ =
      (1 / p) * ∫ y : E,
        (legendreConj ψ y) ^ p * (legendreConj φ y) ^ (1 - p) ∂(legendreMeasure μ φ) := by
  rw [firstVariationLp_eq_integral μ hφ hψ hp hadm, integral_legendreMeasure_eq μ hφ hψ p]

/-- The determinant compatibility condition (`\eqref{eq:compcond}`) imposed in Theorem 1.1 of
Fang, Xing, and Ye (2022), which Theorem 1.2 shows
is unnecessary. -/
def SatisfiesDetCompatibilityCondition {n : ℕ} (p : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 →
    (hessianMatrix (fun z ↦ (legendreConj φ z) ^ p) y).det ≤
      k * (legendreConj φ y) ^ ((n : ℝ) * (p - 1)) * (hessianMatrix (legendreConj φ) y).det

end MainFirstVariation

/-! ### 3. Non-Vacuous Gaussian Instantiation and Errata Verification -/

section NonVacuityAndErrata

/-- The standard quadratic potential $\varphi(x) = \frac{1}{2} \|x\|^2$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def halfNormSqPotential (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)

/-- The quadratic potential $\varphi(x) = \frac{1}{2} \|x\|^2$ belongs to $\mathscr{L}_0'$ for
every $n \in \mathbb{N}$, witnessing non-vacuity of `InClassL0Prime` in arbitrary dimension. -/
theorem inClassL0Prime_halfNormSqPotential (n : ℕ) :
    InClassL0Prime (halfNormSqPotential n) := by
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hu_eq : (fun x ↦ (halfNormSqPotential n x).toReal) = u := by
    ext x; dsimp only [halfNormSqPotential, u]; exact EReal.toReal_coe _
  have hu_c2 : ContDiff ℝ 2 u :=
    contDiff_const.mul (contDiff_id.norm_sq (𝕜 := ℝ))
  have hu_fderiv : ∀ x : EuclideanSpace ℝ (Fin n), fderiv ℝ u x = innerSL ℝ x := by
    intro x
    have h1 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
    have h2 : HasFDerivAt u (innerSL ℝ x) x := by
      convert h1 using 1
      · ext z; dsimp only [u]; simp
      · ext v
        simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
          smul_eq_mul, innerSL_apply_apply]
        dsimp only [id]
        rw [real_inner_comm v x]
        ring
    exact h2.fderiv
  have hu_grad : ∀ x : EuclideanSpace ℝ (Fin n), gradient u x = x := by
    intro x
    rw [gradient, hu_fderiv x]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective (by ext w; simp)
  have hu_strict : StrictConvexOn ℝ Set.univ u := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, u]
    have hnorm_add : ‖a • x + b • y‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right]
      ring
    have hnorm_sub : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    rw [norm_sub_sq_real] at hnorm_sub
    have hdiff : a * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖y‖ ^ 2) -
        (1 / 2 : ℝ) * ‖a • x + b • y‖ ^ 2 =
        (1 / 2 : ℝ) * a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) := by
      rw [hnorm_add]
      have ha1 : a - a ^ 2 = a * b := by nlinarith
      have hb1 : b - b ^ 2 = a * b := by nlinarith
      calc a * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖y‖ ^ 2) -
            (1 / 2 : ℝ) * (a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2)
          = (1 / 2 : ℝ) * ((a - a ^ 2) * ‖x‖ ^ 2 - 2 * a * b * ⟪x, y⟫_ℝ +
              (b - b ^ 2) * ‖y‖ ^ 2) := by ring
        _ = (1 / 2 : ℝ) * (a * b * ‖x‖ ^ 2 - 2 * a * b * ⟪x, y⟫_ℝ +
              a * b * ‖y‖ ^ 2) := by rw [ha1, hb1]
        _ = (1 / 2 : ℝ) * a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) := by ring
    have hpos : 0 < (1 / 2 : ℝ) * a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) := by
      positivity
    linarith
  have hu_hess : HasSmoothPosDefHessianOffZero u := by
    refine ⟨hu_c2.contDiffOn, fun x _ v hv ↦ ?_⟩
    have hfd_fun : fderiv ℝ u = innerSL ℝ := funext hu_fderiv
    have hdual_eq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.hessianOperator u x v) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) v := by
      have h1 := DFunLike.congr_fun (TauCeti.toDual_hessianOperator u x) v
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hfd_fun,
        ContinuousLinearMap.fderiv] at h1
      exact h1
    have h1 : TauCeti.hessianOperator u x v = v :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective hdual_eq
    rw [h1, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hsuper : VariationalAnalysis.IsSupercoercive (halfNormSqPotential n) := by
    rw [VariationalAnalysis.isSupercoercive_iff]
    intro C
    refine ⟨max 1 (2 * |C|), fun x hx ↦ ?_⟩
    simp only [halfNormSqPotential, EReal.coe_le_coe_iff]
    have hx1 : 1 ≤ ‖x‖ := (le_max_left _ _).trans hx
    have hxC : 2 * |C| ≤ ‖x‖ := (le_max_right _ _).trans hx
    have hC_le : C ≤ |C| := le_abs_self C
    nlinarith [norm_nonneg x]
  have hGamma0 : VariationalAnalysis.InGamma0 (halfNormSqPotential n) := by
    refine ⟨⟨fun x ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
      (EReal.continuous_coe_iff.mpr hu_c2.continuous).lowerSemicontinuous, ?_⟩
    rw [show {p : EuclideanSpace ℝ (Fin n) × ℝ | halfNormSqPotential n p.1 ≤ p.2} =
        {p : EuclideanSpace ℝ (Fin n) × ℝ | p.1 ∈ Set.univ ∧ u p.1 ≤ p.2} by
      ext p; dsimp only [halfNormSqPotential, u]; rw [mem_ofPred_eq, mem_ofPred_eq,
        EReal.coe_le_coe_iff]; simp]
    exact hu_strict.convexOn.convex_epigraph
  refine ⟨⟨hGamma0, hsuper.isCoercive, fun x ↦ ?_, ?_⟩,
    fun x ↦ EReal.coe_ne_top _, ?_, ?_, ?_, hsuper⟩
  · simp only [halfNormSqPotential, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    positivity
  · simp [halfNormSqPotential]
  · rw [hu_eq]; exact hu_c2.of_le one_le_two
  · rw [hu_eq]; exact hu_hess
  · rw [hu_eq]; exact hu_strict

/-- The quadratic potential $\varphi(x) = \frac{1}{2} \|x\|^2$ is an admissible $p$-perturbation
of itself for every $p > 1$, witnessing joint non-vacuity of `IsAdmissiblePerturbation` on
$\mathscr{L}_0'$. -/
theorem isAdmissiblePerturbation_halfNormSqPotential (n : ℕ) {p : ℝ} (hp : 1 < p) :
    IsAdmissiblePerturbation p (halfNormSqPotential n) (halfNormSqPotential n) := by
  have hp0 : 0 < p := by linarith
  have hφ := inClassL0Prime_halfNormSqPotential n
  have hφ_star := inClassL0Prime_fenchelConjugate hφ
  refine ⟨hφ_star.ne_top, hφ_star.ne_top, 1 / 2, by norm_num, ?_⟩
  have hconv_base : ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin n) ↦
      (legendreConj (halfNormSqPotential n) y) ^ p) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hcx := hφ_star.strictConvexOn.convexOn.2 (mem_univ x) (mem_univ y) ha hb hab
    change legendreConj (halfNormSqPotential n) (a • x + b • y) ≤
      a * legendreConj (halfNormSqPotential n) x +
        b * legendreConj (halfNormSqPotential n) y at hcx
    have hnn_x := legendreConj_nonneg_of_inClassL0Prime hφ x
    have hnn_y := legendreConj_nonneg_of_inClassL0Prime hφ y
    have hnn_comb : 0 ≤ legendreConj (halfNormSqPotential n) (a • x + b • y) :=
      legendreConj_nonneg_of_inClassL0Prime hφ _
    have hrpow_conv := (convexOn_rpow hp.le).2 (mem_Ici.mpr hnn_x) (mem_Ici.mpr hnn_y)
      ha hb hab
    simp only [smul_eq_mul] at hrpow_conv ⊢
    exact (Real.rpow_le_rpow hnn_comb hcx hp0.le).trans hrpow_conv
  convert hconv_base.smul (by norm_num : (0 : ℝ) ≤ 1 / 2) using 1
  ext y
  simp only [smul_eq_mul]
  ring

/-- Counterexample for Lemma 2.6: the indicator $u = \iota_{\{1\}}$
on $\mathbb{R}$ belongs to $\mathscr{L}$ (`InClassL u`), yet its Fenchel conjugate
$u^*(y) = y$ is not bounded below on $\mathbb{R}$. -/
theorem not_bddBelow_fenchelConjugate_indicator_singleton :
    let u : ℝ → EReal := fun x ↦ if x = 1 then 0 else ⊤
    InClassL u ∧ ¬ ∃ m : ℝ, ∀ y : ℝ, (m : EReal) ≤ fenchelConjugate (innerₗ ℝ) u y := by
  intro u
  have hu_C : InClassC u := by
    refine ⟨?_, fun x ↦ ?_, ⟨1, by simp [u]⟩⟩
    · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      have hx₁ : p₁.1 = 1 := by
        by_contra hne
        simp [u, hne] at hp₁
      have hx₂ : p₂.1 = 1 := by
        by_contra hne
        simp [u, hne] at hp₂
      have hy₁ : (0 : ℝ) ≤ p₁.2 := by
        simpa [u, hx₁, EReal.coe_nonneg] using hp₁
      have hy₂ : (0 : ℝ) ≤ p₂.2 := by
        simpa [u, hx₂, EReal.coe_nonneg] using hp₂
      have hcomb_x : (a • p₁ + b • p₂).1 = 1 := by
        simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, hx₁, hx₂, mul_one]
        linarith
      have hcomb_y : (0 : ℝ) ≤ (a • p₁ + b • p₂).2 := by
        simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        positivity
      have hcomb_coe : ((0 : ℝ) : EReal) ≤ ((a • p₁ + b • p₂).2 : EReal) :=
        EReal.coe_le_coe_iff.mpr hcomb_y
      simpa [u, hcomb_x] using hcomb_coe
    · by_cases hx : x = 1 <;> simp [u, hx]
  have hu_coercive : VariationalAnalysis.IsCoercive u := by
    rw [VariationalAnalysis.isCoercive_iff_forall_exists]
    intro C
    refine ⟨2, fun x hx ↦ ?_⟩
    have hx1 : x ≠ 1 := by
      intro h1; subst h1; norm_num at hx
    simp [u, hx1]
  have hu_conj : ∀ y : ℝ, fenchelConjugate (innerₗ ℝ) u y = (y : EReal) := by
    intro y
    apply le_antisymm
    · refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_
      by_cases hx : x = 1
      · subst hx; simp [u, innerₗ_apply_apply]
      · simp [u, hx]
    · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) u 1 y
      simpa [u, innerₗ_apply_apply] using hsub
  refine ⟨⟨hu_C, hu_coercive⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  have hbad := hm (m - 1)
  rw [hu_conj (m - 1), EReal.coe_le_coe_iff] at hbad
  linarith

end NonVacuityAndErrata

end Papers.arxiv_2607_07094
