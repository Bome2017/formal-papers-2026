module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quansen Jiu, Yuhan Cao, "Periodic Solutions
   to the Steady Viscous Burgers Equation: A Constructive Example", arXiv:2608.05677,
   https://arxiv.org/abs/2608.05677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.JauslinKreissMoser.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2608_05677.ApproxSolutions
public import Papers.arxiv_2608_05677.ErrorAlgebra

import PaperLib.Analysis.ODE.NonautonomousFlow
import PaperLib.Analysis.ODE.NonlinearComparison
import PaperLib.Analysis.PDE.JauslinKreissMoser.PeriodicPillar
import PaperLib.Analysis.PDE.ViscousBurgers
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2608_05677.ErrorFlow
import Papers.arxiv_2608_05677.ErrorHigherOrder
import Papers.arxiv_2608_05677.ErrorOrderOne

/-!
# Main Theorems and Canonical Viscous Burgers Synthesis

Main results of Section 1 and Section 3 of Quansen Jiu and Yuhan Cao, *Periodic Solutions to the
Steady Viscous Burgers Equation: A Constructive Example* (`arXiv:2608.05677`):

1. **Cited Jauslin–Kreiss–Moser background (`prop_1`, `prop_2`)**: Section 1 Propositions 1.1 and
   1.2, proved from
   `PDE.jauslinKreissMoser_periodic_viscousBurgers` and
   `PDE.jauslinKreissMoser_steady_viscousBurgers`. All remaining declarations in this module depend
   only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **Error equation and main constructive existence theorems (`th_1_3`, `th_11_2`,
   `th_11_2_firstOrder`)**: Section 1 Theorems 1.3 and 1.2,
   producing `2π / ε`-periodic `C^2` error profiles `v_{n+1}` bounded uniformly in `ε` and
   `2π`-periodic `C^2` steady viscous Burgers solutions `u^ε` satisfying the asymptotic error bound
   `‖u^ε - ∑_{k=0}^n ε^k u_k‖_∞ ≤ C ε^{n+1}`.
3. **Canonical steady carrier bridge (`th_11_2_isSteadyPeriodic`)**: rescales the constructed
   `2π`-periodic solutions of `th_11_2` to `PDE.IsSteadyPeriodicViscousBurgersSol` on `[0, 1]`.
4. **Literal `\eqref{6.4}` erratum counterexample (`not_literal_eq_6_4`)**: demonstrates that
   defining `F₁(λ² y) = ∫_0^{λ² y} F(t) dt` without the `1 / λ²` chain-rule factor fails the Cauchy
   equivalence with `\eqref{6.3}` for `n = 1 ∈ ℕ_+`, `λ = 1 / 2`.

## Main declarations

* `Papers.arxiv_2608_05677.prop_1`, `Papers.arxiv_2608_05677.prop_2`
* `Papers.arxiv_2608_05677.th_1_3`, `Papers.arxiv_2608_05677.th_11_2`,
  `Papers.arxiv_2608_05677.th_11_2_firstOrder`,
  `Papers.arxiv_2608_05677.th_11_2_isSteadyPeriodic`
* `Papers.arxiv_2608_05677.not_literal_eq_6_4`

## Source correspondence

* Section 1 (`\label{prop1}`, `\eqref{1.1}`,
  `\eqref{b}`) and Section 3 (`\eqref{6.4}`).

## Formalization Notes

* Equation `\eqref{6.4}` (line 1101) omits the `1 / λ²` factor in `F₁(λ² y)` when integrating
  `F(λ² y)` (`not_literal_eq_6_4`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_05677

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff Interval Real

/-! ### Jauslin–Kreiss–Moser periodic and steady results -/

section JauslinKreissMoserSection

/-- **Proposition 1.1:** Jauslin–Kreiss–Moser global existence and uniqueness of a
smooth `ℤ²`-periodic solution `u` (with spatial coordinate first and time second, matching
`TauCeti.PDE.viscousBurgersResidual`) to `u_t - ε u_{xx} + u u_x = F_x(x, t)` satisfying
`∫_0^1 u(x, t) dx = c` for `ε > 0`, smooth `1`-periodic potential `F`, and any `c ∈ ℝ`. -/
theorem prop_1 {ε : ℝ} (hε : 0 < ε) (F : ℝ → ℝ → ℝ)
    (hF_smooth : ContDiff ℝ ∞ (Function.uncurry F))
    (hFx_per : ∀ t : ℝ, Function.Periodic (fun x ↦ F x t) 1)
    (hFt_per : ∀ x : ℝ, Function.Periodic (fun t ↦ F x t) 1)
    (c : ℝ) :
    ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      PDE.IsPeriodicViscousBurgersSol ε F c u ∧
      ∀ u' : ℝ → ℝ → ℝ, PDE.IsPeriodicViscousBurgersSol ε F c u' → u' = u :=
  PDE.jauslinKreissMoser_periodic_viscousBurgers ε hε F hF_smooth hFx_per hFt_per c

/-- **Proposition 1.2:** when the smooth `1`-periodic forcing potential
`F₀` depends only on space, the `ℤ²`-periodic solution from `prop_1` is time-independent (so
`u(x, t) → U(x)` as `t → ∞`) and gives the unique `1`-periodic steady solution `U` with mean `c`,
satisfying viscosity-uniform bounds `|U| ≤ M`, `U_x ≤ M`, and `∫_0^1 |U_x| dx ≤ M`. -/
theorem prop_2 (F₀ : ℝ → ℝ) (hF₀_smooth : ContDiff ℝ ∞ F₀)
    (hF₀_per : Function.Periodic F₀ 1) (c : ℝ) :
    ∃ M > 0, ∀ {ε : ℝ}, 0 < ε →
      ∃ (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ),
        ContDiff ℝ ∞ (Function.uncurry u) ∧
        PDE.IsPeriodicViscousBurgersSol ε (fun x _ ↦ F₀ x) c u ∧
        ContDiff ℝ ∞ U ∧
        PDE.IsSteadyPeriodicViscousBurgersSol ε F₀ c U ∧
        (∀ x : ℝ, Tendsto (fun t ↦ u x t) atTop (𝓝 (U x))) ∧
        (∀ U' : ℝ → ℝ, PDE.IsSteadyPeriodicViscousBurgersSol ε F₀ c U' → U' = U) ∧
        (∀ x : ℝ, |U x| ≤ M) ∧
        (∀ x : ℝ, deriv U x ≤ M) ∧
        (∫ x in (0 : ℝ)..1, |deriv U x|) ≤ M := by
  obtain ⟨M, hM, hrest⟩ :=
    PDE.jauslinKreissMoser_steady_viscousBurgers F₀ hF₀_smooth hF₀_per c
  exact ⟨M, hM, fun {_} hε ↦ hrest _ hε⟩

end JauslinKreissMoserSection

/-! ### Constructive error-equation and steady Burgers existence (`th-1.3`, `th-11.2`) -/

section MainConstructiveTheorems

private lemma errorSecondOrderLHS_eq_expanded {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (v : ℝ → ℝ) (y : ℝ) :
    errorSecondOrderLHS n (Real.sqrt ε) v y =
      -deriv (deriv v) y + ε ^ (n + 1) * v y * deriv v y +
        (∑ k ∈ Finset.range (n + 1), ε ^ k * approxSol k (ε * y)) * deriv v y +
        (∑ k ∈ Finset.range (n + 1), ε ^ (k + 1) * deriv (approxSol k) (ε * y)) * v y +
        errorRemainderForcing n ε (ε * y) := by
  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  rw [errorSecondOrderLHS_apply, hsq]
  have hpow1 : Real.sqrt ε ^ (2 * n + 2) = ε ^ (n + 1) := by
    rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul, hsq]
  have hsum1 : approxSum n ε (ε * y) =
      ∑ k ∈ Finset.range (n + 1), ε ^ k * approxSol k (ε * y) := by
    rw [approxSum_apply]
  have hsum2 : ε * deriv (approxSum n ε) (ε * y) =
      ∑ k ∈ Finset.range (n + 1), ε ^ (k + 1) * deriv (approxSol k) (ε * y) := by
    rw [deriv_approxSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
    ring
  rw [hpow1, hsum1, hsum2]

private lemma trial_solution_of_error {n : ℕ} {ε C : ℝ} (hε : 0 < ε)
    {v : ℝ → ℝ} (hv_cd : ContDiff ℝ 2 v) (hv_per : Function.Periodic v (2 * π / ε))
    (hv_ode : ∀ y : ℝ, errorSecondOrderLHS n (Real.sqrt ε) v y = 0)
    (hv_bd : ∀ y : ℝ, |v y| ≤ C) :
    let u := uTrial n ε v
    ContDiff ℝ 2 u ∧ Function.Periodic u (2 * π) ∧ u 0 = u (2 * π) ∧
      (∀ x : ℝ, u x * deriv u x - ε * deriv (deriv u) x = approxForcing x) ∧
      (∀ x : ℝ,
        |u x - ∑ k ∈ Finset.range (n + 1), ε ^ k * approxSol k x| ≤ C * ε ^ (n + 1)) := by
  set u : ℝ → ℝ := uTrial n ε v
  set lam : ℝ := Real.sqrt ε
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hε
  have hlam_sq : lam ^ 2 = ε := Real.sq_sqrt hε.le
  have hv_cd' : ContDiff ℝ (1 + 1 : ℕ∞ω) v := hv_cd
  have hv_diff : Differentiable ℝ v := (contDiff_succ_iff_deriv.mp hv_cd').1
  have hv'_diff : Differentiable ℝ (deriv v) :=
    (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hv_cd').2.2).1
  have hper_u : Function.Periodic u (2 * π) := periodic_uTrial hε.ne' hv_per
  refine ⟨contDiff_uTrial v hv_cd, hper_u, by simpa using (hper_u 0).symm, fun x ↦ ?_, fun x ↦ ?_⟩
  · have htr := trial_burgers_eq (n := n) (lam := lam) (x := x) hlam_pos.ne'
      (Eventually.of_forall fun y ↦ hv_diff y) (hv'_diff (x / lam ^ 2))
    rw [hlam_sq, hv_ode (x / ε), mul_zero, sub_eq_zero] at htr
    exact htr
  · have hsub : u x - ∑ k ∈ Finset.range (n + 1), ε ^ k * approxSol k x =
        ε ^ (n + 1) * v (x / ε) := by
      dsimp only [u]
      rw [uTrial_apply, approxSum_apply]
      ring
    rw [hsub, abs_mul, abs_pow, abs_of_pos hε]
    calc ε ^ (n + 1) * |v (x / ε)|
        ≤ ε ^ (n + 1) * C := mul_le_mul_of_nonneg_left (hv_bd (x / ε)) (pow_nonneg hε.le _)
      _ = C * ε ^ (n + 1) := mul_comm _ _

/-- **Theorem 1.3 (`\label{th-1.3}`, generalized to all `n : ℕ`):** there exists `ε₀ > 0`
(depending on `n`) such that for every `0 < ε < ε₀`, the scaled error equation `\eqref{b}` admits
a `2π / ε`-periodic `C^2` solution `v` satisfying `v 0 = v (2π / ε)` and the viscosity-uniform
bound `|v y| ≤ C` (`C > 0` independent of `ε`). Proved under standard Lean axioms only. -/
theorem th_1_3 (n : ℕ) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      ∃ v : ℝ → ℝ,
        ContDiff ℝ 2 v ∧
        Function.Periodic v (2 * π / ε) ∧
        v 0 = v (2 * π / ε) ∧
        (∀ y : ℝ,
          -deriv (deriv v) y + ε ^ (n + 1) * v y * deriv v y +
            (∑ k ∈ Finset.range (n + 1), ε ^ k * approxSol k (ε * y)) * deriv v y +
            (∑ k ∈ Finset.range (n + 1),
              ε ^ (k + 1) * deriv (approxSol k) (ε * y)) * v y +
            errorRemainderForcing n ε (ε * y) = 0) ∧
        (∀ y : ℝ, |v y| ≤ C) := by
  obtain ⟨lam₁, hlam₁, C, hC, hsol⟩ := th_6_1 n
  refine ⟨lam₁ ^ 2, sq_pos_of_pos hlam₁, C, hC, fun {ε} hε hlt ↦ ?_⟩
  set lam : ℝ := Real.sqrt ε
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hε
  have hlam_sq : lam ^ 2 = ε := Real.sq_sqrt hε.le
  have hlam_lt : |lam| < lam₁ := by
    rw [abs_of_pos hlam_pos]
    calc lam = Real.sqrt ε := rfl
      _ < Real.sqrt (lam₁ ^ 2) := Real.sqrt_lt_sqrt hε.le hlt
      _ = lam₁ := Real.sqrt_sq hlam₁.le
  obtain ⟨v, hcd2, hper, hv0L, hode2, hbd⟩ := hsol hlam_pos.ne' hlam_lt
  refine ⟨v, hcd2, ?_, ?_, fun y ↦ ?_, hbd⟩
  · simpa [hlam_sq] using hper
  · simpa [hlam_sq] using hv0L
  · rw [← errorSecondOrderLHS_eq_expanded hε v y]
    exact hode2 y

/-- **Theorem 1.2 (`\label{th-11.2}`, generalized to all `n : ℕ`):** for any order `n : ℕ`, there
exist `ε₀ > 0` and `C > 0` (independent of `ε`) such that for all `0 < ε < ε₀`, the steady
viscous Burgers equation `\eqref{1.1}` (`u u_x - ε u_{xx} = f(x)`) has a `2π`-periodic `C^2`
solution `u` satisfying `|u x - ∑_{k=0}^n ε^k u_k(x)| ≤ C ε^{n+1}` for all `x ∈ ℝ`. Proved under
standard Lean axioms only. -/
theorem th_11_2 (n : ℕ) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      ∃ u : ℝ → ℝ,
        ContDiff ℝ 2 u ∧
        Function.Periodic u (2 * π) ∧
        u 0 = u (2 * π) ∧
        (∀ x : ℝ, u x * deriv u x - ε * deriv (deriv u) x = approxForcing x) ∧
        (∀ x : ℝ,
          |u x - ∑ k ∈ Finset.range (n + 1), ε ^ k * approxSol k x| ≤ C * ε ^ (n + 1)) := by
  obtain ⟨ε₀, hε₀, C, hC, h13⟩ := th_1_3 n
  refine ⟨ε₀, hε₀, C, hC, fun {ε} hε hlt ↦ ?_⟩
  obtain ⟨v, hv_cd, hv_per, _, hv_ode, hv_bd⟩ := h13 hε hlt
  refine ⟨uTrial n ε v, trial_solution_of_error hε hv_cd hv_per (fun y ↦ ?_) hv_bd⟩
  rw [errorSecondOrderLHS_eq_expanded hε v y]
  exact hv_ode y

/-- First-order (`n = 0`) existence via `th_4_1` (Section 3.1): there exist `ε₀ > 0` and `C > 0`
such that for all `0 < ε < ε₀`, `\eqref{1.1}` has a `2π`-periodic `C^2` solution `u` satisfying
`|u x - approxBase x| ≤ C * ε`. Proved under standard Lean axioms only. -/
theorem th_11_2_firstOrder :
    ∃ ε₀ > 0, ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      ∃ u : ℝ → ℝ,
        ContDiff ℝ 2 u ∧
        Function.Periodic u (2 * π) ∧
        u 0 = u (2 * π) ∧
        (∀ x : ℝ, u x * deriv u x - ε * deriv (deriv u) x = approxForcing x) ∧
        (∀ x : ℝ, |u x - approxBase x| ≤ C * ε) := by
  obtain ⟨lam₁, hlam₁, C, hC, h41⟩ := th_4_1
  refine ⟨lam₁ ^ 2, sq_pos_of_pos hlam₁, C, hC, fun {ε} hε hlt ↦ ?_⟩
  set lam : ℝ := Real.sqrt ε
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hε
  have hlam_sq : lam ^ 2 = ε := Real.sq_sqrt hε.le
  have hlam_lt : |lam| < lam₁ := by
    rw [abs_of_pos hlam_pos]
    calc lam = Real.sqrt ε := rfl
      _ < Real.sqrt (lam₁ ^ 2) := Real.sqrt_lt_sqrt hε.le hlt
      _ = lam₁ := Real.sqrt_sq hlam₁.le
  obtain ⟨v, hv_cd, hv_per, _, hv_ode, hv_bd⟩ := h41 hlam_pos.ne' hlam_lt
  have hv_per' : Function.Periodic v (2 * π / ε) := by simpa [hlam_sq] using hv_per
  have hv_ode' : ∀ y : ℝ, errorSecondOrderLHS 0 lam v y = 0 := fun y ↦ by
    rw [errorSecondOrderLHS_zero]
    exact hv_ode y
  obtain ⟨hcd, hper, hu0, hpde, hbd⟩ :=
    trial_solution_of_error (n := 0) hε hv_cd hv_per' hv_ode' hv_bd
  refine ⟨uTrial 0 ε v, hcd, hper, hu0, hpde, fun x ↦ ?_⟩
  have hbx := hbd x
  simpa only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, approxSol_zero_apply,
    pow_one] using hbx

/-- Canonical steady periodic viscous Burgers link for `th_11_2`: rescaling each `2π`-periodic
solution `u` constructed in `th_11_2 n` by `x ↦ 2π * u (2π * x)` yields a canonical
`PDE.IsSteadyPeriodicViscousBurgersSol` on `[0, 1]` with potential
`F₀(x) = (2π)^2 * (approxBase (2π * x) ^ 2 / 2)`. Proved under standard Lean axioms only. -/
theorem th_11_2_isSteadyPeriodic (n : ℕ) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      ∃ u : ℝ → ℝ,
        ContDiff ℝ 2 u ∧
        Function.Periodic u (2 * π) ∧
        PDE.IsSteadyPeriodicViscousBurgersSol ε
          (fun x ↦ (2 * π) ^ 2 * (approxBase (2 * π * x) ^ 2 / 2))
          (∫ x in (0 : ℝ)..(2 * π), u x)
          (fun x ↦ (2 * π) * u (2 * π * x)) ∧
        (∀ x : ℝ, u x * deriv u x - ε * deriv (deriv u) x = approxForcing x) ∧
        (∀ x : ℝ,
          |u x - ∑ k ∈ Finset.range (n + 1), ε ^ k * approxSol k x| ≤ C * ε ^ (n + 1)) := by
  obtain ⟨ε₀, hε₀, C, hC, hsol⟩ := th_11_2 n
  refine ⟨ε₀, hε₀, C, hC, fun {ε} hε hlt ↦ ?_⟩
  obtain ⟨u, hu_cd, hu_per, _, hu_pde, hu_bd⟩ := hsol hε hlt
  let G₀ : ℝ → ℝ := fun x ↦ approxBase x ^ 2 / 2
  have hG₀_d : Differentiable ℝ G₀ :=
    ((contDiff_approxBase.differentiable (by simp)).pow 2).div_const 2
  have hG₀_eq : ∀ x : ℝ, -TauCeti.PDE.viscousBurgersSpatialOp ε u x = deriv G₀ x := fun x ↦ by
    have hd : HasDerivAt G₀ (approxBase x * deriv approxBase x) x := by
      have h0 : HasDerivAt approxBase (deriv approxBase x) x :=
        (contDiff_approxBase.differentiable (by simp) x).hasDerivAt
      exact ((h0.pow 2).div_const 2).congr_deriv (by ring)
    rw [TauCeti.PDE.viscousBurgersSpatialOp_apply, hd.deriv, ← approxForcing_apply]
    linarith [hu_pde x]
  have hsteady := PDE.isSteadyPeriodicViscousBurgersSol_rescale
    Real.two_pi_pos hε hu_per hu_cd hG₀_d hG₀_eq
  exact ⟨u, hu_cd, hu_per, hsteady, hu_pde, hu_bd⟩

end MainConstructiveTheorems

/-! ### Literal Section 3.2 `\eqref{6.4}` erratum counterexample -/

section Eq64ErratumSection

private noncomputable def eq64LitF1 (lam y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(lam ^ 2 * y), errorRemainderForcing 1 (lam ^ 2) t

private lemma eq64LitF1_eq (lam y : ℝ) :
    eq64LitF1 lam y = lam ^ 2 * scaledErrorAntideriv 1 lam (lam ^ 2 * y) := by
  rw [eq64LitF1, scaledErrorAntideriv_apply, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ errorRemainderForcing_eq_sq_mul_scaled 1 lam t

private lemma hasDerivAt_eq64LitF1 (lam y : ℝ) :
    HasDerivAt (eq64LitF1 lam)
      (lam ^ 2 * errorRemainderForcing 1 (lam ^ 2) (lam ^ 2 * y)) y := by
  have heq : eq64LitF1 lam = fun z ↦ lam ^ 2 * scaledErrorAntideriv 1 lam (lam ^ 2 * z) :=
    funext (eq64LitF1_eq lam)
  rw [heq]
  have hlin : HasDerivAt (fun z : ℝ ↦ lam ^ 2 * z) (lam ^ 2) y := by
    simpa using (hasDerivAt_id y).const_mul (lam ^ 2)
  have hcomp : HasDerivAt (fun z : ℝ ↦ scaledErrorAntideriv 1 lam (lam ^ 2 * z))
      (scaledErrorForcing 1 lam (lam ^ 2 * y) * lam ^ 2) y :=
    (hasDerivAt_scaledErrorAntideriv 1 lam (lam ^ 2 * y)).comp y hlin
  refine (hcomp.const_mul (lam ^ 2)).congr_deriv ?_
  rw [errorRemainderForcing_eq_sq_mul_scaled]
  ring

private noncomputable def eq64LitField (R lam x₀ y₀ y w : ℝ) : ℝ :=
  (lam ^ 4 / 2) * cutoffId R w ^ 2 + approxSum 1 (lam ^ 2) (lam ^ 2 * y) * cutoffId R w +
    eq64LitF1 lam y + y₀ - (lam ^ 4 / 2) * x₀ ^ 2 - approxSum 1 (lam ^ 2) 0 * x₀

private lemma continuous_eq64LitField (R lam x₀ y₀ : ℝ) :
    Continuous (Function.uncurry (eq64LitField R lam x₀ y₀)) := by
  have heq : Function.uncurry (eq64LitField R lam x₀ y₀) = fun q : ℝ × ℝ ↦
      (lam ^ 4 / 2) * cutoffId R q.2 ^ 2 +
        approxSum 1 (lam ^ 2) (lam ^ 2 * q.1) * cutoffId R q.2 +
        lam ^ 2 * scaledErrorAntideriv 1 lam (lam ^ 2 * q.1) +
        (y₀ - (lam ^ 4 / 2) * x₀ ^ 2 - approxSum 1 (lam ^ 2) 0 * x₀) := by
    ext ⟨y, w⟩
    dsimp only [Function.uncurry]
    rw [eq64LitField, eq64LitF1_eq]
    ring
  rw [heq]
  have hc1 : Continuous (cutoffId R) := (contDiff_cutoffId R).continuous
  have hc2 : Continuous (approxSum 1 (lam ^ 2)) := (contDiff_approxSum 1 (lam ^ 2)).continuous
  have hc3 : Continuous (scaledErrorAntideriv 1 lam) :=
    (contDiff_scaledErrorAntideriv 1 lam).continuous
  fun_prop

private lemma lipschitz_eq64LitField (R lam x₀ y₀ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y w₁ w₂ : ℝ,
      ‖eq64LitField R lam x₀ y₀ y w₁ - eq64LitField R lam x₀ y₀ y w₂‖ ≤ K * ‖w₁ - w₂‖ := by
  obtain ⟨M, hM, hMb⟩ := cutoffId_deriv_bound R
  have hcU : Continuous (approxSum 1 (lam ^ 2)) := (contDiff_approxSum 1 (lam ^ 2)).continuous
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    hcU.continuousOn
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_max_of_lt_right zero_lt_one
  have hU_bd : ∀ x : ℝ, |approxSum 1 (lam ^ 2) x| ≤ B := fun x ↦ by
    obtain ⟨x', hx', hxx'⟩ := (periodic_approxSum 1 (lam ^ 2)).exists_mem_Ico₀ Real.two_pi_pos x
    rw [hxx']
    exact (hB₀ x' (Ico_subset_Icc_self hx')).trans (le_max_left _ _)
  refine ⟨(lam ^ 4 / 2 + B) * M, by positivity, fun y w₁ w₂ ↦ ?_⟩
  have hd1 : ∀ s : ℝ, HasDerivAt (cutoffId R) (deriv (cutoffId R) s) s := fun s ↦
    ((contDiff_cutoffId R).differentiable (by simp) s).hasDerivAt
  have hd2 : ∀ s : ℝ, HasDerivAt (fun t ↦ cutoffId R t ^ 2)
      (deriv (fun t ↦ cutoffId R t ^ 2) s) s := fun s ↦
    (((contDiff_cutoffId R).pow 2).differentiable (by simp) s).hasDerivAt
  have hlip1 : |cutoffId R w₁ - cutoffId R w₂| ≤ M * |w₁ - w₂| :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun s _ ↦ (hd1 s).differentiableAt)
      (fun s _ ↦ (hMb s).1) (mem_univ w₂) (mem_univ w₁)
  have hlip2 : |cutoffId R w₁ ^ 2 - cutoffId R w₂ ^ 2| ≤ M * |w₁ - w₂| :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun s _ ↦ (hd2 s).differentiableAt)
      (fun s _ ↦ (hMb s).2) (mem_univ w₂) (mem_univ w₁)
  have hdiff : eq64LitField R lam x₀ y₀ y w₁ - eq64LitField R lam x₀ y₀ y w₂ =
      (lam ^ 4 / 2) * (cutoffId R w₁ ^ 2 - cutoffId R w₂ ^ 2) +
        approxSum 1 (lam ^ 2) (lam ^ 2 * y) * (cutoffId R w₁ - cutoffId R w₂) := by
    dsimp only [eq64LitField]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff]
  calc |(lam ^ 4 / 2) * (cutoffId R w₁ ^ 2 - cutoffId R w₂ ^ 2) +
          approxSum 1 (lam ^ 2) (lam ^ 2 * y) * (cutoffId R w₁ - cutoffId R w₂)|
      ≤ (lam ^ 4 / 2) * |cutoffId R w₁ ^ 2 - cutoffId R w₂ ^ 2| +
          |approxSum 1 (lam ^ 2) (lam ^ 2 * y)| * |cutoffId R w₁ - cutoffId R w₂| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (by positivity)]
        · rw [abs_mul]
    _ ≤ (lam ^ 4 / 2) * (M * |w₁ - w₂|) + B * (M * |w₁ - w₂|) := by
        gcongr
        exact hU_bd (lam ^ 2 * y)
    _ = ((lam ^ 4 / 2 + B) * M) * |w₁ - w₂| := by ring

private noncomputable def eq64LitFlow (R lam x₀ y₀ y : ℝ) : ℝ :=
  ODE.nonautFlowGlobal (eq64LitField R lam x₀ y₀) 0 x₀ y

private lemma contDiff_two_eq64LitFlow (R lam x₀ y₀ : ℝ) :
    ContDiff ℝ 2 (eq64LitFlow R lam x₀ y₀) := by
  have hG_cont := continuous_eq64LitField R lam x₀ y₀
  obtain ⟨K, _, hG_lip⟩ := lipschitz_eq64LitField R lam x₀ y₀
  have hv_ode : ∀ y : ℝ, HasDerivAt (eq64LitFlow R lam x₀ y₀)
      (eq64LitField R lam x₀ y₀ y (eq64LitFlow R lam x₀ y₀ y)) y :=
    fun y ↦ ODE.hasDerivAt_nonautFlowGlobal hG_cont hG_lip 0 x₀ y
  have hderiv_eq : deriv (eq64LitFlow R lam x₀ y₀) =
      fun y ↦ eq64LitField R lam x₀ y₀ y (eq64LitFlow R lam x₀ y₀ y) :=
    funext fun y ↦ (hv_ode y).deriv
  have hv_cd1 : ContDiff ℝ 1 (eq64LitFlow R lam x₀ y₀) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun y ↦ (hv_ode y).differentiableAt, ?_⟩
    have heq : (fun y ↦ eq64LitField R lam x₀ y₀ y (eq64LitFlow R lam x₀ y₀ y)) =
        (Function.uncurry (eq64LitField R lam x₀ y₀)) ∘
          fun y ↦ (y, eq64LitFlow R lam x₀ y₀ y) := rfl
    rw [hderiv_eq, heq]
    exact hG_cont.comp (continuous_id.prodMk (continuous_iff_continuousAt.mpr fun y ↦
      (hv_ode y).continuousAt))
  have hcd_deriv : ContDiff ℝ 1 (deriv (eq64LitFlow R lam x₀ y₀)) := by
    have hderiv_expr : deriv (eq64LitFlow R lam x₀ y₀) = fun y ↦
        (lam ^ 4 / 2) * cutoffId R (eq64LitFlow R lam x₀ y₀ y) ^ 2 +
          approxSum 1 (lam ^ 2) (lam ^ 2 * y) * cutoffId R (eq64LitFlow R lam x₀ y₀ y) +
          lam ^ 2 * scaledErrorAntideriv 1 lam (lam ^ 2 * y) +
          (y₀ - (lam ^ 4 / 2) * x₀ ^ 2 - approxSum 1 (lam ^ 2) 0 * x₀) := by
      ext y
      rw [hderiv_eq]
      dsimp only
      rw [eq64LitField, eq64LitF1_eq]
      ring
    rw [hderiv_expr]
    have hcut_cd : ContDiff ℝ 1 (cutoffId R) := (contDiff_cutoffId R).of_le (by simp)
    have hU_cd : ContDiff ℝ 1 (approxSum 1 (lam ^ 2)) :=
      (contDiff_approxSum 1 (lam ^ 2)).of_le (by simp)
    have hF_cd : ContDiff ℝ 1 (scaledErrorAntideriv 1 lam) :=
      (contDiff_scaledErrorAntideriv 1 lam).of_le (by simp)
    have h1 : ContDiff ℝ 1
        (fun y ↦ (lam ^ 4 / 2) * cutoffId R (eq64LitFlow R lam x₀ y₀ y) ^ 2) :=
      contDiff_const.mul ((hcut_cd.comp hv_cd1).pow 2)
    have h2 : ContDiff ℝ 1
        (fun y ↦ approxSum 1 (lam ^ 2) (lam ^ 2 * y) * cutoffId R (eq64LitFlow R lam x₀ y₀ y)) :=
      (hU_cd.comp (contDiff_const.mul contDiff_id)).mul (hcut_cd.comp hv_cd1)
    have h3 : ContDiff ℝ 1 (fun y ↦ lam ^ 2 * scaledErrorAntideriv 1 lam (lam ^ 2 * y)) :=
      contDiff_const.mul (hF_cd.comp (contDiff_const.mul contDiff_id))
    exact ((h1.add h2).add h3).add contDiff_const
  rw [show (2 : ℕ∞ω) = (1 + 1 : ℕ∞ω) by norm_num, contDiff_succ_iff_deriv]
  exact ⟨fun y ↦ (hv_ode y).differentiableAt, by simp, hcd_deriv⟩

private lemma errorRemainderForcing_one_pi_div_two (ε : ℝ) :
    errorRemainderForcing 1 ε (π / 2) = -(1 / 8 : ℝ) * ε := by
  have hd_u1 : Differentiable ℝ (approxSol 1) :=
    (contDiff_approxSol 1).differentiable (by simp)
  have hdd_u1 : Differentiable ℝ (deriv (approxSol 1)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_approxSol 1)).2.differentiable (by simp)
  have hu0 : approxBase (π / 2) = -2 := by
    rw [approxBase_apply, Real.cos_pi_div_two, add_zero]
  have hu1 : approxSol 1 (π / 2) = -(1 / 2 : ℝ) := by
    have hr := approxSol_one_rhs (π / 2)
    rw [hu0, Real.sin_pi_div_two] at hr
    linarith
  have hdu1 : deriv (approxSol 1) (π / 2) = -(1 / 4 : ℝ) := by
    have hlhs : HasDerivAt (fun x : ℝ ↦ approxBase x * approxSol 1 x)
        (Real.sin (π / 2) * approxSol 1 (π / 2) +
          approxBase (π / 2) * deriv (approxSol 1) (π / 2)) (π / 2) :=
      (hasDerivAt_approxBase (π / 2)).mul (hd_u1 (π / 2)).hasDerivAt
    have hrhs : HasDerivAt Real.sin (Real.cos (π / 2)) (π / 2) := Real.hasDerivAt_sin (π / 2)
    rw [funext approxSol_one_rhs] at hlhs
    have hu := hlhs.unique hrhs
    rw [Real.sin_pi_div_two, Real.cos_pi_div_two, hu0, hu1] at hu
    linarith
  have hddu1 : deriv (deriv (approxSol 1)) (π / 2) = 1 / 4 := by
    have hfn_d : (fun x : ℝ ↦ Real.sin x * approxSol 1 x + approxBase x * deriv (approxSol 1) x) =
        Real.cos := by
      ext x
      have hl : HasDerivAt (fun t : ℝ ↦ approxBase t * approxSol 1 t)
          (Real.sin x * approxSol 1 x + approxBase x * deriv (approxSol 1) x) x :=
        (hasDerivAt_approxBase x).mul (hd_u1 x).hasDerivAt
      rw [funext approxSol_one_rhs] at hl
      exact hl.unique (Real.hasDerivAt_sin x)
    have hlhs : HasDerivAt
        (fun x : ℝ ↦ Real.sin x * approxSol 1 x + approxBase x * deriv (approxSol 1) x)
        ((Real.cos (π / 2) * approxSol 1 (π / 2) +
            Real.sin (π / 2) * deriv (approxSol 1) (π / 2)) +
          (Real.sin (π / 2) * deriv (approxSol 1) (π / 2) +
            approxBase (π / 2) * deriv (deriv (approxSol 1)) (π / 2))) (π / 2) :=
      ((Real.hasDerivAt_sin (π / 2)).mul (hd_u1 (π / 2)).hasDerivAt).add
        ((hasDerivAt_approxBase (π / 2)).mul (hdd_u1 (π / 2)).hasDerivAt)
    have hrhs : HasDerivAt Real.cos (-Real.sin (π / 2)) (π / 2) := Real.hasDerivAt_cos (π / 2)
    rw [hfn_d] at hlhs
    have hu := hlhs.unique hrhs
    rw [Real.sin_pi_div_two, Real.cos_pi_div_two, hu0, hu1, hdu1] at hu
    linarith
  rw [errorRemainderForcing_apply]
  simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, hu1, hdu1, hddu1]
  ring

private lemma eq64Lit_barrier :
    ∀ y ∈ Icc (0 : ℝ) (2 * π + 1), |eq64LitFlow 14 (1 / 2) (-2) 0 y| ≤ 12 := by
  let R : ℝ := 14
  let lam : ℝ := 1 / 2
  let x₀ : ℝ := -2
  let y₀ : ℝ := 0
  let T : ℝ := 2 * π + 1
  let v : ℝ → ℝ := eq64LitFlow R lam x₀ y₀
  have hT_pos : 0 < T := by positivity
  have hG_cont := continuous_eq64LitField R lam x₀ y₀
  obtain ⟨K, hK, hG_lip⟩ := lipschitz_eq64LitField R lam x₀ y₀
  have hv_init : v 0 = x₀ := ODE.nonautFlowGlobal_init (eq64LitField R lam x₀ y₀) 0 x₀
  have hv_ode : ∀ y : ℝ, HasDerivAt v (eq64LitField R lam x₀ y₀ y (v y)) y := fun y ↦
    ODE.hasDerivAt_nonautFlowGlobal hG_cont hG_lip 0 x₀ y
  have hv_cont : ContinuousOn v (Icc 0 T) :=
    (contDiff_two_eq64LitFlow R lam x₀ y₀).continuous.continuousOn
  have hu1_bd : ∀ x : ℝ, |approxSol 1 x| ≤ 1 := fun x ↦ by
    have hr := approxSol_one_rhs x
    have hb : 1 ≤ -approxBase x := by
      rw [approxBase_apply]; linarith [Real.neg_one_le_cos x]
    have hmul : |-approxBase x| * |approxSol 1 x| = |Real.sin x| := by
      rw [← abs_mul, neg_mul, hr, abs_neg]
    rw [abs_of_pos (by linarith)] at hmul
    nlinarith [Real.abs_sin_le_one x, abs_nonneg (approxSol 1 x)]
  have hU_neg : ∀ x : ℝ, approxSum 1 (lam ^ 2) x ≤ -(3 / 4 : ℝ) := fun x ↦ by
    rw [approxSum_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_mul, approxSol_zero_apply, approxBase_apply, pow_one]
    have h1 := (abs_le.mp (hu1_bd x)).2
    have hc := Real.neg_one_le_cos x
    norm_num [lam]
    linarith
  have hU_0 : approxSum 1 (lam ^ 2) 0 = -3 := by
    rw [approxSum_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have hu1_0 : approxSol 1 0 = 0 := by
      have h := approxSol_odd (k := 1) (by decide) 0
      rw [neg_zero] at h; linarith
    simp only [pow_zero, one_mul, approxSol_zero_apply, approxBase_apply, Real.cos_zero, hu1_0,
      mul_zero, add_zero]
    norm_num
  have hF_bd : ∀ x : ℝ, |errorRemainderForcing 1 (lam ^ 2) x| ≤ 2 := fun x ↦ by
    have hd_u1 : Differentiable ℝ (approxSol 1) :=
      (contDiff_approxSol 1).differentiable (by simp)
    have hdd_u1 : Differentiable ℝ (deriv (approxSol 1)) :=
      (contDiff_infty_iff_deriv.mp (contDiff_approxSol 1)).2.differentiable (by simp)
    have hb : 1 ≤ -approxBase x := by
      rw [approxBase_apply]; linarith [Real.neg_one_le_cos x]
    have hdu1_eq : Real.sin x * approxSol 1 x + approxBase x * deriv (approxSol 1) x =
        Real.cos x := by
      have hl : HasDerivAt (fun t : ℝ ↦ approxBase t * approxSol 1 t)
          (Real.sin x * approxSol 1 x + approxBase x * deriv (approxSol 1) x) x :=
        (hasDerivAt_approxBase x).mul (hd_u1 x).hasDerivAt
      rw [funext approxSol_one_rhs] at hl
      exact hl.unique (Real.hasDerivAt_sin x)
    have hdu1_bd : |deriv (approxSol 1) x| ≤ 2 := by
      have heq : (-approxBase x) * deriv (approxSol 1) x =
          Real.sin x * approxSol 1 x - Real.cos x := by linarith
      have habs : |-approxBase x| * |deriv (approxSol 1) x| ≤ 2 := by
        rw [← abs_mul, heq]
        calc |Real.sin x * approxSol 1 x - Real.cos x|
            ≤ |Real.sin x * approxSol 1 x| + |Real.cos x| := abs_sub _ _
          _ ≤ 1 * 1 + 1 := by
              gcongr
              · rw [abs_mul]
                exact mul_le_mul (Real.abs_sin_le_one x) (hu1_bd x) (abs_nonneg _) zero_le_one
              · exact Real.abs_cos_le_one x
          _ = 2 := by norm_num
      rw [abs_of_pos (by linarith)] at habs
      nlinarith [abs_nonneg (deriv (approxSol 1) x)]
    have hddu1_bd : |deriv (deriv (approxSol 1)) x| ≤ 6 := by
      have hfn_d :
          (fun t : ℝ ↦ Real.sin t * approxSol 1 t + approxBase t * deriv (approxSol 1) t) =
            Real.cos := by
        ext t
        have hl : HasDerivAt (fun s : ℝ ↦ approxBase s * approxSol 1 s)
            (Real.sin t * approxSol 1 t + approxBase t * deriv (approxSol 1) t) t :=
          (hasDerivAt_approxBase t).mul (hd_u1 t).hasDerivAt
        rw [funext approxSol_one_rhs] at hl
        exact hl.unique (Real.hasDerivAt_sin t)
      have hlhs : HasDerivAt
          (fun t : ℝ ↦ Real.sin t * approxSol 1 t + approxBase t * deriv (approxSol 1) t)
          ((Real.cos x * approxSol 1 x + Real.sin x * deriv (approxSol 1) x) +
            (Real.sin x * deriv (approxSol 1) x +
              approxBase x * deriv (deriv (approxSol 1)) x)) x :=
        ((Real.hasDerivAt_sin x).mul (hd_u1 x).hasDerivAt).add
          ((hasDerivAt_approxBase x).mul (hdd_u1 x).hasDerivAt)
      rw [hfn_d] at hlhs
      have hu := hlhs.unique (Real.hasDerivAt_cos x)
      have heq : (-approxBase x) * deriv (deriv (approxSol 1)) x =
          Real.cos x * approxSol 1 x + 2 * (Real.sin x * deriv (approxSol 1) x) + Real.sin x := by
        linarith
      have habs : |-approxBase x| * |deriv (deriv (approxSol 1)) x| ≤ 6 := by
        rw [← abs_mul, heq]
        have hcs : |Real.cos x * approxSol 1 x| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one x) (hu1_bd x) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul 1)
        have hsd : |2 * (Real.sin x * deriv (approxSol 1) x)| ≤ 4 := by
          have hs1 : |Real.sin x * deriv (approxSol 1) x| ≤ 2 := by
            rw [abs_mul]
            exact (mul_le_mul (Real.abs_sin_le_one x) hdu1_bd (abs_nonneg _)
              zero_le_one).trans_eq (one_mul 2)
          rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
          linarith
        have htri1 := abs_add_le
          (Real.cos x * approxSol 1 x + 2 * (Real.sin x * deriv (approxSol 1) x)) (Real.sin x)
        have htri2 := abs_add_le (Real.cos x * approxSol 1 x)
          (2 * (Real.sin x * deriv (approxSol 1) x))
        linarith [Real.abs_sin_le_one x]
      rw [abs_of_pos (by linarith)] at habs
      nlinarith [abs_nonneg (deriv (deriv (approxSol 1)) x)]
    rw [errorRemainderForcing_apply]
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_one]
    have hprod : |approxSol 1 x * deriv (approxSol 1) x| ≤ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (hu1_bd x) hdu1_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
    calc |lam ^ 2 * (approxSol 1 x * deriv (approxSol 1) x) -
            lam ^ 2 * deriv (deriv (approxSol 1)) x|
        ≤ |lam ^ 2 * (approxSol 1 x * deriv (approxSol 1) x)| +
            |lam ^ 2 * deriv (deriv (approxSol 1)) x| := abs_sub _ _
      _ = (1 / 4 : ℝ) * |approxSol 1 x * deriv (approxSol 1) x| +
            (1 / 4 : ℝ) * |deriv (deriv (approxSol 1)) x| := by
          rw [abs_mul, abs_mul]; norm_num [lam]
      _ ≤ (1 / 4 : ℝ) * 2 + (1 / 4 : ℝ) * 6 := by gcongr
      _ = 2 := by norm_num
  have hF1_bd : ∀ y ∈ Icc (0 : ℝ) T, |eq64LitF1 lam y| ≤ 5 := fun y hy ↦ by
    rw [eq64LitF1]
    have hy0 : 0 ≤ lam ^ 2 * y := mul_nonneg (sq_nonneg lam) hy.1
    have hpi : π ≤ 4 := Real.pi_le_four
    have hy_hi : lam ^ 2 * y ≤ 9 / 4 := by
      have hy_T : y ≤ 2 * π + 1 := hy.2
      have hlam2 : lam ^ 2 = 1 / 4 := by norm_num [lam]
      rw [hlam2]
      linarith
    have hcF : Continuous (errorRemainderForcing 1 (lam ^ 2)) := by
      rw [funext (errorRemainderForcing_eq_sq_mul_scaled 1 lam)]
      exact continuous_const.mul (contDiff_scaledErrorForcing 1 lam).continuous
    have h1 : |∫ t in (0 : ℝ)..(lam ^ 2 * y), errorRemainderForcing 1 (lam ^ 2) t| ≤
        ∫ t in (0 : ℝ)..(lam ^ 2 * y), |errorRemainderForcing 1 (lam ^ 2) t| :=
      intervalIntegral.abs_integral_le_integral_abs hy0
    have h2 : ∫ t in (0 : ℝ)..(lam ^ 2 * y), |errorRemainderForcing 1 (lam ^ 2) t| ≤
        ∫ _ in (0 : ℝ)..(lam ^ 2 * y), (2 : ℝ) :=
      intervalIntegral.integral_mono_on hy0 (hcF.abs.intervalIntegrable 0 _)
        intervalIntegrable_const fun t _ ↦ hF_bd t
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
    have h3 : lam ^ 2 * y * 2 ≤ 5 :=
      (mul_le_mul_of_nonneg_right hy_hi (by norm_num)).trans (by norm_num)
    exact (h1.trans h2).trans h3
  have hG_lip1 : ∀ t ∈ Ioo (0 : ℝ) T, ∀ w₁ w₂,
      w₂ ≤ w₁ → eq64LitField R lam x₀ y₀ t w₁ - eq64LitField R lam x₀ y₀ t w₂ ≤
        K * (w₁ - w₂) := by
    intro t _ w₁ w₂ hw
    refine (le_abs_self _).trans ?_
    have hl := hG_lip t w₁ w₂
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hw)] at hl
  have hlow_bar : ∀ t ∈ Ioo (0 : ℝ) T, 0 ≤ eq64LitField R lam x₀ y₀ t (-12) := fun t ht ↦ by
    rw [eq64LitField, cutoffId_eq_self (by norm_num : (0 : ℝ) ≤ R)
      (by norm_num [R] : |(-12 : ℝ)| ≤ R), hU_0]
    have hUt := hU_neg (lam ^ 2 * t)
    have hFt := (abs_le.mp (hF1_bd t (Ioo_subset_Icc_self ht))).1
    have hmul : (9 : ℝ) ≤ approxSum 1 (lam ^ 2) (lam ^ 2 * t) * (-12) := by
      have hm := mul_le_mul_of_nonpos_right hUt (by norm_num : (-12 : ℝ) ≤ 0)
      exact (by norm_num : (9 : ℝ) ≤ -(3 / 4) * (-12)).trans hm
    norm_num [lam, x₀, y₀] at hmul hFt ⊢
    linarith
  have hup_bar : ∀ t ∈ Ioo (0 : ℝ) T, eq64LitField R lam x₀ y₀ t 0 ≤ 0 := fun t ht ↦ by
    rw [eq64LitField, cutoffId_eq_self (by norm_num : (0 : ℝ) ≤ R)
      (by norm_num [R] : |(0 : ℝ)| ≤ R), hU_0]
    have hFt := (abs_le.mp (hF1_bd t (Ioo_subset_Icc_self ht))).2
    norm_num [lam, x₀, y₀] at hFt ⊢
    linarith
  intro y hy
  have hlow := ODE.ode_comparison_le_of_le (a := 0) (b := T) hK continuousOn_const hv_cont
    (fun t _ ↦ hasDerivAt_const t (-12 : ℝ)) (fun t _ ↦ hv_ode t) hG_lip1 hlow_bar
    (fun _ _ ↦ le_rfl) (by rw [hv_init]; norm_num [x₀]) y hy
  have hup := ODE.ode_comparison_le_of_le (a := 0) (b := T) hK hv_cont continuousOn_const
    (fun t _ ↦ hv_ode t) (fun t _ ↦ hasDerivAt_const t (0 : ℝ)) hG_lip1
    (fun _ _ ↦ le_rfl) hup_bar (by rw [hv_init]; norm_num [x₀]) y hy
  exact abs_le.mpr ⟨hlow, hup.trans (by norm_num)⟩

/-- Counterexample demonstrating that the literal definition
`F₁(λ² y) = ∫_0^{λ² y} F(t) dt` at line 1101 of `Periodic-example0806.tex` (omitting the
`1 / λ²` chain-rule factor) fails Cauchy equivalence with `\eqref{6.3}` inside Section 3.2's
standing domain `n ∈ ℕ_+` (`1 ≤ n`), witnessed at `n = 1`, `λ = 1 / 2`, `x₀ = -2`, `y₀ = 0`:
at `y = 2π` (`λ² y = π / 2`), `deriv F₁Lit (2π) ≠ errorRemainderForcing 1 (1 / 4) (π / 2)`, and
there exists a global `C²` function `v` satisfying the literal first-order IVP `\eqref{6.4}` on
`[0, 2π + 1]` with `v 0 = x₀` and `v' 0 = y₀`, yet `errorSecondOrderLHS 1 (1 / 2) v (2π) ≠ 0`. -/
theorem not_literal_eq_6_4 :
    let n : ℕ := 1
    let lam : ℝ := 1 / 2
    let x₀ : ℝ := -2
    let y₀ : ℝ := 0
    let F₁Lit : ℝ → ℝ := fun y ↦
      ∫ t in (0 : ℝ)..(lam ^ 2 * y), errorRemainderForcing n (lam ^ 2) t
    1 ≤ n ∧
      deriv F₁Lit (2 * π) ≠ errorRemainderForcing n (lam ^ 2) (lam ^ 2 * (2 * π)) ∧
      ∃ v : ℝ → ℝ, ContDiff ℝ 2 v ∧ v 0 = x₀ ∧ deriv v 0 = y₀ ∧
        (∀ y ∈ Icc (0 : ℝ) (2 * π + 1),
          HasDerivAt v
            ((lam ^ (2 * n + 2) / 2) * v y ^ 2 +
              approxSum n (lam ^ 2) (lam ^ 2 * y) * v y + F₁Lit y +
              y₀ - (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀) y) ∧
        errorSecondOrderLHS n lam v (2 * π) ≠ 0 := by
  intro n lam x₀ y₀ F₁Lit
  have hn_pos : 1 ≤ n := by decide
  have hF₁_eq : F₁Lit = eq64LitF1 lam := rfl
  have harg : lam ^ 2 * (2 * π) = π / 2 := by dsimp only [lam]; ring
  have hF_pi : errorRemainderForcing 1 (lam ^ 2) (π / 2) = -(1 / 32 : ℝ) := by
    rw [errorRemainderForcing_one_pi_div_two]
    norm_num [lam]
  have hF₁_diff_ne :
      deriv F₁Lit (2 * π) ≠ errorRemainderForcing n (lam ^ 2) (lam ^ 2 * (2 * π)) := by
    dsimp only [n]
    rw [hF₁_eq, (hasDerivAt_eq64LitF1 lam (2 * π)).deriv, harg, hF_pi]
    norm_num [lam]
  let R : ℝ := 14
  have hG_cont := continuous_eq64LitField R lam x₀ y₀
  obtain ⟨K, _, hG_lip⟩ := lipschitz_eq64LitField R lam x₀ y₀
  let v : ℝ → ℝ := eq64LitFlow R lam x₀ y₀
  have hv_init : v 0 = x₀ := ODE.nonautFlowGlobal_init (eq64LitField R lam x₀ y₀) 0 x₀
  have hv_ode : ∀ y : ℝ, HasDerivAt v (eq64LitField R lam x₀ y₀ y (v y)) y := fun y ↦
    ODE.hasDerivAt_nonautFlowGlobal hG_cont hG_lip 0 x₀ y
  have hv_cd2 : ContDiff ℝ 2 v := contDiff_two_eq64LitFlow R lam x₀ y₀
  have hdv0 : deriv v 0 = y₀ := by
    rw [(hv_ode 0).deriv, hv_init, eq64LitField]
    rw [cutoffId_eq_self (by norm_num [R]) (by norm_num [x₀, R] : |x₀| ≤ R), mul_zero,
      eq64LitF1_eq, mul_zero, scaledErrorAntideriv_zero_arg, mul_zero]
    ring
  have hv_on : ∀ y ∈ Icc (0 : ℝ) (2 * π + 1),
      HasDerivAt v
        ((lam ^ (2 * n + 2) / 2) * v y ^ 2 +
          approxSum n (lam ^ 2) (lam ^ 2 * y) * v y + F₁Lit y +
          y₀ - (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀) y := by
    intro y hy
    have hyR : |v y| ≤ R := (eq64Lit_barrier y hy).trans (by norm_num [R])
    have hcut := cutoffId_eq_self (by norm_num [R] : (0 : ℝ) ≤ R) hyR
    have hode := hv_ode y
    dsimp only [n]
    rw [eq64LitField, hcut, ← hF₁_eq] at hode
    exact hode
  have hmem_nhds : Icc (0 : ℝ) (2 * π + 1) ∈ 𝓝 (2 * π) :=
    Icc_mem_nhds (by positivity) (by linarith)
  have hv_rhs : deriv v =ᶠ[𝓝 (2 * π)]
      fun y ↦ (lam ^ 4 / 2) * v y ^ 2 + approxSum 1 (lam ^ 2) (lam ^ 2 * y) * v y + F₁Lit y +
        y₀ - (lam ^ 4 / 2) * x₀ ^ 2 - approxSum 1 (lam ^ 2) 0 * x₀ := by
    filter_upwards [hmem_nhds] with y hy
    have ho := hv_on y hy
    dsimp only [n] at ho
    exact ho.deriv
  have hdd_2pi : deriv (deriv v) (2 * π) =
      lam ^ 4 * v (2 * π) * deriv v (2 * π) +
        approxSum 1 (lam ^ 2) (lam ^ 2 * (2 * π)) * deriv v (2 * π) +
        lam ^ 2 * deriv (approxSum 1 (lam ^ 2)) (lam ^ 2 * (2 * π)) * v (2 * π) +
        lam ^ 2 * errorRemainderForcing 1 (lam ^ 2) (lam ^ 2 * (2 * π)) := by
    have hlin : HasDerivAt (fun y : ℝ ↦ lam ^ 2 * y) (lam ^ 2) (2 * π) := by
      simpa using (hasDerivAt_id (2 * π)).const_mul (lam ^ 2)
    have hU_d : HasDerivAt (fun y : ℝ ↦ approxSum 1 (lam ^ 2) (lam ^ 2 * y))
        (deriv (approxSum 1 (lam ^ 2)) (lam ^ 2 * (2 * π)) * lam ^ 2) (2 * π) :=
      ((hasDerivAt_approxSum 1 (lam ^ 2)
        (lam ^ 2 * (2 * π))).differentiableAt.hasDerivAt).comp (2 * π) hlin
    have hdv_has : HasDerivAt v (deriv v (2 * π)) (2 * π) :=
      (hv_ode (2 * π)).differentiableAt.hasDerivAt
    have hsq : HasDerivAt (fun y : ℝ ↦ (lam ^ 4 / 2) * v y ^ 2)
        (lam ^ 4 * v (2 * π) * deriv v (2 * π)) (2 * π) :=
      ((hdv_has.pow 2).const_mul (lam ^ 4 / 2)).congr_deriv (by ring)
    have hmul : HasDerivAt (fun y : ℝ ↦ approxSum 1 (lam ^ 2) (lam ^ 2 * y) * v y)
        (deriv (approxSum 1 (lam ^ 2)) (lam ^ 2 * (2 * π)) * lam ^ 2 * v (2 * π) +
          approxSum 1 (lam ^ 2) (lam ^ 2 * (2 * π)) * deriv v (2 * π)) (2 * π) :=
      hU_d.mul hdv_has
    have hF₁_d : HasDerivAt F₁Lit
        (lam ^ 2 * errorRemainderForcing 1 (lam ^ 2) (lam ^ 2 * (2 * π))) (2 * π) := by
      rw [hF₁_eq]; exact hasDerivAt_eq64LitF1 lam (2 * π)
    have hsum : HasDerivAt
        (fun y : ℝ ↦ (lam ^ 4 / 2) * v y ^ 2 +
          approxSum 1 (lam ^ 2) (lam ^ 2 * y) * v y + F₁Lit y +
          y₀ - (lam ^ 4 / 2) * x₀ ^ 2 - approxSum 1 (lam ^ 2) 0 * x₀)
        (lam ^ 4 * v (2 * π) * deriv v (2 * π) +
          (deriv (approxSum 1 (lam ^ 2)) (lam ^ 2 * (2 * π)) * lam ^ 2 * v (2 * π) +
            approxSum 1 (lam ^ 2) (lam ^ 2 * (2 * π)) * deriv v (2 * π)) +
          lam ^ 2 * errorRemainderForcing 1 (lam ^ 2) (lam ^ 2 * (2 * π))) (2 * π) :=
      ((((hsq.add hmul).add hF₁_d).add_const _).sub_const _).sub_const _
    have hd_eq := (hsum.congr_of_eventuallyEq hv_rhs).deriv
    rw [hd_eq]
    ring
  have hlhs_ne : errorSecondOrderLHS n lam v (2 * π) ≠ 0 := by
    dsimp only [n]
    have hlhs_eq : errorSecondOrderLHS 1 lam v (2 * π) =
        (1 - lam ^ 2) * errorRemainderForcing 1 (lam ^ 2) (lam ^ 2 * (2 * π)) := by
      rw [errorSecondOrderLHS_apply, hdd_2pi]
      dsimp only [lam]
      ring
    rw [hlhs_eq, harg, hF_pi]
    norm_num [lam]
  exact ⟨hn_pos, hF₁_diff_ne, v, hv_cd2, hv_init, hdv0, hv_on, hlhs_ne⟩

end Eq64ErratumSection

end Papers.arxiv_2608_05677

end
