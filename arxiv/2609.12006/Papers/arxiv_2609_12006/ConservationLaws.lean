module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alvaro H. Salas, "Painlevé Integrability, Hamiltonian Structure and Exact Elliptic Reductions of a
Generalized Nonlinear Wave Equation", arXiv:2609.12006 (v1), https://arxiv.org/abs/2609.12006v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_12006/README.md. -/

public import Papers.arxiv_2609_12006.Defs
public import Papers.arxiv_2609_12006.Hamiltonian

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial

/-!
# Mass and Quadratic Momentum Conservation Laws for Polynomial Generalized KdV

Local and global conservation laws for mass `M[u] = ∫ u dx` and quadratic momentum
`N[u] = (1 / 2) ∫ u^2 dx` along classical solutions of `u_t + P(u) u_x + κ u_{xxx} = 0`, together
with an intended-domain non-vacuity check on the focusing modified KdV soliton `sech(x - t)`.

## Main declarations

* `Papers.arxiv_2609_12006.conservationFlux`, `conservationFlux_def`,
  `pgkdv_conservation_law`: local conservation form `u_t + ∂_x (A(u) + κ u_{xx}) = 0`.
* `Papers.arxiv_2609_12006.massPeriodic`, `massPeriodic_def`, `massLine`, `massLine_def`,
  `hasDerivAt_massPeriodic_eq_zero`, `hasDerivAt_massLine_eq_zero`: mass conservation on periodic
  intervals and on `ℝ`.
* `Papers.arxiv_2609_12006.momentumPeriodic`, `momentumPeriodic_def`, `momentumLine`,
  `momentumLine_def`, `momentumFlux`, `momentumFlux_def`, `pgkdv_momentum_conservation_law`,
  `hasDerivAt_momentumPeriodic`, `hasDerivAt_momentumLine`,
  `deriv_variationalDerivN_eq_partialX`, `hasDerivAt_momentumPeriodic_eq_zero`,
  `hasDerivAt_momentumLine_eq_zero`: quadratic momentum functional `N[u]`, translation generator
  identity `D_x (δN / δu) = u_x`, and momentum conservation.
* `Papers.arxiv_2609_12006.defs_intended_domain_nonvacuous`: concrete non-vacuity check on
  `P(u) = 6 u^2`, `κ = 1`, and `u(x, t) = sech(x - t)`.

## Source correspondence

* `main.tex` (`arXiv:2609.12006v1`):
  * Section 2.1: `conservationFlux`,
    `pgkdv_conservation_law`, `massPeriodic`, `massLine`, `hasDerivAt_massPeriodic_eq_zero`,
    `hasDerivAt_massLine_eq_zero`, `momentumPeriodic`, `momentumLine`, `momentumFlux`,
    `pgkdv_momentum_conservation_law`, `hasDerivAt_momentumPeriodic`, `hasDerivAt_momentumLine`,
    `deriv_variationalDerivN_eq_partialX`, `hasDerivAt_momentumPeriodic_eq_zero`,
    `hasDerivAt_momentumLine_eq_zero`.
  * Section 6.2: `defs_intended_domain_nonvacuous`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial
open scoped ContDiff Topology

namespace Papers.arxiv_2609_12006

section ConservationLaws

private lemma continuous_partialX_slice' {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (t : ℝ) :
    Continuous (fun x ↦ partialX u x t) := by
  simpa [partialX_def, iteratedDeriv_one] using
    (contDiff_sliceX hu t).continuous_iteratedDeriv 1 (by norm_num)

private lemma continuous_partialXXX_slice {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u) (t : ℝ) :
    Continuous (fun x ↦ partialXXX u x t) :=
  (contDiff_sliceX hu t).continuous_iteratedDeriv 3 (by norm_num)

private lemma continuous_partialT_slice' {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (t : ℝ) :
    Continuous (fun x ↦ partialT u x t) :=
  (contDiff_partialT 1 hu (by norm_num)).continuous.comp (continuous_id.prodMk continuous_const)

/-- Conserved mass-flux density `A(u) + κ u_{xx}` in `u_t + ∂_x (A(u) + κ u_{xx}) = 0`. -/
def conservationFlux (P : Polynomial ℝ) (κ : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  (potentialPoly P).eval (u (x, t)) + κ * partialXX u x t

/-- Definitional expansion of `conservationFlux`. -/
theorem conservationFlux_def (P : Polynomial ℝ) (κ : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    conservationFlux P κ u x t = (potentialPoly P).eval (u (x, t)) + κ * partialXX u x t := by
  rfl

private lemma hasDerivAt_conservationFlux {P : Polynomial ℝ} {κ : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (x t : ℝ) :
    HasDerivAt (fun y ↦ conservationFlux P κ u y t)
      (P.eval (u (x, t)) * partialX u x t + κ * partialXXX u x t) x := by
  have hpot : HasDerivAt (fun y ↦ (potentialPoly P).eval (u (y, t)))
      (P.eval (u (x, t)) * partialX u x t) x := by
    have h1 := ((potentialPoly P).hasDerivAt (u (x, t))).comp x
      (hasDerivAt_partialX (by norm_num) hu x t)
    rw [derivative_potentialPoly] at h1; exact h1
  exact hpot.add ((hasDerivAt_partialXX_eq_partialXXX le_rfl hu x t).const_mul κ)

/-- Local conservation law `u_t + ∂_x (A(u) + κ u_{xx}) = 0` for any `IsPgKdVSolution P κ u`. -/
theorem pgkdv_conservation_law {P : Polynomial ℝ} {κ : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsPgKdVSolution P κ u) (x t : ℝ) :
    partialT u x t + deriv (fun y ↦ conservationFlux P κ u y t) x = 0 := by
  rw [(hasDerivAt_conservationFlux hu.1 x t).deriv, ← add_assoc]; exact hu.2 x t

/-- Periodic mass functional `M[f] = ∫_a^{a+L} f(x) dx`. -/
def massPeriodic (a L : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x in a..(a + L), f x

/-- Definitional expansion of `massPeriodic`. -/
theorem massPeriodic_def (a L : ℝ) (f : ℝ → ℝ) :
    massPeriodic a L f = ∫ x in a..(a + L), f x := by rfl

/-- Whole-line mass functional `M[f] = ∫_{-∞}^∞ f(x) dx`. -/
def massLine (f : ℝ → ℝ) : ℝ := ∫ x : ℝ, f x

/-- Definitional expansion of `massLine`. -/
theorem massLine_def (f : ℝ → ℝ) : massLine f = ∫ x : ℝ, f x := by rfl

/-- Mass conservation on `[a, a + L]` along any `C^4` spatially `L`-periodic solution of
`IsPgKdVSolution P κ u`. -/
theorem hasDerivAt_massPeriodic_eq_zero {P : Polynomial ℝ} {κ L : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hper : ∀ τ, Function.Periodic (fun x ↦ u (x, τ)) L)
    (hsol : IsPgKdVSolution P κ u) (a t : ℝ) :
    HasDerivAt (fun τ ↦ massPeriodic a L (fun x ↦ u (x, τ))) 0 t := by
  have hderiv := hasDerivAt_intervalIntegral_of_contDiff (F := fun τ x ↦ u (x, τ))
    ((hu.of_le (by norm_num)).comp (contDiff_snd.prodMk contDiff_fst)) a (a + L) t
  have hint : ∫ x in a..(a + L), partialT u x t = 0 := by
    have hcon : ∀ x, partialT u x t = -deriv (fun y ↦ conservationFlux P κ u y t) x :=
      fun x ↦ eq_neg_of_add_eq_zero_left (pgkdv_conservation_law hsol x t)
    simp_rw [hcon, intervalIntegral.integral_neg]
    have hcont_deriv : Continuous (fun y ↦ deriv (fun z ↦ conservationFlux P κ u z t) y) := by
      rw [show (fun y ↦ deriv (fun z ↦ conservationFlux P κ u z t) y) =
          fun y ↦ P.eval (u (y, t)) * partialX u y t + κ * partialXXX u y t from
        funext fun y ↦ (hasDerivAt_conservationFlux hsol.1 y t).deriv]
      exact ((P.continuous_aeval.comp (contDiff_sliceX hu t).continuous).mul
        (continuous_partialX_slice' (hu.of_le (by norm_num)) t)).add
        (continuous_const.mul (continuous_partialXXX_slice hu t))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ (hasDerivAt_conservationFlux hsol.1 y t).deriv ▸
        hasDerivAt_conservationFlux hsol.1 y t) (hcont_deriv.intervalIntegrable a (a + L))]
    have hu_per : u (a + L, t) = u (a, t) := hper t a
    have hxx_per : partialXX u (a + L) t = partialXX u a t := periodic_iteratedDeriv (hper t) 2 a
    rw [conservationFlux_def, conservationFlux_def, hu_per, hxx_per, sub_self, neg_zero]
  convert hderiv using 1; · rfl
  · simpa [partialT_def] using hint.symm

/-- Mass conservation on `ℝ` along any `C^4` solution of `IsPgKdVSolution P κ u` satisfying
Leibniz integral differentiation bounds and matching asymptotic flux limits at `±∞`. -/
theorem hasDerivAt_massLine_eq_zero {P : Polynomial ℝ} {κ : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hsol : IsPgKdVSolution P κ u) {t c : ℝ}
    (hu_int : Integrable (fun x ↦ u (x, t))) {s : Set ℝ} (hs : s ∈ 𝓝 t) {bound : ℝ → ℝ}
    (hbound : ∀ᵐ x, ∀ τ ∈ s, ‖partialT u x τ‖ ≤ bound x) (hbound_int : Integrable bound)
    (htop : Tendsto (fun x ↦ conservationFlux P κ u x t) atTop (𝓝 c))
    (hbot : Tendsto (fun x ↦ conservationFlux P κ u x t) atBot (𝓝 c)) :
    HasDerivAt (fun τ ↦ massLine (fun x ↦ u (x, τ))) 0 t := by
  obtain ⟨hpt_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.Eventually.of_forall fun τ ↦ (contDiff_sliceX hu τ).continuous.aestronglyMeasurable)
    hu_int ((continuous_partialT_slice' (hu.of_le (by norm_num)) t).aestronglyMeasurable)
    hbound hbound_int (Filter.Eventually.of_forall fun x τ _ ↦
      hasDerivAt_partialT le_rfl (hu.of_le (by norm_num)) x τ)
  have hint : ∫ x : ℝ, partialT u x t = 0 := by
    have hcon : ∀ x, partialT u x t = -deriv (fun y ↦ conservationFlux P κ u y t) x :=
      fun x ↦ eq_neg_of_add_eq_zero_left (pgkdv_conservation_law hsol x t)
    have hflux_int : Integrable (fun x ↦ deriv (fun y ↦ conservationFlux P κ u y t) x) := by
      rw [show (fun x ↦ deriv (fun y ↦ conservationFlux P κ u y t) x) =
          fun x ↦ -partialT u x t from funext fun x ↦ by linarith [hcon x]]
      exact hpt_int.neg
    have hflux_deriv : ∀ x, HasDerivAt (fun y ↦ conservationFlux P κ u y t)
        (deriv (fun y ↦ conservationFlux P κ u y t) x) x := fun x ↦
      (hasDerivAt_conservationFlux hsol.1 x t).deriv ▸ hasDerivAt_conservationFlux hsol.1 x t
    simp_rw [hcon]; rw [MeasureTheory.integral_neg,
      MeasureTheory.integral_of_hasDerivAt_of_tendsto hflux_deriv hflux_int hbot htop,
      sub_self, neg_zero]
  convert hderiv using 1; · rfl
  · rw [hint]

/-- Periodic quadratic momentum functional `N[f] = (1 / 2) ∫_a^{a+L} f(x)^2 dx`. -/
def momentumPeriodic (a L : ℝ) (f : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in a..(a + L), f x ^ 2

/-- Definitional expansion of `momentumPeriodic`. -/
theorem momentumPeriodic_def (a L : ℝ) (f : ℝ → ℝ) :
    momentumPeriodic a L f = (1 / 2 : ℝ) * ∫ x in a..(a + L), f x ^ 2 := by rfl

/-- Whole-line quadratic momentum functional `N[f] = (1 / 2) ∫_{-∞}^∞ f(x)^2 dx`. -/
def momentumLine (f : ℝ → ℝ) : ℝ := (1 / 2 : ℝ) * ∫ x : ℝ, f x ^ 2

/-- Definitional expansion of `momentumLine`. -/
theorem momentumLine_def (f : ℝ → ℝ) : momentumLine f = (1 / 2 : ℝ) * ∫ x : ℝ, f x ^ 2 := by rfl

/-- Conserved momentum flux `B(u) + κ u u_{xx} - (κ / 2) u_x^2` where `B'(u) = u P(u)`. -/
def momentumFlux (P : Polynomial ℝ) (κ : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  (potentialPoly (X * P)).eval (u (x, t)) + κ * u (x, t) * partialXX u x t -
    (κ / 2) * (partialX u x t) ^ 2

/-- Definitional expansion of `momentumFlux`. -/
theorem momentumFlux_def (P : Polynomial ℝ) (κ : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    momentumFlux P κ u x t =
      (potentialPoly (X * P)).eval (u (x, t)) + κ * u (x, t) * partialXX u x t -
        (κ / 2) * (partialX u x t) ^ 2 := by rfl

private lemma hasDerivAt_momentumFlux {P : Polynomial ℝ} {κ : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (x t : ℝ) :
    HasDerivAt (fun y ↦ momentumFlux P κ u y t)
      (u (x, t) * P.eval (u (x, t)) * partialX u x t + κ * u (x, t) * partialXXX u x t) x := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hu1 := hasDerivAt_partialX (by norm_num) hu x t
  have hB : HasDerivAt (fun y ↦ (potentialPoly (X * P)).eval (u (y, t)))
      (u (x, t) * P.eval (u (x, t)) * partialX u x t) x := by
    have h1 : HasDerivAt (fun y ↦ (potentialPoly (X * P)).eval (u (y, t)))
        ((X * P).eval (u (x, t)) * partialX u x t) x := by
      have h0 := ((potentialPoly (X * P)).hasDerivAt (u (x, t))).comp x hu1
      rw [derivative_potentialPoly] at h0; exact h0
    rw [eval_mul, eval_X] at h1; exact h1
  have hxx := hasDerivAt_partialXX_eq_partialXXX le_rfl hu x t
  have hprod : HasDerivAt (fun y ↦ κ * u (y, t) * partialXX u y t)
      (κ * partialX u x t * partialXX u x t + κ * u (x, t) * partialXXX u x t) x := by
    convert (hu1.const_mul κ).mul hxx using 1
  have hx := hasDerivAt_partialX_eq_partialXX le_rfl hu2 x t
  have hkin : HasDerivAt (fun y ↦ (κ / 2) * (partialX u y t) ^ 2)
      (κ * partialX u x t * partialXX u x t) x := by
    convert (hx.pow 2).const_mul (κ / 2) using 1; ring
  have htot : HasDerivAt
      (fun y ↦ (potentialPoly (X * P)).eval (u (y, t)) + κ * u (y, t) * partialXX u y t -
        (κ / 2) * (partialX u y t) ^ 2)
      (u (x, t) * P.eval (u (x, t)) * partialX u x t + κ * u (x, t) * partialXXX u x t) x := by
    convert (hB.add hprod).sub hkin using 1; ring
  exact htot

/-- Local momentum balance law `u u_t + ∂_x (B(u) + κ u u_{xx} - (κ / 2) u_x^2) = 0` for any
`IsPgKdVSolution P κ u`. -/
theorem pgkdv_momentum_conservation_law {P : Polynomial ℝ} {κ : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsPgKdVSolution P κ u) (x t : ℝ) :
    u (x, t) * partialT u x t + deriv (fun y ↦ momentumFlux P κ u y t) x = 0 := by
  rw [(hasDerivAt_momentumFlux hu.1 x t).deriv]
  have h := hu.2 x t
  calc u (x, t) * partialT u x t +
        (u (x, t) * P.eval (u (x, t)) * partialX u x t + κ * u (x, t) * partialXXX u x t)
      = u (x, t) *
          (partialT u x t + P.eval (u (x, t)) * partialX u x t + κ * partialXXX u x t) := by ring
    _ = 0 := by rw [h, mul_zero]

private lemma hasDerivAt_sq_pert (f η : ℝ → ℝ) (ε x : ℝ) :
    HasDerivAt (fun τ ↦ (f x + τ * η x) ^ 2) (2 * (f x + ε * η x) * η x) ε := by
  have hlin : HasDerivAt (fun τ ↦ f x + τ * η x) (η x) ε := by
    simpa using (hasDerivAt_id ε).mul_const (η x) |>.const_add (f x)
  convert hlin.pow 2 using 1; ring

/-- Gateaux variational derivative of `momentumPeriodic`:
`(d / dε)|_{ε=0} N[f + ε η] = ∫_a^{a+L} f(x) η(x) dx`. -/
theorem hasDerivAt_momentumPeriodic (a L : ℝ) {f η : ℝ → ℝ}
    (hf : Continuous f) (hη : Continuous η) :
    HasDerivAt (fun ε ↦ momentumPeriodic a L (fun x ↦ f x + ε * η x))
      (∫ x in a..(a + L), f x * η x) 0 := by
  let F : ℝ → ℝ → ℝ := fun ε x ↦ (f x + ε * η x) ^ 2
  let F' : ℝ → ℝ → ℝ := fun ε x ↦ 2 * (f x + ε * η x) * η x
  let bound : ℝ → ℝ := fun x ↦ 2 * (|f x| + |η x|) * |η x|
  have hbound : ∀ᵐ x ∂volume, x ∈ Set.uIoc a (a + L) →
      ∀ ε ∈ Metric.ball (0 : ℝ) 1, ‖F' ε x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x _ ε hε ↦ ?_
    have hε1 : |ε| ≤ 1 := (mem_ball_zero_iff.mp hε).le
    have htri : |f x + ε * η x| ≤ |f x| + |η x| :=
      (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (η x)])
    simp only [F', bound, Real.norm_eq_abs, abs_mul, abs_two]; gcongr
  obtain ⟨_, hderiv⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Filter.Eventually.of_forall fun ε ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (Continuous.intervalIntegrable (by fun_prop) a (a + L))
    (Continuous.aestronglyMeasurable (by fun_prop)) hbound
    (Continuous.intervalIntegrable (by fun_prop) a (a + L))
    (Filter.Eventually.of_forall fun x _ ε _ ↦ hasDerivAt_sq_pert f η ε x)
  have hscaled := hderiv.const_mul (1 / 2 : ℝ)
  have hint_eq : (1 / 2 : ℝ) * ∫ x in a..(a + L), F' 0 x = ∫ x in a..(a + L), f x * η x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [F']; ring
  rw [hint_eq] at hscaled; simpa [momentumPeriodic_def, F] using hscaled

/-- Gateaux variational derivative of `momentumLine`:
`(d / dε)|_{ε=0} N[f + ε η] = ∫_{-∞}^∞ f(x) η(x) dx`. -/
theorem hasDerivAt_momentumLine {f η : ℝ → ℝ} (hf : Continuous f) (hη : Continuous η)
    (hf_sq : Integrable (fun x ↦ f x ^ 2)) (hη_sq : Integrable (fun x ↦ η x ^ 2)) :
    HasDerivAt (fun ε ↦ momentumLine (fun x ↦ f x + ε * η x))
      (∫ x : ℝ, f x * η x) 0 := by
  let F : ℝ → ℝ → ℝ := fun ε x ↦ (f x + ε * η x) ^ 2
  let F' : ℝ → ℝ → ℝ := fun ε x ↦ 2 * (f x + ε * η x) * η x
  let bound : ℝ → ℝ := fun x ↦ f x ^ 2 + 3 * η x ^ 2
  have hbound : ∀ᵐ x ∂volume, ∀ ε ∈ Metric.ball (0 : ℝ) 1, ‖F' ε x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x ε hε ↦ ?_
    have hε1 : |ε| ≤ 1 := (mem_ball_zero_iff.mp hε).le
    have htri : |f x + ε * η x| ≤ |f x| + |η x| :=
      (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (η x)])
    have h2ab : 2 * |f x| * |η x| ≤ f x ^ 2 + η x ^ 2 := by
      nlinarith [sq_abs (f x), sq_abs (η x), sq_nonneg (|f x| - |η x|)]
    simp only [F', bound, Real.norm_eq_abs, abs_mul, abs_two]
    calc 2 * |f x + ε * η x| * |η x| ≤ 2 * (|f x| + |η x|) * |η x| := by gcongr
      _ = 2 * |f x| * |η x| + 2 * |η x| ^ 2 := by ring
      _ ≤ (f x ^ 2 + η x ^ 2) + 2 * η x ^ 2 := by rw [sq_abs]; gcongr
      _ = f x ^ 2 + 3 * η x ^ 2 := by ring
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Filter.Eventually.of_forall fun ε ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (by simpa [F] using hf_sq) (Continuous.aestronglyMeasurable (by fun_prop)) hbound
    (hf_sq.add (hη_sq.const_mul 3))
    (Filter.Eventually.of_forall fun x ε _ ↦ hasDerivAt_sq_pert f η ε x)
  have hscaled := hderiv.const_mul (1 / 2 : ℝ)
  have hint_eq : (1 / 2 : ℝ) * ∫ x : ℝ, F' 0 x = ∫ x : ℝ, f x * η x := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [F']; ring)
  rw [hint_eq] at hscaled; simpa [momentumLine_def, F] using hscaled

/-- Since `δN / δu = u`, applying the Gardner Poisson operator `D_x` gives
`D_x (δN / δu) = u_x`, generating spatial translations. -/
theorem deriv_variationalDerivN_eq_partialX (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    deriv (fun y ↦ u (y, t)) x = partialX u x t :=
  (partialX_def u x t).symm

/-- Conservation of periodic momentum `N[u]` along any `C^4` spatially `L`-periodic solution of
`IsPgKdVSolution P κ u`. -/
theorem hasDerivAt_momentumPeriodic_eq_zero {P : Polynomial ℝ} {κ L : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hper : ∀ τ, Function.Periodic (fun x ↦ u (x, τ)) L)
    (hsol : IsPgKdVSolution P κ u) (a t : ℝ) :
    HasDerivAt (fun τ ↦ momentumPeriodic a L (fun x ↦ u (x, τ))) 0 t := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hderiv := (hasDerivAt_intervalIntegral_of_contDiff (F := fun τ x ↦ u (x, τ) ^ 2)
    ((hu1.comp (contDiff_snd.prodMk contDiff_fst)).pow 2) a (a + L) t).const_mul (1 / 2 : ℝ)
  have hF'_eq : ∀ x, (1 / 2 : ℝ) * deriv (fun τ ↦ u (x, τ) ^ 2) t =
      u (x, t) * partialT u x t := fun x ↦ by
    have hsq : HasDerivAt (fun τ ↦ u (x, τ) ^ 2) (2 * u (x, t) * partialT u x t) t := by
      convert (hasDerivAt_partialT le_rfl hu1 x t).pow 2 using 1; ring
    rw [hsq.deriv]; ring
  have hint : ∫ x in a..(a + L), deriv (fun τ ↦ u (x, τ) ^ 2) t = 0 := by
    have hcon : ∀ x, deriv (fun τ ↦ u (x, τ) ^ 2) t =
        -2 * deriv (fun y ↦ momentumFlux P κ u y t) x :=
      fun x ↦ by linarith [hF'_eq x, pgkdv_momentum_conservation_law hsol x t]
    simp_rw [hcon, intervalIntegral.integral_const_mul]
    have hcont : Continuous (fun y ↦ deriv (fun z ↦ momentumFlux P κ u z t) y) := by
      rw [show (fun y ↦ deriv (fun z ↦ momentumFlux P κ u z t) y) =
          fun y ↦ u (y, t) * P.eval (u (y, t)) * partialX u y t + κ * u (y, t) * partialXXX u y t
        from funext fun y ↦ (hasDerivAt_momentumFlux hsol.1 y t).deriv]
      have hx1 := (contDiff_sliceX hu t).continuous
      exact ((hx1.mul (P.continuous_aeval.comp hx1)).mul
        (continuous_partialX_slice' (hu.of_le (by norm_num)) t)).add
        ((continuous_const.mul hx1).mul (continuous_partialXXX_slice hu t))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦
      (hasDerivAt_momentumFlux hsol.1 y t).deriv ▸ hasDerivAt_momentumFlux hsol.1 y t)
      (hcont.intervalIntegrable a (a + L))]
    have hu_per : u (a + L, t) = u (a, t) := hper t a
    have hx_per : partialX u (a + L) t = partialX u a t := periodic_deriv (hper t) a
    have hxx_per : partialXX u (a + L) t = partialXX u a t := periodic_iteratedDeriv (hper t) 2 a
    rw [momentumFlux_def, momentumFlux_def, hu_per, hx_per, hxx_per, sub_self, mul_zero]
  convert hderiv using 1; · rfl
  · simp [hint]

/-- Conservation of whole-line momentum `N[u]` along any `C^4` solution of `IsPgKdVSolution P κ u`
satisfying Leibniz integral bounds and matching asymptotic momentum flux limits at `±∞`. -/
theorem hasDerivAt_momentumLine_eq_zero {P : Polynomial ℝ} {κ : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hsol : IsPgKdVSolution P κ u) {t c : ℝ}
    (hu_sq_int : Integrable (fun x ↦ u (x, t) ^ 2)) {s : Set ℝ} (hs : s ∈ 𝓝 t)
    {bound : ℝ → ℝ} (hbound : ∀ᵐ x, ∀ τ ∈ s, ‖2 * u (x, τ) * partialT u x τ‖ ≤ bound x)
    (hbound_int : Integrable bound)
    (htop : Tendsto (fun x ↦ momentumFlux P κ u x t) atTop (𝓝 c))
    (hbot : Tendsto (fun x ↦ momentumFlux P κ u x t) atBot (𝓝 c)) :
    HasDerivAt (fun τ ↦ momentumLine (fun x ↦ u (x, τ))) 0 t := by
  obtain ⟨hpt_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.Eventually.of_forall fun τ ↦
      ((contDiff_sliceX hu τ).continuous.pow 2).aestronglyMeasurable)
    hu_sq_int ((((continuous_const.mul (contDiff_sliceX hu t).continuous).mul
      (continuous_partialT_slice' (hu.of_le (by norm_num)) t))).aestronglyMeasurable)
    hbound hbound_int (Filter.Eventually.of_forall fun x τ _ ↦ by
      convert (hasDerivAt_partialT le_rfl (hu.of_le (by norm_num)) x τ).pow 2 using 1; ring)
  have hscaled := hderiv.const_mul (1 / 2 : ℝ)
  have hint : (1 / 2 : ℝ) * ∫ x : ℝ, 2 * u (x, t) * partialT u x t = 0 := by
    have hcon : ∀ x, 2 * u (x, t) * partialT u x t =
        -2 * deriv (fun y ↦ momentumFlux P κ u y t) x :=
      fun x ↦ by linarith [pgkdv_momentum_conservation_law hsol x t]
    have hflux_int : Integrable (fun x ↦ deriv (fun y ↦ momentumFlux P κ u y t) x) volume := by
      rw [show (fun x ↦ deriv (fun y ↦ momentumFlux P κ u y t) x) =
          fun x ↦ (-1 / 2 : ℝ) * (2 * u (x, t) * partialT u x t) from
        funext fun x ↦ by linarith [hcon x]]
      exact hpt_int.const_mul (-1 / 2 : ℝ)
    have hflux_deriv : ∀ x, HasDerivAt (fun y ↦ momentumFlux P κ u y t)
        (deriv (fun y ↦ momentumFlux P κ u y t) x) x := fun x ↦
      (hasDerivAt_momentumFlux hsol.1 x t).deriv ▸ hasDerivAt_momentumFlux hsol.1 x t
    simp_rw [hcon]; rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_of_hasDerivAt_of_tendsto hflux_deriv hflux_int hbot htop,
      sub_self, mul_zero, mul_zero]
  convert hscaled using 1; · rfl
  · rw [hint]

end ConservationLaws

section NonVacuity

private def sechSoliton (p : ℝ × ℝ) : ℝ := (Real.cosh (p.1 - p.2))⁻¹

private lemma contDiff_sechSoliton : ContDiff ℝ ⊤ sechSoliton :=
  (Real.contDiff_cosh.comp (contDiff_fst.sub contDiff_snd)).inv fun p ↦
    (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh (p.1 - p.2))).ne'

private lemma deriv_sech_eq (z : ℝ) :
    deriv (fun y : ℝ ↦ (Real.cosh y)⁻¹) z = -Real.sinh z / Real.cosh z ^ 2 := by
  have hne : Real.cosh z ≠ 0 := (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh z)).ne'
  simpa [Pi.inv_def, neg_div] using ((Real.hasDerivAt_cosh z).inv hne).deriv

private lemma second_deriv_sech_eq (z : ℝ) :
    deriv (fun y : ℝ ↦ -Real.sinh y / Real.cosh y ^ 2) z =
      (Real.cosh z)⁻¹ - 2 * (Real.cosh z)⁻¹ ^ 3 := by
  have hne : Real.cosh z ≠ 0 := (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh z)).ne'
  have hden : HasDerivAt (fun y : ℝ ↦ Real.cosh y ^ 2) (2 * Real.cosh z * Real.sinh z) z := by
    convert (Real.hasDerivAt_cosh z).pow 2 using 1; ring
  rw [(by convert (Real.hasDerivAt_sinh z).neg.div hden (pow_ne_zero 2 hne) using 1 :
    HasDerivAt (fun y : ℝ ↦ -Real.sinh y / Real.cosh y ^ 2)
      ((-Real.cosh z * Real.cosh z ^ 2 - -Real.sinh z * (2 * Real.cosh z * Real.sinh z)) /
        (Real.cosh z ^ 2) ^ 2) z).deriv]
  have hid : Real.sinh z ^ 2 = Real.cosh z ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq z]
  field_simp [hne]; rw [hid]; ring

private lemma third_deriv_sech_eq (z : ℝ) :
    iteratedDeriv 3 (fun y : ℝ ↦ (Real.cosh y)⁻¹) z =
      deriv (fun y : ℝ ↦ (Real.cosh y)⁻¹) z -
        6 * (Real.cosh z)⁻¹ ^ 2 * deriv (fun y : ℝ ↦ (Real.cosh y)⁻¹) z := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (deriv (fun y : ℝ ↦ (Real.cosh y)⁻¹)) =
      fun y : ℝ ↦ (Real.cosh y)⁻¹ - 2 * (Real.cosh y)⁻¹ ^ 3 by
      rw [funext deriv_sech_eq]; exact funext second_deriv_sech_eq]
  have hdiff : HasDerivAt (fun y : ℝ ↦ (Real.cosh y)⁻¹)
      (deriv (fun y : ℝ ↦ (Real.cosh y)⁻¹) z) z := by
    convert (Real.hasDerivAt_cosh z).inv
      (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh z)).ne' using 1
    rw [deriv_sech_eq, neg_div]
  exact (by convert hdiff.sub ((hdiff.pow 3).const_mul 2) using 1; ring : HasDerivAt
    (fun y : ℝ ↦ (Real.cosh y)⁻¹ - 2 * (Real.cosh y)⁻¹ ^ 3)
    (deriv (fun y : ℝ ↦ (Real.cosh y)⁻¹) z -
      6 * (Real.cosh z)⁻¹ ^ 2 * deriv (fun y : ℝ ↦ (Real.cosh y)⁻¹) z) z).deriv

private lemma isPgKdVSolution_sechSoliton : IsPgKdVSolution (C 6 * X ^ 2) 1 sechSoliton := by
  refine ⟨contDiff_sechSoliton.of_le (by norm_num), fun x t ↦ ?_⟩
  have hsech : HasDerivAt (fun y : ℝ ↦ (Real.cosh y)⁻¹)
      (deriv (fun y : ℝ ↦ (Real.cosh y)⁻¹) (x - t)) (x - t) := by
    convert (Real.hasDerivAt_cosh (x - t)).inv
      (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh (x - t))).ne' using 1
    rw [deriv_sech_eq, neg_div]
  have hxt : partialT sechSoliton x t = -deriv (fun y : ℝ ↦ (Real.cosh y)⁻¹) (x - t) := by
    have h1 := hsech.scomp t ((hasDerivAt_id t).const_sub x)
    dsimp only [Function.comp_def] at h1; simpa [partialT_def, sechSoliton] using h1.deriv
  have hxx : partialX sechSoliton x t = deriv (fun y : ℝ ↦ (Real.cosh y)⁻¹) (x - t) := by
    have h1 := hsech.scomp x ((hasDerivAt_id x).sub_const t)
    dsimp only [Function.comp_def] at h1; simpa [partialX_def, sechSoliton] using h1.deriv
  have hxxx : partialXXX sechSoliton x t =
      iteratedDeriv 3 (fun y : ℝ ↦ (Real.cosh y)⁻¹) (x - t) := by
    have hshift : ∀ n : ℕ, ∀ z : ℝ,
        iteratedDeriv n (fun y : ℝ ↦ (Real.cosh (y - t))⁻¹) z =
          iteratedDeriv n (fun y : ℝ ↦ (Real.cosh y)⁻¹) (z - t) := by
      intro n; induction n with
      | zero => intro z; simp
      | succ n ih =>
        intro z; rw [iteratedDeriv_succ, iteratedDeriv_succ,
          show iteratedDeriv n (fun y : ℝ ↦ (Real.cosh (y - t))⁻¹) =
            fun y ↦ iteratedDeriv n (fun w : ℝ ↦ (Real.cosh w)⁻¹) (y - t) from funext ih,
          deriv_comp_sub_const]
    simpa [partialXXX_def, sechSoliton] using hshift 3 x
  rw [hxt, hxx, hxxx, third_deriv_sech_eq]
  simp only [sechSoliton, eval_mul, eval_C, eval_pow, eval_X]; ring

/-- Concrete non-vacuity sanity check for the focusing modified KdV polynomial
`P(u) = 6 u^2` (`m = 2`) and `κ = 1`: verifies `1 ≤ P.natDegree`, `κ ≠ 0`,
`potentialPoly P = 2 * X ^ 3`, `superPotentialPoly P = (1 / 2) * X ^ 4`,
`(travelingCurvePoly P 1 2 0 (-8 / 25)).natDegree = 4`, and exhibits the non-constant smooth
soliton `u(x, t) = sech(x - t)` satisfying `IsPgKdVSolution P 1 u`, the Hamiltonian Gardner-bracket
representation, and the local conservation law. -/
theorem defs_intended_domain_nonvacuous :
    let P : Polynomial ℝ := C 6 * X ^ 2
    let κ : ℝ := 1
    1 ≤ P.natDegree ∧ κ ≠ 0 ∧
      potentialPoly P = C 2 * X ^ 3 ∧
      superPotentialPoly P = C (1 / 2 : ℝ) * X ^ 4 ∧
      (travelingCurvePoly P κ 2 0 (-8 / 25)).natDegree = 4 ∧
      ∃ u : ℝ × ℝ → ℝ,
        ContDiff ℝ 4 u ∧ u (0, 0) ≠ u (1, 0) ∧ IsPgKdVSolution P κ u ∧
        (∀ x t : ℝ, partialT u x t = deriv (variationalDerivH P κ (fun y ↦ u (y, t))) x) ∧
        (∀ x t : ℝ, partialT u x t + deriv (fun y ↦ conservationFlux P κ u y t) x = 0) := by
  intro P κ; have hdeg : P.natDegree = 2 := natDegree_C_mul_X_pow 2 6 (by norm_num)
  have hpot : potentialPoly P = C 2 * X ^ 3 := by
    rw [potentialPoly_C_mul, potentialPoly_X_pow, ← mul_assoc, ← C_mul]; norm_num
  have hsup : superPotentialPoly P = C (1 / 2 : ℝ) * X ^ 4 := by
    rw [superPotentialPoly_def, hpot, potentialPoly_C_mul, potentialPoly_X_pow, ← mul_assoc,
      ← C_mul]; norm_num
  have hcurve : (travelingCurvePoly P κ 2 0 (-8 / 25)).natDegree = 4 := by
    rw [travelingCurvePoly_natDegree_eq (by omega) (by norm_num), hdeg]
  refine ⟨by omega, by norm_num, hpot, hsup, hcurve, sechSoliton,
    contDiff_sechSoliton.of_le (by norm_num), ?_, isPgKdVSolution_sechSoliton,
    (isPgKdVSolution_iff_hamiltonian isPgKdVSolution_sechSoliton.1).mp isPgKdVSolution_sechSoliton,
    pgkdv_conservation_law isPgKdVSolution_sechSoliton⟩
  simp only [sechSoliton, sub_zero, Real.cosh_zero, inv_one]
  intro heq
  have hgt : 1 < Real.cosh 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    have := Real.add_one_lt_exp (by norm_num : (-1 : ℝ) ≠ 0)
    rw [Real.cosh_eq]; linarith
  linarith [inv_eq_one.mp heq.symm]

end NonVacuity

end Papers.arxiv_2609_12006
