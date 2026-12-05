module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Falcó, Rebecca M. Crossley, Martina
   Conte, Tommaso Lorenzi, "Speed and stability of segregated waves in a pressure-based model of
   heterogeneous cell populations", arXiv:2609.09043 (v1), https://arxiv.org/abs/2609.09043.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

/-!
# Benguria-Depassier Variational Principle for Moving-Boundary Porous-Fisher Waves

This module formalizes the phase-plane reduction, integration-by-parts identity, quadratic
variational bound (with equality characterization), and explicit `θ`-logistic and Gompertz wave
speed bounds for a generalised porous-Fisher equation with a moving boundary (Section 3.1).

## Main declarations

* `porousFisher_phase_plane_ode`: reduction of `(D(u) u')' + c u' + f(u) = 0` to the
  first-order phase-plane ODE `w(u) d/du (D(u) w(u)) - c w(u) + f(u) = 0` via `w(u) = -u'(z)`.
* `benguria_depassier_integral_identity`: integration-by-parts identity (`eq:int`) for arbitrary
  test functions `φ` with `φ(1) < ∞` and `w(1) = 0`.
* `benguria_depassier_variational_bound`: quadratic completion-of-the-square lower bound
  (`eq:bound`) on `c²` and its equality characterization `φWeight(u) D(u) w(u) = c φ(u)`.
* `expTestFn`, `expTestFnWeight`, `exp_test_function_norm`: exponential test function
  `φ(u) = e^{-κ(u - ϱ)}` satisfying the moving-boundary compatibility `φ(ϱ) = φWeight(ϱ)/κ = 1`.
* `porousFisher_theta_logistic_speed_bound`: lower bound (`c_logistic`) for `D(u) = u^m` and
  `θ`-logistic kinetics `f(u) = u (1 - u^θ)` in terms of `Real.upperIncompleteGamma`.
* `porousFisher_theta_logistic_small_kappa_coeff`: small-`κ` leading-order coefficient
  recovering `1/6` at `m = θ = 1, ϱ = 0`.
* `porousFisher_gompertz_speed_bound`, `porousFisher_gompertz_small_kappa_coeff`: lower bound
  (`c_Gompertz`) and corrected small-`κ` coefficient for Gompertz kinetics `f(u) = -u log u`.

## Source correspondence

* Section 3.1 (`sec:var_princ_1D`, Eqs. `eq:fisher_stefan`–`c_Gompertz`).

## Formalization Notes

* In Eq. `c_logistic` (`main.tex:373`), the denominator writes `1 - (1/2) e^{+κ(1 - ϱ)}` instead of
  `1 - (1/2) e^{-κ(1 - ϱ)}` (contradicting Eq. `eq:phi_int` at `main.tex:350`, Eq. `c_Gompertz` at
  `main.tex:396`, and the small-`κ` expansion at `main.tex:377`). Formalized with the exact
  `1 - (1/2) e^{-κ(1 - ϱ)}` factor; see `README.md#formalization-notes`.
* In `main.tex:391`, the unnumbered Gompertz integral writes `Γ(m+2, κϱ) - Γ(m+2, κ)` inside
  `∂/∂m`, which is corrected to `Γ(m+2, κ) - Γ(m+2, κϱ)` in Eq. `c_Gompertz` (`main.tex:396`).
* In `main.tex:400`, the small-`κ` Gompertz expansion writes `ϱ^{m+1}` instead of `ϱ^{m+2}`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace Papers.arxiv_2609_09043

/-- Helper integral `∫_0^ℓ x^p dx = ℓ^(p + 1) / (p + 1)` for `ℓ > 0` and `p > 0`. -/
private theorem integral_rpow_zero_to_pos {ℓ p : ℝ} (hℓ : 0 < ℓ) (hp : 0 < p) :
    (∫ x in (0 : ℝ)..ℓ, x ^ p) = ℓ ^ (p + 1) / (p + 1) := by
  have hp1 : 0 < p + 1 := by linarith
  have hcont : ContinuousOn (fun x : ℝ => x ^ (p + 1) / (p + 1)) (Icc 0 ℓ) :=
    (continuous_id.continuousOn.rpow_const fun _ _ => Or.inr hp1.le).div_const _
  have hderiv : ∀ x ∈ Ioo 0 ℓ, HasDerivAt (fun t : ℝ => t ^ (p + 1) / (p + 1)) (x ^ p) x := by
    intro x hx
    refine ((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).div_const (p + 1)).congr_deriv ?_
    have hsub : p + 1 - 1 = p := by ring
    rw [hsub]
    field_simp [hp1.ne']
  have hint : IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 ℓ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hℓ.le]
    exact continuous_id.continuousOn.rpow_const fun _ _ => Or.inr hp.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hℓ.le hcont hderiv hint
  rw [hftc, Real.zero_rpow hp1.ne', zero_div, sub_zero]

/-- Phase-plane reduction of the moving-boundary travelling wave ODE (`eq:f-s-tw`):
if `u(z)` is strictly decreasing (`w(u(z)) = -u'(z) > 0`) and solves
`d/dz (D(u(z)) u'(z)) + c u'(z) + f(u(z)) = 0` with `u(0) = ϱ` and `u'(0) = -c / (κ D(ϱ))`,
then `w(u) d/du (D(u) w(u)) - c w(u) + f(u) = 0` and `w(ϱ) = c / (κ D(ϱ))`. -/
theorem porousFisher_phase_plane_ode {u w D f dDw : ℝ → ℝ} {c kappa ϱ z : ℝ}
    (hu0 : u 0 = ϱ) (hdu0 : deriv u 0 = -c / (kappa * D ϱ))
    (hw_rel : ∀ s, w (u s) = -deriv u s)
    (hDw_deriv : HasDerivAt (fun x => D x * w x) (dDw (u z)) (u z))
    (hu_deriv : HasDerivAt u (deriv u z) z)
    (hode_z : deriv (fun s => D (u s) * deriv u s) z + c * deriv u z + f (u z) = 0) :
    w (u z) * dDw (u z) - c * w (u z) + f (u z) = 0 ∧ w ϱ = c / (kappa * D ϱ) := by
  have hcomp : HasDerivAt (fun s => D (u s) * w (u s)) (dDw (u z) * deriv u z) z :=
    hDw_deriv.comp z hu_deriv
  have hfun_eq : (fun s => D (u s) * deriv u s) = (fun s => -(D (u s) * w (u s))) := by
    ext s; rw [hw_rel s]; ring
  have hderiv_eq : deriv (fun s => D (u s) * deriv u s) z = -(dDw (u z) * deriv u z) := by
    rw [hfun_eq]
    exact hcomp.neg.deriv
  rw [hderiv_eq, ← neg_neg (deriv u z), ← hw_rel z] at hode_z
  refine ⟨by linarith, ?_⟩
  rw [← hu0] at hdu0 ⊢
  rw [hw_rel 0, hdu0]
  ring

/-- Benguria-Depassier integration-by-parts identity (`eq:int`):
for `0 ≤ ϱ < 1`, `κ > 0`, `w(1) = 0`, `D(ϱ) w(ϱ) = c / κ`, `φ' = -φ_weight`, and
`w(u) d/du (D(u) w(u)) - c w(u) + f(u) = 0` on `[ϱ, 1]`,
`∫_ϱ^1 (-(1/2) φ_weight(u) w(u)² D(u)² + c w(u) D(u) φ(u)) du + c² φ(ϱ) / (2 κ²)`
`= ∫_ϱ^1 f(u) D(u) φ(u) du`. -/
theorem benguria_depassier_integral_identity
    {w D f dDw φ φWeight : ℝ → ℝ} {c kappa ϱ : ℝ}
    (hϱ1 : ϱ < 1) (hkappa : kappa ≠ 0)
    (hDw_cont : ContinuousOn (fun u => D u * w u) (Icc ϱ 1))
    (hDw_deriv : ∀ u ∈ Ioo ϱ 1, HasDerivAt (fun x => D x * w x) (dDw u) u)
    (hφ_cont : ContinuousOn φ (Icc ϱ 1))
    (hφ_deriv : ∀ u ∈ Ioo ϱ 1, HasDerivAt φ (-φWeight u) u)
    (hw_one : w 1 = 0)
    (hw_rho : D ϱ * w ϱ = c / kappa)
    (hode : ∀ u ∈ Ioo ϱ 1, w u * dDw u - c * w u + f u = 0)
    (hint_lhs : IntervalIntegrable
      (fun u => -(1 / 2) * φWeight u * w u ^ 2 * D u ^ 2 + c * w u * D u * φ u) volume ϱ 1)
    (hint_rhs : IntervalIntegrable (fun u => f u * D u * φ u) volume ϱ 1) :
    (∫ u in ϱ..1, (-(1 / 2) * φWeight u * w u ^ 2 * D u ^ 2 + c * w u * D u * φ u)) +
      c ^ 2 * φ ϱ / (2 * kappa ^ 2) =
    ∫ u in ϱ..1, f u * D u * φ u := by
  let H : ℝ → ℝ := fun u => (1 / 2) * φ u * (D u * w u) ^ 2
  have hH_cont : ContinuousOn H (Icc ϱ 1) :=
    (continuousOn_const.mul hφ_cont).mul (hDw_cont.pow 2)
  have hH_deriv : ∀ u ∈ Ioo ϱ 1,
      HasDerivAt H
        ((-(1 / 2) * φWeight u * w u ^ 2 * D u ^ 2 + c * w u * D u * φ u) -
          f u * D u * φ u) u := by
    intro u hu
    have hd1 : HasDerivAt (fun x => (1 / 2) * φ x) ((1 / 2) * (-φWeight u)) u :=
      (hφ_deriv u hu).const_mul (1 / 2)
    have hd2 : HasDerivAt (fun x => (D x * w x) ^ 2) (2 * (D u * w u) * dDw u) u := by
      convert (hDw_deriv u hu).mul (hDw_deriv u hu) using 2
      · simp [Pi.mul_apply]; ring
      · ring
    have hprod := hd1.mul hd2
    have hode_u := hode u hu
    refine hprod.congr_deriv ?_
    have hmul : φ u * D u * (w u * dDw u) = φ u * D u * (c * w u - f u) := by
      congr 1; linarith
    calc
      1 / 2 * -φWeight u * (D u * w u) ^ 2 + 1 / 2 * φ u * (2 * (D u * w u) * dDw u)
          = -(1 / 2) * φWeight u * w u ^ 2 * D u ^ 2 + φ u * D u * (w u * dDw u) := by ring
      _ = -(1 / 2) * φWeight u * w u ^ 2 * D u ^ 2 + φ u * D u * (c * w u - f u) := by rw [hmul]
      _ = (-(1 / 2) * φWeight u * w u ^ 2 * D u ^ 2 + c * w u * D u * φ u) -
            f u * D u * φ u := by ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hϱ1.le hH_cont hH_deriv
    (hint_lhs.sub hint_rhs)
  rw [intervalIntegral.integral_sub hint_lhs hint_rhs] at hftc
  have hH1 : H 1 = 0 := by simp [H, hw_one]
  have hHϱ : H ϱ = c ^ 2 * φ ϱ / (2 * kappa ^ 2) := by
    dsimp [H]
    rw [hw_rho]
    field_simp [hkappa]
  rw [hH1, hHϱ] at hftc
  linarith

/-- Benguria-Depassier variational wave-speed inequality (`eq:bound`, `main.tex:331-335`):
for `φWeight(u) > 0` on `[ϱ, 1]`,
`(c² / 2) [φ(ϱ) / κ² + ∫_ϱ^1 φ(u)² / φWeight(u) du] ≥ ∫_ϱ^1 f(u) D(u) φ(u) du`,
with equality whenever `φWeight(u) D(u) w(u) = c φ(u)` on `[ϱ, 1]`. -/
theorem benguria_depassier_variational_bound
    {w D f dDw φ φWeight : ℝ → ℝ} {c kappa ϱ : ℝ}
    (hϱ1 : ϱ < 1) (hkappa : kappa ≠ 0)
    (hφWeight_pos : ∀ u ∈ Icc ϱ 1, 0 < φWeight u)
    (hDw_cont : ContinuousOn (fun u => D u * w u) (Icc ϱ 1))
    (hDw_deriv : ∀ u ∈ Ioo ϱ 1, HasDerivAt (fun x => D x * w x) (dDw u) u)
    (hφ_cont : ContinuousOn φ (Icc ϱ 1))
    (hφ_deriv : ∀ u ∈ Ioo ϱ 1, HasDerivAt φ (-φWeight u) u)
    (hw_one : w 1 = 0)
    (hw_rho : D ϱ * w ϱ = c / kappa)
    (hode : ∀ u ∈ Ioo ϱ 1, w u * dDw u - c * w u + f u = 0)
    (hint_lhs : IntervalIntegrable
      (fun u => -(1 / 2) * φWeight u * w u ^ 2 * D u ^ 2 + c * w u * D u * φ u) volume ϱ 1)
    (hint_quad : IntervalIntegrable (fun u => c ^ 2 * φ u ^ 2 / (2 * φWeight u)) volume ϱ 1)
    (hint_rhs : IntervalIntegrable (fun u => f u * D u * φ u) volume ϱ 1) :
    (c ^ 2 / 2) * (φ ϱ / kappa ^ 2 + ∫ u in ϱ..1, φ u ^ 2 / φWeight u) ≥
      ∫ u in ϱ..1, f u * D u * φ u ∧
    ((∀ u ∈ Icc ϱ 1, φWeight u * D u * w u = c * φ u) →
      (c ^ 2 / 2) * (φ ϱ / kappa ^ 2 + ∫ u in ϱ..1, φ u ^ 2 / φWeight u) =
        ∫ u in ϱ..1, f u * D u * φ u) := by
  have hid := benguria_depassier_integral_identity hϱ1 hkappa hDw_cont hDw_deriv hφ_cont hφ_deriv
    hw_one hw_rho hode hint_lhs hint_rhs
  have hdiff_pt : ∀ u ∈ Icc ϱ 1,
      c ^ 2 * φ u ^ 2 / (2 * φWeight u) -
        (-(1 / 2) * φWeight u * w u ^ 2 * D u ^ 2 + c * w u * D u * φ u) =
        (φWeight u * D u * w u - c * φ u) ^ 2 / (2 * φWeight u) := by
    intro u hu
    have hpos : 0 < φWeight u := hφWeight_pos u hu
    field_simp [hpos.ne']
    ring
  have hpt : ∀ u ∈ Icc ϱ 1,
      -(1 / 2) * φWeight u * w u ^ 2 * D u ^ 2 + c * w u * D u * φ u ≤
        c ^ 2 * φ u ^ 2 / (2 * φWeight u) := by
    intro u hu
    have hpos : 0 < φWeight u := hφWeight_pos u hu
    have hsq : 0 ≤ (φWeight u * D u * w u - c * φ u) ^ 2 / (2 * φWeight u) := by positivity
    linarith [hdiff_pt u hu]
  have hint_le : (∫ u in ϱ..1,
      (-(1 / 2) * φWeight u * w u ^ 2 * D u ^ 2 + c * w u * D u * φ u)) ≤
      ∫ u in ϱ..1, c ^ 2 * φ u ^ 2 / (2 * φWeight u) :=
    intervalIntegral.integral_mono_on hϱ1.le hint_lhs hint_quad hpt
  have hfactor : (∫ u in ϱ..1, c ^ 2 * φ u ^ 2 / (2 * φWeight u)) =
      (c ^ 2 / 2) * ∫ u in ϱ..1, φ u ^ 2 / φWeight u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => by ring
  refine ⟨?_, ?_⟩
  · rw [ge_iff_le]
    calc
      ∫ u in ϱ..1, f u * D u * φ u
          = (∫ u in ϱ..1, -(1 / 2) * φWeight u * w u ^ 2 * D u ^ 2 + c * w u * D u * φ u) +
              c ^ 2 * φ ϱ / (2 * kappa ^ 2) := hid.symm
      _ ≤ (c ^ 2 / 2) * (∫ u in ϱ..1, φ u ^ 2 / φWeight u) +
            c ^ 2 * φ ϱ / (2 * kappa ^ 2) := by linarith [hint_le, hfactor]
      _ = (c ^ 2 / 2) * (φ ϱ / kappa ^ 2 + ∫ u in ϱ..1, φ u ^ 2 / φWeight u) := by ring
  · intro heq_opt
    have hint_eq : (∫ u in ϱ..1,
        (-(1 / 2) * φWeight u * w u ^ 2 * D u ^ 2 + c * w u * D u * φ u)) =
        ∫ u in ϱ..1, c ^ 2 * φ u ^ 2 / (2 * φWeight u) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hϱ1.le] at hu
      have h0 := hdiff_pt u hu
      rw [heq_opt u hu, sub_self, zero_pow two_ne_zero, zero_div] at h0
      linarith
    rw [← hid, hint_eq, hfactor]
    ring

/-- Exponential test function `φ(u) = exp(-κ (u - ϱ))` (`def:varphiu`). -/
def expTestFn (kappa ϱ u : ℝ) : ℝ :=
  Real.exp (-kappa * (u - ϱ))

theorem expTestFn_def (kappa ϱ u : ℝ) :
    expTestFn kappa ϱ u = Real.exp (-kappa * (u - ϱ)) := by
  unfold expTestFn; rfl

/-- Negative derivative weight `φ_weight(u) = -φ'(u) = κ exp(-κ (u - ϱ))` (`main.tex:324`). -/
def expTestFnWeight (kappa ϱ u : ℝ) : ℝ :=
  kappa * Real.exp (-kappa * (u - ϱ))

theorem expTestFnWeight_def (kappa ϱ u : ℝ) :
    expTestFnWeight kappa ϱ u = kappa * Real.exp (-kappa * (u - ϱ)) := by
  unfold expTestFnWeight; rfl

/-- Properties and integral norm of the exponential test function (`main.tex:341` and `eq:phi_int`):
`φ(ϱ) = 1`, `φ'(u) = -φ_weight(u)`, `φ(ϱ) = φ_weight(ϱ) / κ`, and
`∫_ϱ^1 φ(u)² / φ_weight(u) du = (1 / κ²) (1 - exp(-κ (1 - ϱ)))`. -/
theorem exp_test_function_norm {kappa ϱ : ℝ} (hkappa : 0 < kappa) (hϱ1 : ϱ ≤ 1) :
    expTestFn kappa ϱ ϱ = 1 ∧
      expTestFn kappa ϱ ϱ = expTestFnWeight kappa ϱ ϱ / kappa ∧
      (∀ u : ℝ, HasDerivAt (expTestFn kappa ϱ) (-expTestFnWeight kappa ϱ u) u) ∧
      (∫ u in ϱ..1, expTestFn kappa ϱ u ^ 2 / expTestFnWeight kappa ϱ u) =
        (1 / kappa ^ 2) * (1 - Real.exp (-kappa * (1 - ϱ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [expTestFn_def]
  · simp [expTestFn_def, expTestFnWeight_def, div_self hkappa.ne']
  · intro u
    unfold expTestFn expTestFnWeight
    have hd : HasDerivAt (fun x => -kappa * (x - ϱ)) (-kappa) u := by
      refine (((hasDerivAt_id u).sub_const ϱ).const_mul (-kappa)).congr_deriv ?_
      ring
    refine hd.exp.congr_deriv ?_
    ring
  · have hcongr : ∀ u ∈ uIcc ϱ 1,
        expTestFn kappa ϱ u ^ 2 / expTestFnWeight kappa ϱ u =
          (1 / kappa) * Real.exp (-kappa * (u - ϱ)) := by
      intro u _
      unfold expTestFn expTestFnWeight
      have hexp : Real.exp (-kappa * (u - ϱ)) ≠ 0 := Real.exp_ne_zero _
      field_simp [hkappa.ne', hexp]
    rw [intervalIntegral.integral_congr hcongr]
    have hcont :
        ContinuousOn (fun u => -(1 / kappa ^ 2) * Real.exp (-kappa * (u - ϱ))) (Icc ϱ 1) := by
      fun_prop
    have hderiv : ∀ u ∈ Ioo ϱ 1,
        HasDerivAt (fun x => -(1 / kappa ^ 2) * Real.exp (-kappa * (x - ϱ)))
          ((1 / kappa) * Real.exp (-kappa * (u - ϱ))) u := by
      intro u _
      have hd : HasDerivAt (fun x => -kappa * (x - ϱ)) (-kappa) u := by
        refine (((hasDerivAt_id u).sub_const ϱ).const_mul (-kappa)).congr_deriv ?_
        ring
      refine (hd.exp.const_mul (-(1 / kappa ^ 2))).congr_deriv ?_
      field_simp [hkappa.ne']
    have hint :
        IntervalIntegrable (fun u => (1 / kappa) * Real.exp (-kappa * (u - ϱ))) volume ϱ 1 :=
      (by fun_prop :
        Continuous fun u => (1 / kappa) * Real.exp (-kappa * (u - ϱ))).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hϱ1 hcont hderiv hint
    rw [hftc]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    ring

/-- Finite-interval incomplete gamma integral identity (`main.tex:368` and `main.tex:446`):
for `0 ≤ ϱ ≤ 1`, `κ > 0`, and `s > 0`,
`∫_ϱ^1 u^{s - 1} exp(-κ u) du = κ^{-s} (Γ(s, κ ϱ) - Γ(s, κ))`. -/
theorem integral_rpow_mul_exp_neg_eq_upperIncompleteGamma
    {s kappa ϱ : ℝ} (hs : 0 < s) (hkappa : 0 < kappa) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) :
    (∫ u in ϱ..1, u ^ (s - 1) * Real.exp (-kappa * u)) =
      (1 / kappa ^ s) *
        (Real.upperIncompleteGamma s (kappa * ϱ) - Real.upperIncompleteGamma s kappa) := by
  let F : ℝ → ℝ := fun u => -(1 / kappa ^ s) * Real.upperIncompleteGamma s (kappa * u)
  have hcont : ContinuousOn F (Icc ϱ 1) :=
    (continuous_const.mul
      ((Real.continuous_upperIncompleteGamma hs).comp
        (continuous_const.mul continuous_id))).continuousOn
  have hderiv : ∀ u ∈ Ioo ϱ 1, HasDerivAt F (u ^ (s - 1) * Real.exp (-kappa * u)) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_le_of_lt hϱ0 hu.1
    have hku_pos : 0 < kappa * u := mul_pos hkappa hu_pos
    have hlin : HasDerivAt (fun x => kappa * x) kappa u := by
      simpa using (hasDerivAt_id u).const_mul kappa
    have hg := (Real.hasDerivAt_upperIncompleteGamma s hku_pos).comp u hlin
    refine (hg.const_mul (-(1 / kappa ^ s))).congr_deriv ?_
    have hk_pow : kappa ^ s ≠ 0 := (Real.rpow_pos_of_pos hkappa s).ne'
    have hsplit : (kappa * u) ^ (s - 1) = kappa ^ (s - 1) * u ^ (s - 1) :=
      Real.mul_rpow hkappa.le hu_pos.le
    rw [hsplit, Real.rpow_sub hkappa, Real.rpow_one]
    field_simp [hkappa.ne', hk_pow]
  have hint : IntervalIntegrable (fun u => u ^ (s - 1) * Real.exp (-kappa * u)) volume ϱ 1 := by
    have hsub : Ioc ϱ 1 ⊆ Ioi 0 := fun x hx => lt_of_le_of_lt hϱ0 hx.1
    have hmeas : IntegrableOn (fun u => u ^ (s - 1) * Real.exp (-kappa * u)) (Ioi 0) := by
      have heq : (fun u => u ^ (s - 1) * Real.exp (-kappa * u)) =
          (fun u => u ^ (s - 1) * Real.exp (-(kappa * u))) := by ext u; ring_nf
      rw [heq]
      exact Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hs hkappa (le_refl 0)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hϱ1).mpr (hmeas.mono_set hsub)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hϱ1 hcont hderiv hint
  rw [hftc]
  dsimp [F]
  rw [mul_one]
  ring

/-- `θ`-logistic RHS integral and speed lower bound (`c_logistic`, `main.tex:368-373`, with the
exact denominator `1 - (1/2) e^{-κ(1 - ϱ)}`):
for `D(u) = u^m` (`m ≥ 0`), `f(u) = u (1 - u^θ)` (`θ > 0`), and `φ(u) = exp(-κ (u - ϱ))`,
`∫_ϱ^1 f(u) D(u) φ(u) du = (e^{κ ϱ} / κ^{m+2})`
`[Γ(m+2, κϱ) - Γ(m+2, κ) - κ^{-θ} Γ(m+2+θ, κϱ) + κ^{-θ} Γ(m+2+θ, κ)]`,
yielding the lower bound on `c²`. -/
theorem porousFisher_theta_logistic_speed_bound
    {m theta kappa ϱ c : ℝ}
    (hm : 0 ≤ m) (htheta : 0 < theta) (hkappa : 0 < kappa) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ < 1)
    (hvar : (c ^ 2 / 2) *
      (expTestFn kappa ϱ ϱ / kappa ^ 2 +
        ∫ u in ϱ..1, expTestFn kappa ϱ u ^ 2 / expTestFnWeight kappa ϱ u) ≥
      ∫ u in ϱ..1, (u * (1 - u ^ theta)) * u ^ m * expTestFn kappa ϱ u) :
    (∫ u in ϱ..1, (u * (1 - u ^ theta)) * u ^ m * expTestFn kappa ϱ u) =
      (Real.exp (kappa * ϱ) / kappa ^ (m + 2)) *
        (Real.upperIncompleteGamma (m + 2) (kappa * ϱ) -
          Real.upperIncompleteGamma (m + 2) kappa -
          (1 / kappa ^ theta) * Real.upperIncompleteGamma (m + 2 + theta) (kappa * ϱ) +
          (1 / kappa ^ theta) * Real.upperIncompleteGamma (m + 2 + theta) kappa) ∧
    c ^ 2 ≥
      (Real.exp (kappa * ϱ) / (kappa ^ m * (1 - (1 / 2) * Real.exp (-kappa * (1 - ϱ))))) *
        (Real.upperIncompleteGamma (m + 2) (kappa * ϱ) -
          Real.upperIncompleteGamma (m + 2) kappa -
          (1 / kappa ^ theta) * Real.upperIncompleteGamma (m + 2 + theta) (kappa * ϱ) +
          (1 / kappa ^ theta) * Real.upperIncompleteGamma (m + 2 + theta) kappa) := by
  have hm2 : 0 < m + 2 := by linarith
  have hm2t : 0 < m + 2 + theta := by linarith
  have h1_int :
      IntervalIntegrable (fun u => u ^ (m + 2 - 1) * Real.exp (-kappa * u)) volume ϱ 1 := by
    have hmeas : IntegrableOn (fun u => u ^ (m + 2 - 1) * Real.exp (-(kappa * u))) (Ioi 0) :=
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hm2 hkappa (le_refl 0)
    have heq : (fun u => u ^ (m + 2 - 1) * Real.exp (-kappa * u)) =
        (fun u => u ^ (m + 2 - 1) * Real.exp (-(kappa * u))) := by ext u; ring_nf
    rw [heq]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hϱ1.le).mpr
      (hmeas.mono_set fun x hx => lt_of_le_of_lt hϱ0 hx.1)
  have h2_int : IntervalIntegrable
      (fun u => u ^ (m + 2 + theta - 1) * Real.exp (-kappa * u)) volume ϱ 1 := by
    have hmeas :
        IntegrableOn (fun u => u ^ (m + 2 + theta - 1) * Real.exp (-(kappa * u))) (Ioi 0) :=
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hm2t hkappa (le_refl 0)
    have heq : (fun u => u ^ (m + 2 + theta - 1) * Real.exp (-kappa * u)) =
        (fun u => u ^ (m + 2 + theta - 1) * Real.exp (-(kappa * u))) := by ext u; ring_nf
    rw [heq]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hϱ1.le).mpr
      (hmeas.mono_set fun x hx => lt_of_le_of_lt hϱ0 hx.1)
  have hrhs_eq :
      (∫ u in ϱ..1, (u * (1 - u ^ theta)) * u ^ m * expTestFn kappa ϱ u) =
        Real.exp (kappa * ϱ) *
          ((∫ u in ϱ..1, u ^ (m + 2 - 1) * Real.exp (-kappa * u)) -
            (∫ u in ϱ..1, u ^ (m + 2 + theta - 1) * Real.exp (-kappa * u))) := by
    rw [← intervalIntegral.integral_sub h1_int h2_int, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hϱ1.le] at hu
    unfold expTestFn
    have hsplit_exp :
        Real.exp (-kappa * (u - ϱ)) = Real.exp (kappa * ϱ) * Real.exp (-kappa * u) := by
      rw [← Real.exp_add]; congr 1; ring
    rcases eq_or_lt_of_le (le_trans hϱ0 hu.1) with rfl | hupos
    · have hm1 : m + 2 - 1 ≠ 0 := by linarith
      have hm1t : m + 2 + theta - 1 ≠ 0 := by linarith
      simp [Real.zero_rpow hm1, Real.zero_rpow hm1t]
    · have hp1 : u * u ^ m = u ^ (m + 2 - 1) := by
        calc
          u * u ^ m = u ^ (1 : ℝ) * u ^ m := by rw [Real.rpow_one]
          _ = u ^ (1 + m) := (Real.rpow_add hupos 1 m).symm
          _ = u ^ (m + 2 - 1) := by congr 1; ring
      have hp2 : u * u ^ theta * u ^ m = u ^ (m + 2 + theta - 1) := by
        calc
          u * u ^ theta * u ^ m = (u ^ (1 : ℝ) * u ^ theta) * u ^ m := by rw [Real.rpow_one]
          _ = u ^ (1 + theta) * u ^ m := by rw [← Real.rpow_add hupos 1 theta]
          _ = u ^ (1 + theta + m) := (Real.rpow_add hupos (1 + theta) m).symm
          _ = u ^ (m + 2 + theta - 1) := by congr 1; ring
      rw [hsplit_exp]
      calc
        u * (1 - u ^ theta) * u ^ m * (Real.exp (kappa * ϱ) * Real.exp (-kappa * u))
            = Real.exp (kappa * ϱ) *
                ((u * u ^ m) * Real.exp (-kappa * u) -
                  (u * u ^ theta * u ^ m) * Real.exp (-kappa * u)) := by
              ring
        _ = Real.exp (kappa * ϱ) *
              (u ^ (m + 2 - 1) * Real.exp (-kappa * u) -
                u ^ (m + 2 + theta - 1) * Real.exp (-kappa * u)) := by
              rw [hp1, hp2]
  rw [integral_rpow_mul_exp_neg_eq_upperIncompleteGamma hm2 hkappa hϱ0 hϱ1.le,
    integral_rpow_mul_exp_neg_eq_upperIncompleteGamma hm2t hkappa hϱ0 hϱ1.le] at hrhs_eq
  have hkm : kappa ^ m ≠ 0 := (Real.rpow_pos_of_pos hkappa m).ne'
  have hkt : kappa ^ theta ≠ 0 := (Real.rpow_pos_of_pos hkappa theta).ne'
  have hkm2 : kappa ^ (m + 2) = kappa ^ m * kappa ^ 2 := by
    rw [Real.rpow_add hkappa, Real.rpow_two]
  have hkm2t : kappa ^ (m + 2 + theta) = kappa ^ (m + 2) * kappa ^ theta :=
    Real.rpow_add hkappa (m + 2) theta
  have hrhs_simplified :
      (∫ u in ϱ..1, (u * (1 - u ^ theta)) * u ^ m * expTestFn kappa ϱ u) =
        (Real.exp (kappa * ϱ) / kappa ^ (m + 2)) *
          (Real.upperIncompleteGamma (m + 2) (kappa * ϱ) -
            Real.upperIncompleteGamma (m + 2) kappa -
            (1 / kappa ^ theta) * Real.upperIncompleteGamma (m + 2 + theta) (kappa * ϱ) +
            (1 / kappa ^ theta) * Real.upperIncompleteGamma (m + 2 + theta) kappa) := by
    rw [hrhs_eq, hkm2t]
    field_simp [hkappa.ne', hkm, hkt]
    ring
  refine ⟨hrhs_simplified, ?_⟩
  obtain ⟨hφ0, _, _, hnorm⟩ := exp_test_function_norm hkappa hϱ1.le
  rw [hφ0, hnorm] at hvar
  have hden_pos : 0 < 1 - (1 / 2) * Real.exp (-kappa * (1 - ϱ)) := by
    have hexp_lt : Real.exp (-kappa * (1 - ϱ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hlhs_eq :
      (c ^ 2 / 2) * (1 / kappa ^ 2 + (1 / kappa ^ 2) * (1 - Real.exp (-kappa * (1 - ϱ)))) =
        (c ^ 2 / kappa ^ 2) * (1 - (1 / 2) * Real.exp (-kappa * (1 - ϱ))) := by
    ring
  rw [hlhs_eq, hrhs_simplified, hkm2] at hvar
  rw [ge_iff_le, div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hkappa m) hden_pos)]
  have hmul := mul_le_mul_of_nonneg_left hvar
    (mul_nonneg (sq_nonneg kappa) (Real.rpow_pos_of_pos hkappa m).le)
  have hcancel1 : (kappa ^ 2 * kappa ^ m) *
      (c ^ 2 / kappa ^ 2 * (1 - 1 / 2 * Real.exp (-kappa * (1 - ϱ)))) =
      c ^ 2 * (kappa ^ m * (1 - 1 / 2 * Real.exp (-kappa * (1 - ϱ)))) := by
    field_simp [hkappa.ne']
  have hcancel2 : (kappa ^ 2 * kappa ^ m) *
      (Real.exp (kappa * ϱ) / (kappa ^ m * kappa ^ 2) *
        (Real.upperIncompleteGamma (m + 2) (kappa * ϱ) -
          Real.upperIncompleteGamma (m + 2) kappa -
          1 / kappa ^ theta * Real.upperIncompleteGamma (m + 2 + theta) (kappa * ϱ) +
          1 / kappa ^ theta * Real.upperIncompleteGamma (m + 2 + theta) kappa)) =
      Real.exp (kappa * ϱ) *
        (Real.upperIncompleteGamma (m + 2) (kappa * ϱ) -
          Real.upperIncompleteGamma (m + 2) kappa -
          1 / kappa ^ theta * Real.upperIncompleteGamma (m + 2 + theta) (kappa * ϱ) +
          1 / kappa ^ theta * Real.upperIncompleteGamma (m + 2 + theta) kappa) := by
    field_simp [hkappa.ne', hkm]
  rw [hcancel1, hcancel2] at hmul
  exact hmul

/-- Leading-order `O(κ²)` small-`κ` coefficient in the `θ`-logistic speed bound
(`main.tex:377-379`):
`2 ∫_ϱ^1 u^{m+1} (1 - u^θ) du = (2 / ((m+2)(m+2+θ)))`
`[(m+2+θ)(1 - ϱ^{m+2}) - (m+2)(1 - ϱ^{m+2+θ})]`,
which evaluates to `1/6` when `m = 1, θ = 1, ϱ = 0`. -/
theorem porousFisher_theta_logistic_small_kappa_coeff
    {m theta ϱ : ℝ} (hm : 0 ≤ m) (htheta : 0 < theta) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) :
    2 * (∫ u in ϱ..1, u ^ (m + 1) * (1 - u ^ theta)) =
      (2 / ((m + 2) * (m + 2 + theta))) *
        ((m + 2 + theta) * (1 - ϱ ^ (m + 2)) - (m + 2) * (1 - ϱ ^ (m + 2 + theta))) ∧
    (m = 1 → theta = 1 → ϱ = 0 →
      2 * (∫ u in ϱ..1, u ^ (m + 1) * (1 - u ^ theta)) = 1 / 6) := by
  have hm1 : 0 < m + 1 := by linarith
  have hm2 : 0 < m + 2 := by linarith
  have hm1t : 0 < m + 1 + theta := by linarith
  have hm2t : 0 < m + 2 + theta := by linarith
  have h1 : (∫ u in ϱ..1, u ^ (m + 1)) = (1 - ϱ ^ (m + 2)) / (m + 2) := by
    have hi0ϱ : IntervalIntegrable (fun u : ℝ => u ^ (m + 1)) volume 0 ϱ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hϱ0]
      exact continuous_id.continuousOn.rpow_const fun _ _ => Or.inr hm1.le
    have hiϱ1 : IntervalIntegrable (fun u : ℝ => u ^ (m + 1)) volume ϱ 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hϱ1]
      exact continuous_id.continuousOn.rpow_const fun _ _ => Or.inr hm1.le
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi0ϱ hiϱ1
    have h01 := integral_rpow_zero_to_pos zero_lt_one hm1
    rw [Real.one_rpow, show m + 1 + 1 = m + 2 by ring] at h01
    rcases eq_or_lt_of_le hϱ0 with rfl | hϱpos
    · rw [h01, Real.zero_rpow hm2.ne', sub_zero]
    · have h0ϱ := integral_rpow_zero_to_pos hϱpos hm1
      rw [show m + 1 + 1 = m + 2 by ring] at h0ϱ
      rw [sub_div]
      linarith
  have h2 : (∫ u in ϱ..1, u ^ (m + 1 + theta)) = (1 - ϱ ^ (m + 2 + theta)) / (m + 2 + theta) := by
    have hi0ϱ : IntervalIntegrable (fun u : ℝ => u ^ (m + 1 + theta)) volume 0 ϱ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hϱ0]
      exact continuous_id.continuousOn.rpow_const fun _ _ => Or.inr hm1t.le
    have hiϱ1 : IntervalIntegrable (fun u : ℝ => u ^ (m + 1 + theta)) volume ϱ 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hϱ1]
      exact continuous_id.continuousOn.rpow_const fun _ _ => Or.inr hm1t.le
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi0ϱ hiϱ1
    have h01 := integral_rpow_zero_to_pos zero_lt_one hm1t
    rw [Real.one_rpow, show m + 1 + theta + 1 = m + 2 + theta by ring] at h01
    rcases eq_or_lt_of_le hϱ0 with rfl | hϱpos
    · rw [h01, Real.zero_rpow hm2t.ne', sub_zero]
    · have h0ϱ := integral_rpow_zero_to_pos hϱpos hm1t
      rw [show m + 1 + theta + 1 = m + 2 + theta by ring] at h0ϱ
      rw [sub_div]
      linarith
  have hdiff : (∫ u in ϱ..1, u ^ (m + 1) * (1 - u ^ theta)) =
      (∫ u in ϱ..1, u ^ (m + 1)) - (∫ u in ϱ..1, u ^ (m + 1 + theta)) := by
    have hi1 : IntervalIntegrable (fun u => u ^ (m + 1)) volume ϱ 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hϱ1]
      exact continuous_id.continuousOn.rpow_const fun _ _ => Or.inr hm1.le
    have hi2 : IntervalIntegrable (fun u => u ^ (m + 1 + theta)) volume ϱ 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hϱ1]
      exact continuous_id.continuousOn.rpow_const fun _ _ => Or.inr hm1t.le
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hϱ1] at hu
    rcases eq_or_lt_of_le (le_trans hϱ0 hu.1) with rfl | hupos
    · simp [Real.zero_rpow hm1.ne', Real.zero_rpow hm1t.ne']
    · rw [mul_sub, mul_one, ← Real.rpow_add hupos]
  have hformula : 2 * (∫ u in ϱ..1, u ^ (m + 1) * (1 - u ^ theta)) =
      (2 / ((m + 2) * (m + 2 + theta))) *
        ((m + 2 + theta) * (1 - ϱ ^ (m + 2)) - (m + 2) * (1 - ϱ ^ (m + 2 + theta))) := by
    rw [hdiff, h1, h2]
    field_simp [hm2.ne', hm2t.ne']
  refine ⟨hformula, ?_⟩
  rintro rfl rfl rfl
  rw [hformula]
  norm_num

/-- Differentiation with respect to the exponent parameter `s > 0` (`main.tex:391`, `main.tex:465`):
for `0 < ϱ < 1`, `κ > 0`, and `s > 0`,
`d/ds [κ^{-s} (Γ(s, κ ϱ) - Γ(s, κ))] = ∫_ϱ^1 u^{s - 1} log(u) exp(-κ u) du`. -/
theorem hasDerivAt_upperIncompleteGamma_diff
    {s kappa ϱ : ℝ} (hs : 0 < s) (hkappa : 0 < kappa) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ < 1) :
    HasDerivAt
      (fun s' => (1 / kappa ^ s') *
        (Real.upperIncompleteGamma s' (kappa * ϱ) - Real.upperIncompleteGamma s' kappa))
      (∫ u in ϱ..1, u ^ (s - 1) * Real.log u * Real.exp (-kappa * u)) s := by
  let F : ℝ → ℝ → ℝ := fun s' u => u ^ (s' - 1) * Real.exp (-kappa * u)
  let F' : ℝ → ℝ → ℝ := fun s' u => u ^ (s' - 1) * Real.log u * Real.exp (-kappa * u)
  let μ := volume.restrict (Ioc ϱ 1)
  have hs_nhds : Ioo (s / 2) (s + 1) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  let C : ℝ := max (ϱ ^ (s / 2 - 1)) 1 * |Real.log ϱ|
  have hC_nonneg : 0 ≤ C := by positivity
  have h_diff : ∀ᵐ u ∂μ, ∀ s' ∈ Ioo (s / 2) (s + 1), HasDerivAt (F · u) (F' s' u) s' := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu s' _ => ?_
    have hu_pos : 0 < u := lt_of_lt_of_le hϱ0 hu.1.le
    have hpow : HasDerivAt (fun x => u ^ (x - 1)) (u ^ (s' - 1) * Real.log u) s' := by
      have h1 : HasDerivAt (fun y : ℝ => Real.exp (Real.log u * y))
          (Real.exp (Real.log u * (s' - 1)) * Real.log u) (s' - 1) := by
        refine (((hasDerivAt_id (s' - 1)).const_mul (Real.log u)).exp).congr_deriv ?_
        simp [mul_comm]
      have h1' : HasDerivAt (fun y : ℝ => u ^ y) (u ^ (s' - 1) * Real.log u) (s' - 1) := by
        simpa [Real.rpow_def_of_pos hu_pos] using h1
      have h2 : HasDerivAt (fun x : ℝ => x - 1) 1 s' := (hasDerivAt_id s').sub_const 1
      have hcomp := h1'.comp s' h2
      simpa [Function.comp_def] using hcomp
    exact hpow.mul_const (Real.exp (-kappa * u))
  have h_bound : ∀ᵐ u ∂μ, ∀ s' ∈ Ioo (s / 2) (s + 1), ‖F' s' u‖ ≤ C := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu s' hs' => ?_
    have hu_pos : 0 < u := lt_of_lt_of_le hϱ0 hu.1.le
    have hu_le1 : u ≤ 1 := hu.2
    have hpow_le : u ^ (s' - 1) ≤ max (ϱ ^ (s / 2 - 1)) 1 := by
      rcases le_or_gt 0 (s' - 1) with hnn | hneg
      · exact le_trans (Real.rpow_le_one hu_pos.le hu_le1 hnn) (le_max_right _ _)
      · have h1 : u ^ (s' - 1) ≤ u ^ (s / 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 (by linarith [hs'.1])
        have h2 : u ^ (s / 2 - 1) ≤ ϱ ^ (s / 2 - 1) :=
          Real.rpow_le_rpow_of_nonpos hϱ0 hu.1.le (by linarith [hs'.1, hneg])
        exact le_trans (h1.trans h2) (le_max_left _ _)
    have hlog_le : |Real.log u| ≤ |Real.log ϱ| := by
      have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu_pos.le hu_le1
      have hlogϱ_le : Real.log ϱ ≤ Real.log u := Real.log_le_log hϱ0 hu.1.le
      rw [abs_of_nonpos hlog_nonpos, abs_of_nonpos (le_trans hlogϱ_le hlog_nonpos)]
      linarith
    have hexp_le : Real.exp (-kappa * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    dsimp [F']
    rw [abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hu_pos _), abs_of_pos (Real.exp_pos _)]
    calc
      u ^ (s' - 1) * |Real.log u| * Real.exp (-kappa * u)
          ≤ u ^ (s' - 1) * |Real.log u| * 1 := by gcongr
      _ = u ^ (s' - 1) * |Real.log u| := mul_one _
      _ ≤ max (ϱ ^ (s / 2 - 1)) 1 * |Real.log ϱ| := by gcongr
  have hsub : Ioc ϱ 1 ⊆ Icc ϱ 1 := fun _ hx => ⟨hx.1.le, hx.2⟩
  have hF_meas : ∀ᶠ s' in 𝓝 s, AEStronglyMeasurable (F s') μ := by
    refine eventually_of_mem hs_nhds fun s' _ => ?_
    have hcont : ContinuousOn (F s') (Icc ϱ 1) := by
      refine (ContinuousOn.rpow_const continuousOn_id
        fun u (hu : u ∈ Icc ϱ 1) => Or.inl (lt_of_lt_of_le hϱ0 hu.1).ne').mul (by fun_prop)
    exact (hcont.mono hsub).aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (F s) μ := by
    have hcont : ContinuousOn (F s) (Icc ϱ 1) := by
      refine (ContinuousOn.rpow_const continuousOn_id
        fun u (hu : u ∈ Icc ϱ 1) => Or.inl (lt_of_lt_of_le hϱ0 hu.1).ne').mul (by fun_prop)
    exact hcont.integrableOn_of_subset_isCompact isCompact_Icc measurableSet_Ioc hsub
      measure_Ioc_lt_top.ne
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    have hcont : ContinuousOn (F' s) (Icc ϱ 1) := by
      refine ((ContinuousOn.rpow_const continuousOn_id
        fun u (hu : u ∈ Icc ϱ 1) => Or.inl (lt_of_lt_of_le hϱ0 hu.1).ne').mul
        (Real.continuousOn_log.mono
          fun u (hu : u ∈ Icc ϱ 1) => (lt_of_lt_of_le hϱ0 hu.1).ne')).mul (by fun_prop)
    exact (hcont.mono hsub).aestronglyMeasurable measurableSet_Ioc
  have hbound_int : Integrable (fun _ : ℝ => C) μ :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff
  have heq_nhds :
      (fun s' => (1 / kappa ^ s') *
        (Real.upperIncompleteGamma s' (kappa * ϱ) - Real.upperIncompleteGamma s' kappa)) =ᶠ[𝓝 s]
      (fun s' => ∫ u, F s' u ∂μ) := by
    filter_upwards [hs_nhds] with s' hs'
    have hs'_pos : 0 < s' := by linarith [hs'.1]
    rw [← integral_rpow_mul_exp_neg_eq_upperIncompleteGamma hs'_pos hkappa hϱ0.le hϱ1.le,
      intervalIntegral.integral_of_le hϱ1.le]
  rw [← intervalIntegral.integral_of_le hϱ1.le] at hderiv_int
  exact hderiv_int.congr_of_eventuallyEq heq_nhds

/-- Gompertz RHS integral and speed lower bound (`c_Gompertz`, `main.tex:391-396`):
for `D(u) = u^m` (`m ≥ 0`), `f(u) = -u log u`, and `φ(u) = exp(-κ (u - ϱ))` (`0 < ϱ < 1`, `κ > 0`),
`∫_ϱ^1 (-u log u) u^m φ(u) du = e^{κ ϱ} (∂/∂m) [κ^{-(m+2)} (Γ(m+2, κ) - Γ(m+2, κϱ))]`,
yielding
`c² ≥ (κ² e^{κ ϱ} / (1 - (1/2) e^{-κ(1 - ϱ)})) (∂/∂m) [κ^{-(m+2)} (Γ(m+2, κ) - Γ(m+2, κϱ))]`. -/
theorem porousFisher_gompertz_speed_bound
    {m kappa ϱ c : ℝ}
    (hm : 0 ≤ m) (hkappa : 0 < kappa) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ < 1)
    (hvar : (c ^ 2 / 2) *
      (expTestFn kappa ϱ ϱ / kappa ^ 2 +
        ∫ u in ϱ..1, expTestFn kappa ϱ u ^ 2 / expTestFnWeight kappa ϱ u) ≥
      ∫ u in ϱ..1, (-u * Real.log u) * u ^ m * expTestFn kappa ϱ u) :
    (∫ u in ϱ..1, (-u * Real.log u) * u ^ m * expTestFn kappa ϱ u) =
      Real.exp (kappa * ϱ) *
        deriv (fun m' => (1 / kappa ^ (m' + 2)) *
          (Real.upperIncompleteGamma (m' + 2) kappa -
            Real.upperIncompleteGamma (m' + 2) (kappa * ϱ))) m ∧
    c ^ 2 ≥
      (kappa ^ 2 * Real.exp (kappa * ϱ) / (1 - (1 / 2) * Real.exp (-kappa * (1 - ϱ)))) *
        deriv (fun m' => (1 / kappa ^ (m' + 2)) *
          (Real.upperIncompleteGamma (m' + 2) kappa -
            Real.upperIncompleteGamma (m' + 2) (kappa * ϱ))) m := by
  have hm2 : 0 < m + 2 := by linarith
  have hderiv_s := hasDerivAt_upperIncompleteGamma_diff hm2 hkappa hϱ0 hϱ1
  have hshift : HasDerivAt (fun m' : ℝ => m' + 2) 1 m := (hasDerivAt_id m).add_const 2
  have hderiv_m := hderiv_s.comp m hshift
  simp only [mul_one] at hderiv_m
  have hneg_fn :
      (fun m' => (1 / kappa ^ (m' + 2)) *
        (Real.upperIncompleteGamma (m' + 2) kappa -
          Real.upperIncompleteGamma (m' + 2) (kappa * ϱ))) =
      (fun m' => -((1 / kappa ^ (m' + 2)) *
        (Real.upperIncompleteGamma (m' + 2) (kappa * ϱ) -
          Real.upperIncompleteGamma (m' + 2) kappa))) := by
    ext m'; ring
  have hderiv_neg :
      deriv (fun m' => (1 / kappa ^ (m' + 2)) *
        (Real.upperIncompleteGamma (m' + 2) kappa -
          Real.upperIncompleteGamma (m' + 2) (kappa * ϱ))) m =
      -(∫ u in ϱ..1, u ^ (m + 2 - 1) * Real.log u * Real.exp (-kappa * u)) := by
    rw [hneg_fn]
    exact hderiv_m.neg.deriv
  have hrhs_eq :
      (∫ u in ϱ..1, (-u * Real.log u) * u ^ m * expTestFn kappa ϱ u) =
        Real.exp (kappa * ϱ) *
          deriv (fun m' => (1 / kappa ^ (m' + 2)) *
            (Real.upperIncompleteGamma (m' + 2) kappa -
              Real.upperIncompleteGamma (m' + 2) (kappa * ϱ))) m := by
    rw [hderiv_neg,
      show Real.exp (kappa * ϱ) *
          -(∫ u in ϱ..1, u ^ (m + 2 - 1) * Real.log u * Real.exp (-kappa * u)) =
        (-Real.exp (kappa * ϱ)) *
          ∫ u in ϱ..1, u ^ (m + 2 - 1) * Real.log u * Real.exp (-kappa * u) by ring,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hϱ1.le] at hu
    have hupos : 0 < u := lt_of_lt_of_le hϱ0 hu.1
    unfold expTestFn
    have hsplit_exp :
        Real.exp (-kappa * (u - ϱ)) = Real.exp (kappa * ϱ) * Real.exp (-kappa * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow : u * u ^ m = u ^ (m + 2 - 1) := by
      calc
        u * u ^ m = u ^ (1 : ℝ) * u ^ m := by rw [Real.rpow_one]
        _ = u ^ (1 + m) := (Real.rpow_add hupos 1 m).symm
        _ = u ^ (m + 2 - 1) := by congr 1; ring
    rw [hsplit_exp]
    calc
      (-u * Real.log u) * u ^ m * (Real.exp (kappa * ϱ) * Real.exp (-kappa * u))
          = (-Real.exp (kappa * ϱ)) * ((u * u ^ m) * Real.log u * Real.exp (-kappa * u)) := by
            ring
      _ = (-Real.exp (kappa * ϱ)) * (u ^ (m + 2 - 1) * Real.log u * Real.exp (-kappa * u)) := by
            rw [hpow]
  refine ⟨hrhs_eq, ?_⟩
  obtain ⟨hφ0, _, _, hnorm⟩ := exp_test_function_norm hkappa hϱ1.le
  rw [hφ0, hnorm, hrhs_eq] at hvar
  have hden_pos : 0 < 1 - (1 / 2) * Real.exp (-kappa * (1 - ϱ)) := by
    have hexp_lt : Real.exp (-kappa * (1 - ϱ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hlhs_eq :
      (c ^ 2 / 2) * (1 / kappa ^ 2 + (1 / kappa ^ 2) * (1 - Real.exp (-kappa * (1 - ϱ)))) =
        (c ^ 2 / kappa ^ 2) * (1 - (1 / 2) * Real.exp (-kappa * (1 - ϱ))) := by
    ring
  rw [hlhs_eq] at hvar
  rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_left hvar (sq_nonneg kappa)
  have hcancel : kappa ^ 2 * (c ^ 2 / kappa ^ 2 * (1 - 1 / 2 * Real.exp (-kappa * (1 - ϱ)))) =
      c ^ 2 * (1 - 1 / 2 * Real.exp (-kappa * (1 - ϱ))) := by
    field_simp [hkappa.ne']
  rw [hcancel] at hmul
  linarith

/-- Corrected leading-order `O(κ²)` small-`κ` coefficient in the Gompertz speed bound
(`main.tex:400`, repairing the exponent typo `ϱ^{m+1}` to `ϱ^{m+2}`):
`2 ∫_ϱ^1 (-u^{m+1} log u) du = (2 / (m + 2)²) [1 - ϱ^{m+2} + (m + 2) ϱ^{m+2} log ϱ]`
for `0 < ϱ < 1` and `m ≥ 0`. -/
theorem porousFisher_gompertz_small_kappa_coeff
    {m ϱ : ℝ} (hm : 0 ≤ m) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ < 1) :
    2 * (∫ u in ϱ..1, -u ^ (m + 1) * Real.log u) =
      (2 / (m + 2) ^ 2) * (1 - ϱ ^ (m + 2) + (m + 2) * ϱ ^ (m + 2) * Real.log ϱ) := by
  have hm2 : 0 < m + 2 := by linarith
  let F : ℝ → ℝ := fun u => -(u ^ (m + 2) / (m + 2)) * Real.log u + u ^ (m + 2) / (m + 2) ^ 2
  have hcont : ContinuousOn F (Icc ϱ 1) := by
    refine ((ContinuousOn.rpow_const continuousOn_id
        fun u (hu : u ∈ Icc ϱ 1) => Or.inl (lt_of_lt_of_le hϱ0 hu.1).ne').div_const _ |>.neg.mul
      (Real.continuousOn_log.mono
        fun u (hu : u ∈ Icc ϱ 1) => (lt_of_lt_of_le hϱ0 hu.1).ne')).add
      ((ContinuousOn.rpow_const continuousOn_id
        fun u (hu : u ∈ Icc ϱ 1) => Or.inl (lt_of_lt_of_le hϱ0 hu.1).ne').div_const _)
  have hderiv : ∀ u ∈ Ioo ϱ 1, HasDerivAt F (-u ^ (m + 1) * Real.log u) u := by
    intro u hu
    have hupos : 0 < u := lt_of_lt_of_le hϱ0 hu.1.le
    have hp : HasDerivAt (fun x : ℝ => x ^ (m + 2)) ((m + 2) * u ^ (m + 1)) u := by
      convert Real.hasDerivAt_rpow_const (p := m + 2) (Or.inl hupos.ne') using 2
      congr 1; ring
    have hlog : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hupos.ne'
    have h1 := ((hp.div_const (m + 2)).neg.mul hlog).add (hp.div_const ((m + 2) ^ 2))
    refine h1.congr_deriv ?_
    simp only [Pi.neg_apply]
    have hpow_split : u ^ (m + 2) = u ^ (m + 1) * u := by
      calc
        u ^ (m + 2) = u ^ ((m + 1) + 1) := by congr 1; ring
        _ = u ^ (m + 1) * u ^ (1 : ℝ) := Real.rpow_add hupos (m + 1) 1
        _ = u ^ (m + 1) * u := by rw [Real.rpow_one]
    rw [hpow_split]
    field_simp [hm2.ne', hupos.ne']
    ring
  have hint : IntervalIntegrable (fun u => -u ^ (m + 1) * Real.log u) volume ϱ 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hϱ1.le]
    exact ((ContinuousOn.rpow_const continuousOn_id
        fun u (hu : u ∈ Icc ϱ 1) => Or.inl (lt_of_lt_of_le hϱ0 hu.1).ne').neg.mul
      (Real.continuousOn_log.mono
        fun u (hu : u ∈ Icc ϱ 1) => (lt_of_lt_of_le hϱ0 hu.1).ne'))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hϱ1.le hcont hderiv hint
  rw [hftc]
  dsimp [F]
  rw [Real.log_one, Real.one_rpow]
  field_simp [hm2.ne']
  ring

end Papers.arxiv_2609_09043
