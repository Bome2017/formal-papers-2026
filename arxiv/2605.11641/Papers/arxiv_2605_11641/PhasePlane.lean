module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "The Newton's problem
   assuming non-constant density of the fluid", arXiv:2605.11641,
   https://arxiv.org/abs/2605.11641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2605_11641.RadialExistence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Arc-Length System and Autonomous Phase-Plane Analysis

This module formalizes the unit-speed arc-length system `\eqref{p1}` and the autonomous planar
phase-plane system `\eqref{sys}` from Section 2 of Rafael López, *"The Newton's problem assuming
non-constant density of the fluid"* (`arXiv:2605.11641`), in Lean with standard axioms.

Reparametrizing a radial generating curve `(r, u(r))` by unit-speed coordinates
`γ(s) = (x(s), y(s))` with tangent angle `θ(s)` (`x' = cos θ`, `y' = sin θ`) converts the radial
Euler–Lagrange equation `\eqref{ur2}` / `\eqref{ur3}` into the three-component ODE system
`\eqref{p1}` and its planar `(x, θ)` projection `\eqref{sys}`.

## Main declarations

* `Papers.«arxiv-2605.11641».phaseCurvatureRate`, `Papers.«arxiv-2605.11641».IsArcLengthSolOn`:
  the curvature rate of `\eqref{p1}`, unit-speed identity, planar signed curvature identity
  `x' y'' - y' x'' = θ'`, and algebraic/differential equivalence with `IsRadialODESolOn`.
* `Papers.«arxiv-2605.11641».phasePlaneDomain`,
  `Papers.«arxiv-2605.11641».phasePlaneFundamentalStrip`,
  `Papers.«arxiv-2605.11641».phasePlaneVec`, `Papers.«arxiv-2605.11641».IsPhasePlaneSolOn`:
  the smooth domain of `\eqref{sys}`, `2π`-periodicity, local orbit existence and uniqueness,
  equilibrium lines `θ = π / 2 + k π` with limiting slope `-1 / 2`, orthogonal blowup
  `|dθ / dx| → ∞` at `θ = ±π / 6` away from `x = ±1 / √3`, and slope `+1 / 2` across `θ = 0`.

## Source correspondence

* Equations `\eqref{p1}`, `\eqref{ur2}`, `\eqref{ur3}`: `phaseCurvatureRate`, `IsArcLengthSolOn`,
  `phaseCurvatureRate_eq_cos_cube_mul_ur3`, `isArcLengthSolOn_of_isRadialODESolOn`,
  `isRadialODESolOn_of_isArcLengthSolOn`.
* Equation `\eqref{sys}` and phase plane `Θ`: `phasePlaneDomain`, `phasePlaneFundamentalStrip`,
  `phasePlaneVec`, `IsPhasePlaneSolOn`, `exists_local_isPhasePlaneSolOn_Icc`,
  `isPhasePlaneSolOn_eqOn_Ioo`, `isPhasePlaneSolOn_shift_eqOn_Ioo`,
  `phasePlaneVec_eq_zero_iff_exists_int`, `tendsto_phasePlaneSlope_pi_div_two_add_int_mul_pi`,
  `tendsto_abs_phasePlaneSlope_pi_div_six`, `tendsto_abs_phasePlaneSlope_neg_pi_div_six`,
  `phasePlaneVec_zero_angle`.

## Formalization notes

* **Singular locus inside `Θ`**: The strip `θ ∈ (π / 6, π + π / 6)` in `\eqref{sys}` must exclude
  `x = 0` and the singular line `θ = 5 π / 6` (`five_pi_div_six_notMem_phasePlaneDomain`).
-/

@[expose] public section

noncomputable section

open scoped ContDiff Topology NNReal ENNReal
open Filter MeasureTheory Set Metric

namespace Papers.arxiv_2605_11641

/-! ### Section 1: Arc-Length System and Curvature Equivalence -/

/-- The curvature rate `cos θ · (x (2 - cos(2θ)) - sin(2θ)) / (2 x (2 cos(2θ) - 1))` governing
`θ'(s)` in the unit-speed arc-length and phase-plane systems. -/
def phaseCurvatureRate (x θ : ℝ) : ℝ :=
  Real.cos θ * (x * (2 - Real.cos (2 * θ)) - Real.sin (2 * θ)) /
    (2 * x * (2 * Real.cos (2 * θ) - 1))

theorem phaseCurvatureRate_def (x θ : ℝ) :
    phaseCurvatureRate x θ = Real.cos θ * (x * (2 - Real.cos (2 * θ)) - Real.sin (2 * θ)) /
      (2 * x * (2 * Real.cos (2 * θ) - 1)) := rfl

@[simp, grind =]
theorem phaseCurvatureRate_apply (x θ : ℝ) :
    phaseCurvatureRate x θ = Real.cos θ * (x * (2 - Real.cos (2 * θ)) - Real.sin (2 * θ)) /
      (2 * x * (2 * Real.cos (2 * θ) - 1)) := rfl

theorem phaseCurvatureRate_neg (x θ : ℝ) :
    phaseCurvatureRate (-x) (-θ) = phaseCurvatureRate x θ := by
  rw [phaseCurvatureRate_def, phaseCurvatureRate_def, Real.cos_neg, mul_neg, Real.cos_neg,
    Real.sin_neg,
    show -x * (2 - Real.cos (2 * θ)) - -Real.sin (2 * θ) =
      -(x * (2 - Real.cos (2 * θ)) - Real.sin (2 * θ)) by ring,
    show 2 * -x * (2 * Real.cos (2 * θ) - 1) = -(2 * x * (2 * Real.cos (2 * θ) - 1)) by ring,
    mul_neg, neg_div_neg_eq]

theorem phaseCurvatureRate_add_int_mul_two_pi (x θ : ℝ) (k : ℤ) :
    phaseCurvatureRate x (θ + k * (2 * Real.pi)) = phaseCurvatureRate x θ := by
  have h2 : 2 * (θ + k * (2 * Real.pi)) = 2 * θ + (2 * k : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [phaseCurvatureRate_def, phaseCurvatureRate_def, Real.cos_add_int_mul_two_pi, h2,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem phaseCurvatureRate_add_two_pi (x θ : ℝ) :
    phaseCurvatureRate x (θ + 2 * Real.pi) = phaseCurvatureRate x θ := by
  simpa using phaseCurvatureRate_add_int_mul_two_pi x θ 1

theorem phaseCurvatureRate_zero_right {x : ℝ} (hx : x ≠ 0) : phaseCurvatureRate x 0 = 1 / 2 := by
  rw [phaseCurvatureRate_def, mul_zero, Real.cos_zero, Real.sin_zero]; field_simp [hx]; ring

private lemma one_add_tan_sq_eq_inv_cos_sq {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    1 + Real.tan θ ^ 2 = 1 / Real.cos θ ^ 2 := by
  rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]; linear_combination Real.sin_sq_add_cos_sq θ

private lemma cos_two_mul_eq_tan {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    Real.cos (2 * θ) = (1 - Real.tan θ ^ 2) / (1 + Real.tan θ ^ 2) := by
  rw [one_add_tan_sq_eq_inv_cos_sq hcos, Real.cos_two_mul, Real.tan_eq_sin_div_cos]
  field_simp [hcos]; linear_combination Real.sin_sq_add_cos_sq θ

private lemma sin_two_mul_eq_tan {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    Real.sin (2 * θ) = 2 * Real.tan θ / (1 + Real.tan θ ^ 2) := by
  rw [one_add_tan_sq_eq_inv_cos_sq hcos, Real.sin_two_mul, Real.tan_eq_sin_div_cos]
  field_simp [hcos]

/-- Trigonometric rational identity expressing `2 cos(2θ) - 1` in terms of `tan θ`. -/
theorem two_mul_cos_two_mul_sub_one_eq_tan {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    2 * Real.cos (2 * θ) - 1 = (1 - 3 * Real.tan θ ^ 2) / (1 + Real.tan θ ^ 2) := by
  have hp : 1 + Real.tan θ ^ 2 ≠ 0 := by positivity
  rw [cos_two_mul_eq_tan hcos]; field_simp [hp]; ring

/-- Away from `cos θ = 0`, the denominator factor `2 cos(2θ) - 1` is nonzero if and only if
`3 tan² θ - 1 ≠ 0`. -/
theorem two_mul_cos_two_mul_sub_one_ne_zero_iff {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    2 * Real.cos (2 * θ) - 1 ≠ 0 ↔ 3 * Real.tan θ ^ 2 - 1 ≠ 0 := by
  rw [two_mul_cos_two_mul_sub_one_eq_tan hcos, div_ne_zero_iff]
  exact ⟨fun h h0 ↦ h.1 (by linarith), fun h ↦ ⟨fun h0 ↦ h (by linarith), by positivity⟩⟩

/-- Algebraic equivalence between `phaseCurvatureRate` and `(cos θ)³` times the isolated radial
second-derivative expression when `p = tan θ`. -/
theorem phaseCurvatureRate_eq_cos_cube_mul_ur3 {x θ : ℝ}
    (hx : x ≠ 0) (hcos : Real.cos θ ≠ 0) (hcrit : 3 * Real.tan θ ^ 2 - 1 ≠ 0) :
    phaseCurvatureRate x θ =
      Real.cos θ ^ 3 *
        (-(1 + 4 * Real.tan θ ^ 2 + 3 * Real.tan θ ^ 4) / (2 * (3 * Real.tan θ ^ 2 - 1)) +
          Real.tan θ * (1 + Real.tan θ ^ 2) / (x * (3 * Real.tan θ ^ 2 - 1))) := by
  set p := Real.tan θ
  have hp1 : 1 + p ^ 2 ≠ 0 := by positivity
  have hc3 : Real.cos θ ^ 3 = Real.cos θ / (1 + p ^ 2) := by
    have h1 : 1 + p ^ 2 = 1 / Real.cos θ ^ 2 := one_add_tan_sq_eq_inv_cos_sq hcos
    rw [h1]; field_simp [hcos]
  rw [phaseCurvatureRate_def, two_mul_cos_two_mul_sub_one_eq_tan hcos, cos_two_mul_eq_tan hcos,
    sin_two_mul_eq_tan hcos, hc3]
  change Real.cos θ * (x * (2 - (1 - p ^ 2) / (1 + p ^ 2)) - 2 * p / (1 + p ^ 2)) /
      (2 * x * ((1 - 3 * p ^ 2) / (1 + p ^ 2))) =
    (Real.cos θ / (1 + p ^ 2)) * (-(1 + 4 * p ^ 2 + 3 * p ^ 4) / (2 * (3 * p ^ 2 - 1)) +
      p * (1 + p ^ 2) / (x * (3 * p ^ 2 - 1)))
  have hcrit' : 3 * p ^ 2 - 1 ≠ 0 := hcrit
  rw [show 1 - 3 * p ^ 2 = -(3 * p ^ 2 - 1) by ring]; field_simp [hx, hp1, hcrit']; ring

/-- Classical `C¹` solution `(x, y, θ)` of the unit-speed arc-length ODE system on `I ⊆ ℝ`. -/
def IsArcLengthSolOn (I : Set ℝ) (x y θ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 x I ∧ ContDiffOn ℝ 1 y I ∧ ContDiffOn ℝ 1 θ I ∧
    ∀ s ∈ I, x s ≠ 0 ∧ 2 * Real.cos (2 * θ s) - 1 ≠ 0 ∧
      derivWithin x I s = Real.cos (θ s) ∧ derivWithin y I s = Real.sin (θ s) ∧
      derivWithin θ I s = phaseCurvatureRate (x s) (θ s)

theorem isArcLengthSolOn_def (I : Set ℝ) (x y θ : ℝ → ℝ) :
    IsArcLengthSolOn I x y θ ↔ ContDiffOn ℝ 1 x I ∧ ContDiffOn ℝ 1 y I ∧ ContDiffOn ℝ 1 θ I ∧
      ∀ s ∈ I, x s ≠ 0 ∧ 2 * Real.cos (2 * θ s) - 1 ≠ 0 ∧
        derivWithin x I s = Real.cos (θ s) ∧ derivWithin y I s = Real.sin (θ s) ∧
        derivWithin θ I s = phaseCurvatureRate (x s) (θ s) := Iff.rfl

@[simp, grind =]
theorem isArcLengthSolOn_iff {I : Set ℝ} {x y θ : ℝ → ℝ} :
    IsArcLengthSolOn I x y θ ↔ ContDiffOn ℝ 1 x I ∧ ContDiffOn ℝ 1 y I ∧ ContDiffOn ℝ 1 θ I ∧
      ∀ s ∈ I, x s ≠ 0 ∧ 2 * Real.cos (2 * θ s) - 1 ≠ 0 ∧
        derivWithin x I s = Real.cos (θ s) ∧ derivWithin y I s = Real.sin (θ s) ∧
        derivWithin θ I s = phaseCurvatureRate (x s) (θ s) := Iff.rfl

/-- Every solution of the arc-length system has unit speed `(x')² + (y')² = 1` on `I`. -/
theorem IsArcLengthSolOn.unit_speed {I : Set ℝ} {x y θ : ℝ → ℝ}
    (h : IsArcLengthSolOn I x y θ) {s : ℝ} (hs : s ∈ I) :
    derivWithin x I s ^ 2 + derivWithin y I s ^ 2 = 1 := by
  obtain ⟨_, _, hx', hy', _⟩ := h.2.2.2 s hs
  rw [hx', hy', Real.cos_sq_add_sin_sq]

/-- On an open domain `I`, the planar signed curvature `x'(s) y''(s) - y'(s) x''(s)` of any
arc-length solution equals `θ'(s)`. -/
theorem IsArcLengthSolOn.signed_curvature_eq_deriv_theta {I : Set ℝ} {x y θ : ℝ → ℝ}
    (hI : IsOpen I) (h : IsArcLengthSolOn I x y θ) {s : ℝ} (hs : s ∈ I) :
    deriv x s * deriv (deriv y) s - deriv y s * deriv (deriv x) s = deriv θ s := by
  obtain ⟨_, _, hθ_c1, hpt⟩ := h
  have hθ_diff : DifferentiableAt ℝ θ s :=
    (hθ_c1.differentiableOn one_ne_zero s hs).differentiableAt (hI.mem_nhds hs)
  have hx_eq : deriv x =ᶠ[𝓝 s] fun t ↦ Real.cos (θ t) := by
    filter_upwards [hI.mem_nhds hs] with t ht
    rw [← derivWithin_of_isOpen hI ht, (hpt t ht).2.2.1]
  have hy_eq : deriv y =ᶠ[𝓝 s] fun t ↦ Real.sin (θ t) := by
    filter_upwards [hI.mem_nhds hs] with t ht
    rw [← derivWithin_of_isOpen hI ht, (hpt t ht).2.2.2.1]
  have hddx : deriv (deriv x) s = -Real.sin (θ s) * deriv θ s :=
    (hx_eq.hasDerivAt_iff.2 hθ_diff.hasDerivAt.cos).deriv
  have hddy : deriv (deriv y) s = Real.cos (θ s) * deriv θ s :=
    (hy_eq.hasDerivAt_iff.2 hθ_diff.hasDerivAt.sin).deriv
  rw [hx_eq.self_of_nhds, hy_eq.self_of_nhds, hddx, hddy]
  linear_combination deriv θ s * Real.cos_sq_add_sin_sq (θ s)

/-- On an open domain `I`, the planar signed curvature `x'(s) y''(s) - y'(s) x''(s)` equals
`phaseCurvatureRate (x s) (θ s)`. -/
theorem IsArcLengthSolOn.signed_curvature_eq_phaseCurvatureRate {I : Set ℝ} {x y θ : ℝ → ℝ}
    (hI : IsOpen I) (h : IsArcLengthSolOn I x y θ) {s : ℝ} (hs : s ∈ I) :
    deriv x s * deriv (deriv y) s - deriv y s * deriv (deriv x) s =
      phaseCurvatureRate (x s) (θ s) := by
  rw [h.signed_curvature_eq_deriv_theta hI hs, ← derivWithin_of_isOpen hI hs]
  exact (h.2.2.2 s hs).2.2.2.2

/-- Pointwise bridge between `phaseCurvatureRate` and `(cos θ)³ u''(x)` for any classical radial
solution `u` satisfying `tan θ = u'(x)` away from `x = 0` and the critical slope. -/
theorem phaseCurvatureRate_eq_cos_cube_mul_iteratedDerivWithin
    {J : Set ℝ} {u : ℝ → ℝ} {x θ : ℝ}
    (hu : IsRadialODESolOn J u) (hxJ : x ∈ J) (hx0 : x ≠ 0)
    (hcos : Real.cos θ ≠ 0) (htan : Real.tan θ = derivWithin u J x)
    (hcrit : 3 * Real.tan θ ^ 2 - 1 ≠ 0) :
    phaseCurvatureRate x θ = Real.cos θ ^ 3 * iteratedDerivWithin 2 u J x := by
  rw [phaseCurvatureRate_eq_cos_cube_mul_ur3 hx0 hcos hcrit, htan,
    iteratedDerivWithin_two_eq_ur3 hu hxJ hx0 (htan ▸ hcrit)]

private lemma iteratedDerivWithin_two_open_eq {J : Set ℝ} (hJ : IsOpen J) {u : ℝ → ℝ} {r : ℝ}
    (hr : r ∈ J) : iteratedDerivWithin 2 u J r = deriv (deriv u) r := by
  have heq : derivWithin u J =ᶠ[𝓝 r] deriv u := by
    filter_upwards [hJ.mem_nhds hr] with t ht using derivWithin_of_isOpen hJ ht
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_of_isOpen hJ hr, heq.deriv_eq]

/-- Differential equivalence (forward direction): reparametrizing a graphical radial solution
`y = u(x)` on `(a, b)` (`0 < a`) by an arc-length coordinate `x(s)` satisfying
`x'(s) = 1 / √(1 + u'(x(s))²)` yields an `IsArcLengthSolOn` solution with
`y(s) = u(x(s))` and `θ(s) = arctan(u'(x(s)))`. -/
theorem isArcLengthSolOn_of_isRadialODESolOn {I : Set ℝ} {a b : ℝ} {u x : ℝ → ℝ}
    (hI : IsOpen I) (ha : 0 < a) (hu : IsRadialODESolOn (Ioo a b) u)
    (hcrit : ∀ r ∈ Ioo a b, 3 * deriv u r ^ 2 - 1 ≠ 0)
    (hx_c1 : ContDiffOn ℝ 1 x I) (hx_maps : MapsTo x I (Ioo a b))
    (hx_deriv : ∀ s ∈ I, deriv x s = 1 / Real.sqrt (1 + deriv u (x s) ^ 2)) :
    IsArcLengthSolOn I x (fun s ↦ u (x s)) (fun s ↦ Real.arctan (deriv u (x s))) := by
  have hu_c2 : ContDiffOn ℝ 2 u (Ioo a b) := (isRadialODESolOn_iff.1 hu).1
  have hdu_c1 : ContDiffOn ℝ 1 (deriv u) (Ioo a b) :=
    hu_c2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  refine ⟨hx_c1, (hu_c2.of_le (by norm_num)).comp hx_c1 hx_maps,
    (Real.contDiff_arctan.contDiffOn (s := univ)).comp (hdu_c1.comp hx_c1 hx_maps)
      (mapsTo_univ _ _), fun s hs ↦ ?_⟩
  have hxs_mem : x s ∈ Ioo a b := hx_maps hs
  have hxs_pos : 0 < x s := ha.trans hxs_mem.1
  set p := deriv u (x s); set θs := Real.arctan p
  have hcos_pos : 0 < Real.cos θs := Real.cos_arctan_pos p
  have htan : Real.tan θs = p := Real.tan_arctan p
  have hden_ne : 2 * Real.cos (2 * θs) - 1 ≠ 0 :=
    (two_mul_cos_two_mul_sub_one_ne_zero_iff hcos_pos.ne').2 (htan ▸ hcrit (x s) hxs_mem)
  have hdx_s : deriv x s = Real.cos θs := by rw [hx_deriv s hs, Real.cos_arctan]
  have hx_diff : DifferentiableAt ℝ x s :=
    (hx_c1.differentiableOn one_ne_zero s hs).differentiableAt (hI.mem_nhds hs)
  have hu_diff : DifferentiableAt ℝ u (x s) :=
    ((hu_c2.of_le (by norm_num)).differentiableOn one_ne_zero (x s) hxs_mem).differentiableAt
      (Ioo_mem_nhds hxs_mem.1 hxs_mem.2)
  have hdu_diff : DifferentiableAt ℝ (deriv u) (x s) :=
    (hdu_c1.differentiableOn one_ne_zero (x s) hxs_mem).differentiableAt
      (Ioo_mem_nhds hxs_mem.1 hxs_mem.2)
  have hdy_s : deriv (fun t ↦ u (x t)) s = Real.sin θs := by
    have hd := (hu_diff.hasDerivAt.comp s hx_diff.hasDerivAt).deriv
    change deriv (u ∘ x) s = Real.sin θs
    rw [hd, hdx_s, show deriv u (x s) = Real.tan θs from htan.symm, Real.tan_eq_sin_div_cos,
      div_mul_cancel₀ _ hcos_pos.ne']
  have hdθ_s : deriv (fun t ↦ Real.arctan (deriv u (x t))) s = phaseCurvatureRate (x s) θs := by
    have hd := ((Real.hasDerivAt_arctan p).comp s
      (hdu_diff.hasDerivAt.comp s hx_diff.hasDerivAt)).deriv
    change deriv (Real.arctan ∘ deriv u ∘ x) s = phaseCurvatureRate (x s) θs
    rw [hd, (Real.cos_sq_arctan p).symm, hdx_s]
    have hbridge := phaseCurvatureRate_eq_cos_cube_mul_iteratedDerivWithin hu hxs_mem
      hxs_pos.ne' hcos_pos.ne' (by rw [htan, derivWithin_of_isOpen isOpen_Ioo hxs_mem])
      (htan ▸ hcrit (x s) hxs_mem)
    rw [iteratedDerivWithin_two_open_eq isOpen_Ioo hxs_mem] at hbridge
    rw [hbridge]; ring
  exact ⟨hxs_pos.ne', hden_ne, by rw [derivWithin_of_isOpen hI hs, hdx_s],
    by rw [derivWithin_of_isOpen hI hs, hdy_s], by rw [derivWithin_of_isOpen hI hs, hdθ_s]⟩

/-- Differential equivalence (converse direction): if `u` is `C²` on `(a, b)` and its graph
`y(s) = u(x(s))` is traced by an `IsArcLengthSolOn` curve on an open set `I` with `cos θ > 0`
covering `(a, b)`, then `u` solves `IsRadialODESolOn (Ioo a b) u`. -/
theorem isRadialODESolOn_of_isArcLengthSolOn {I : Set ℝ} {a b : ℝ} {u x y θ : ℝ → ℝ}
    (hI : IsOpen I) (hu_c2 : ContDiffOn ℝ 2 u (Ioo a b)) (harc : IsArcLengthSolOn I x y θ)
    (hx_maps : MapsTo x I (Ioo a b)) (hx_surj : SurjOn x I (Ioo a b))
    (hcos : ∀ s ∈ I, 0 < Real.cos (θ s)) (hgraph : ∀ s ∈ I, y s = u (x s)) :
    IsRadialODESolOn (Ioo a b) u := by
  refine ⟨hu_c2, fun r hr ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := hx_surj hr
  obtain ⟨hx_c1, _, hθ_c1, hpt⟩ := harc
  obtain ⟨hxs_ne, hden_ne, hdx_w, hdy_w, hdθ_w⟩ := hpt s hs
  rw [derivWithin_of_isOpen hI hs] at hdx_w hdy_w hdθ_w
  have hcos_s : Real.cos (θ s) ≠ 0 := (hcos s hs).ne'
  have hx_diff : ∀ t ∈ I, DifferentiableAt ℝ x t := fun t ht ↦
    (hx_c1.differentiableOn one_ne_zero t ht).differentiableAt (hI.mem_nhds ht)
  have hdu_c1 : ContDiffOn ℝ 1 (deriv u) (Ioo a b) :=
    hu_c2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have htan_all : ∀ t ∈ I, deriv u (x t) = Real.tan (θ t) := fun t ht ↦ by
    have hxt := hx_maps ht
    have hu_d : DifferentiableAt ℝ u (x t) :=
      ((hu_c2.of_le (by norm_num)).differentiableOn one_ne_zero (x t) hxt).differentiableAt
        (Ioo_mem_nhds hxt.1 hxt.2)
    have hy_eq : y =ᶠ[𝓝 t] fun τ ↦ u (x τ) := by
      filter_upwards [hI.mem_nhds ht] with τ hτ using hgraph τ hτ
    have hdy_t : deriv y t = deriv u (x t) * deriv x t :=
      (hy_eq.hasDerivAt_iff.2 (hu_d.hasDerivAt.comp t (hx_diff t ht).hasDerivAt)).deriv
    rw [← derivWithin_of_isOpen hI ht, (hpt t ht).2.2.2.1,
      ← derivWithin_of_isOpen hI ht, (hpt t ht).2.2.1] at hdy_t
    rw [Real.tan_eq_sin_div_cos, hdy_t, mul_div_cancel_right₀ _ (hcos t ht).ne']
  have hdu_d : DifferentiableAt ℝ (deriv u) (x s) :=
    (hdu_c1.differentiableOn one_ne_zero (x s) hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)
  have hθ_d : DifferentiableAt ℝ θ s :=
    (hθ_c1.differentiableOn one_ne_zero s hs).differentiableAt (hI.mem_nhds hs)
  have hcomp_eq : (fun t ↦ deriv u (x t)) =ᶠ[𝓝 s] fun t ↦ Real.tan (θ t) := by
    filter_upwards [hI.mem_nhds hs] with t ht using htan_all t ht
  have hrel : deriv (deriv u) (x s) * deriv x s = (1 / Real.cos (θ s) ^ 2) * deriv θ s :=
    (hdu_d.hasDerivAt.comp s (hx_diff s hs).hasDerivAt).unique
      (hcomp_eq.hasDerivAt_iff.2 ((Real.hasDerivAt_tan hcos_s).comp s hθ_d.hasDerivAt))
  rw [hdx_w, hdθ_w] at hrel
  set p := Real.tan (θ s)
  have hcrit_s : 3 * p ^ 2 - 1 ≠ 0 := (two_mul_cos_two_mul_sub_one_ne_zero_iff hcos_s).1 hden_ne
  rw [phaseCurvatureRate_eq_cos_cube_mul_ur3 hxs_ne hcos_s hcrit_s] at hrel
  have hd2_eq : deriv (deriv u) (x s) = -(1 + 4 * p ^ 2 + 3 * p ^ 4) / (2 * (3 * p ^ 2 - 1)) +
      p * (1 + p ^ 2) / (x s * (3 * p ^ 2 - 1)) := by
    refine mul_left_cancel₀ hcos_s ?_
    calc Real.cos (θ s) * deriv (deriv u) (x s) = deriv (deriv u) (x s) * Real.cos (θ s) :=
          mul_comm _ _
      _ = (1 / Real.cos (θ s) ^ 2) * (Real.cos (θ s) ^ 3 *
            (-(1 + 4 * p ^ 2 + 3 * p ^ 4) / (2 * (3 * p ^ 2 - 1)) +
              p * (1 + p ^ 2) / (x s * (3 * p ^ 2 - 1)))) := hrel
      _ = _ := by field_simp [hcos_s]
  rw [derivWithin_of_isOpen isOpen_Ioo hr, iteratedDerivWithin_two_open_eq isOpen_Ioo hr,
    htan_all s hs, hd2_eq, radialODEResidual_def]
  change x s * (1 + 4 * p ^ 2 + 3 * p ^ 4) - 2 * p * (1 + p ^ 2) +
    2 * x s * (-(1 + 4 * p ^ 2 + 3 * p ^ 4) / (2 * (3 * p ^ 2 - 1)) +
      p * (1 + p ^ 2) / (x s * (3 * p ^ 2 - 1))) * (3 * p ^ 2 - 1) = 0
  have h1 := mul_div_cancel₀ (-(1 + 4 * p ^ 2 + 3 * p ^ 4)) (mul_ne_zero two_ne_zero hcrit_s)
  have h2 := mul_div_cancel₀ (p * (1 + p ^ 2)) (mul_ne_zero hxs_ne hcrit_s)
  linear_combination x s * h1 + 2 * h2

/-! ### Section 2: Autonomous Phase-Plane System on `Θ` and Geometric Properties -/

/-- The maximal nonsingular open domain `{(x, θ) ∈ ℝ × ℝ | x ≠ 0 ∧ 2 cos(2θ) - 1 ≠ 0}` of the
autonomous phase-plane system. -/
def phasePlaneDomain : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≠ 0 ∧ 2 * Real.cos (2 * p.2) - 1 ≠ 0}

theorem phasePlaneDomain_def :
    phasePlaneDomain = {p : ℝ × ℝ | p.1 ≠ 0 ∧ 2 * Real.cos (2 * p.2) - 1 ≠ 0} := rfl

@[simp, grind =]
theorem mem_phasePlaneDomain {p : ℝ × ℝ} :
    p ∈ phasePlaneDomain ↔ p.1 ≠ 0 ∧ 2 * Real.cos (2 * p.2) - 1 ≠ 0 := Iff.rfl

theorem isOpen_phasePlaneDomain : IsOpen phasePlaneDomain :=
  (isOpen_ne.preimage continuous_fst).inter <| isOpen_ne.preimage <|
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_snd))).sub
      continuous_const

/-- The nonsingular part of the angular strip `θ ∈ (-π / 6, π / 6) ∪ (π / 6, π + π / 6)`,
intersected with `phasePlaneDomain` (`x ≠ 0` and `2 cos(2θ) - 1 ≠ 0`, excluding `θ = 5π / 6`). -/
def phasePlaneFundamentalStrip : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p ∈ phasePlaneDomain ∧
    (p.2 ∈ Ioo (-Real.pi / 6) (Real.pi / 6) ∨ p.2 ∈ Ioo (Real.pi / 6) (Real.pi + Real.pi / 6))}

theorem phasePlaneFundamentalStrip_def :
    phasePlaneFundamentalStrip = {p : ℝ × ℝ | p ∈ phasePlaneDomain ∧
      (p.2 ∈ Ioo (-Real.pi / 6) (Real.pi / 6) ∨
        p.2 ∈ Ioo (Real.pi / 6) (Real.pi + Real.pi / 6))} := rfl

@[simp, grind =]
theorem mem_phasePlaneFundamentalStrip {p : ℝ × ℝ} :
    p ∈ phasePlaneFundamentalStrip ↔ p ∈ phasePlaneDomain ∧
      (p.2 ∈ Ioo (-Real.pi / 6) (Real.pi / 6) ∨
        p.2 ∈ Ioo (Real.pi / 6) (Real.pi + Real.pi / 6)) := Iff.rfl

/-- Inside `(π / 6, π + π / 6)`, the line `θ = 5π / 6` is singular (`2 cos(2θ) - 1 = 0`). -/
theorem five_pi_div_six_notMem_phasePlaneDomain (x : ℝ) :
    (x, 5 * Real.pi / 6) ∉ phasePlaneDomain := by
  rintro ⟨_, hden⟩; apply hden
  rw [show (2 : ℝ) * (5 * Real.pi / 6) = 2 * Real.pi - Real.pi / 3 by ring,
    Real.cos_two_pi_sub, Real.cos_pi_div_three]; norm_num

theorem mem_phasePlaneDomain_add_int_mul_two_pi (x θ : ℝ) (k : ℤ) :
    (x, θ + k * (2 * Real.pi)) ∈ phasePlaneDomain ↔ (x, θ) ∈ phasePlaneDomain := by
  have h2 : 2 * (θ + k * (2 * Real.pi)) = 2 * θ + (2 * k : ℤ) * (2 * Real.pi) := by push_cast; ring
  simp only [mem_phasePlaneDomain, h2, Real.cos_add_int_mul_two_pi]

/-- Autonomous planar vector field `(cos θ, phaseCurvatureRate x θ)` of the phase-plane system. -/
def phasePlaneVec (p : ℝ × ℝ) : ℝ × ℝ := (Real.cos p.2, phaseCurvatureRate p.1 p.2)

theorem phasePlaneVec_def (p : ℝ × ℝ) :
    phasePlaneVec p = (Real.cos p.2, phaseCurvatureRate p.1 p.2) := rfl

@[simp, grind =] theorem phasePlaneVec_fst (p : ℝ × ℝ) : (phasePlaneVec p).1 = Real.cos p.2 := rfl
@[simp, grind =] theorem phasePlaneVec_snd (p : ℝ × ℝ) :
    (phasePlaneVec p).2 = phaseCurvatureRate p.1 p.2 := rfl

theorem phasePlaneVec_add_int_mul_two_pi (x θ : ℝ) (k : ℤ) :
    phasePlaneVec (x, θ + k * (2 * Real.pi)) = phasePlaneVec (x, θ) := by
  ext; · simp [Real.cos_add_int_mul_two_pi]
  · exact phaseCurvatureRate_add_int_mul_two_pi x θ k

theorem phasePlaneVec_add_two_pi (x θ : ℝ) :
    phasePlaneVec (x, θ + 2 * Real.pi) = phasePlaneVec (x, θ) := by
  simpa using phasePlaneVec_add_int_mul_two_pi x θ 1

/-- Smoothness (`C^∞`) of `phasePlaneVec` on `phasePlaneDomain`. -/
theorem contDiffOn_phasePlaneVec : ContDiffOn ℝ (⊤ : ℕ∞) phasePlaneVec phasePlaneDomain := by
  refine ContDiffOn.prodMk (Real.contDiff_cos.comp contDiff_snd).contDiffOn ?_
  refine ContDiffOn.div ?_ ?_ (fun p hp ↦ mul_ne_zero (mul_ne_zero two_ne_zero hp.1) hp.2)
  · exact (Real.contDiff_cos.comp contDiff_snd).contDiffOn.mul
      ((contDiff_fst.contDiffOn.mul (contDiffOn_const.sub
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).contDiffOn)).sub
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).contDiffOn)
  · exact (contDiffOn_const.mul contDiff_fst.contDiffOn).mul
      ((contDiffOn_const.mul
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).contDiffOn).sub
        contDiffOn_const)

/-- A classical `C¹` trajectory `α : ℝ → ℝ × ℝ` of the autonomous phase-plane system on `I ⊆ ℝ`. -/
def IsPhasePlaneSolOn (I : Set ℝ) (α : ℝ → ℝ × ℝ) : Prop :=
  ContDiffOn ℝ 1 α I ∧ ∀ s ∈ I, α s ∈ phasePlaneDomain ∧ derivWithin α I s = phasePlaneVec (α s)

theorem isPhasePlaneSolOn_def (I : Set ℝ) (α : ℝ → ℝ × ℝ) :
    IsPhasePlaneSolOn I α ↔ ContDiffOn ℝ 1 α I ∧
      ∀ s ∈ I, α s ∈ phasePlaneDomain ∧ derivWithin α I s = phasePlaneVec (α s) := Iff.rfl

@[simp, grind =]
theorem isPhasePlaneSolOn_iff {I : Set ℝ} {α : ℝ → ℝ × ℝ} :
    IsPhasePlaneSolOn I α ↔ ContDiffOn ℝ 1 α I ∧
      ∀ s ∈ I, α s ∈ phasePlaneDomain ∧ derivWithin α I s = phasePlaneVec (α s) := Iff.rfl

/-- Projecting any `IsArcLengthSolOn` solution `(x, y, θ)` to `(x, θ)` on a `UniqueDiffOn` set `I`
yields a phase-plane trajectory `IsPhasePlaneSolOn I (fun s ↦ (x s, θ s))`. -/
theorem IsArcLengthSolOn.isPhasePlaneSolOn {I : Set ℝ} {x y θ : ℝ → ℝ}
    (hI : UniqueDiffOn ℝ I) (h : IsArcLengthSolOn I x y θ) :
    IsPhasePlaneSolOn I (fun s ↦ (x s, θ s)) := by
  obtain ⟨hx_c1, _, hθ_c1, hpt⟩ := h
  refine ⟨hx_c1.prodMk hθ_c1, fun s hs ↦ ?_⟩
  obtain ⟨hxs, hden, hdx, _, hdθ⟩ := hpt s hs
  exact ⟨⟨hxs, hden⟩, ((hdx ▸ (hx_c1.differentiableOn one_ne_zero s hs).hasDerivWithinAt).prodMk
    (hdθ ▸ (hθ_c1.differentiableOn one_ne_zero s hs).hasDerivWithinAt)).derivWithin (hI s hs)⟩

/-- Recovering `y(s) = y₀ + ∫_{s₀}^s sin(θ(t)) dt` from a phase-plane trajectory `α` on `[a, b]`
(`a < b`, `s₀ ∈ [a, b]`) reconstructs a full `IsArcLengthSolOn` solution. -/
theorem IsPhasePlaneSolOn.isArcLengthSolOn_integral {a b s₀ : ℝ} {α : ℝ → ℝ × ℝ}
    (hab : a < b) (hs₀ : s₀ ∈ Icc a b) (hα : IsPhasePlaneSolOn (Icc a b) α) (y₀ : ℝ) :
    IsArcLengthSolOn (Icc a b) (fun s ↦ (α s).1)
      (fun s ↦ y₀ + ∫ t in s₀..s, Real.sin (α t).2) (fun s ↦ (α s).2) := by
  have huI : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨hα_c1, hpt⟩ := hα
  have hx_c1 : ContDiffOn ℝ 1 (fun s ↦ (α s).1) (Icc a b) := contDiff_fst.comp_contDiffOn hα_c1
  have hθ_c1 : ContDiffOn ℝ 1 (fun s ↦ (α s).2) (Icc a b) := contDiff_snd.comp_contDiffOn hα_c1
  let g : ℝ → ℝ := fun t ↦ Real.sin (α (projIcc a b hab.le t)).2
  have hg_cont : Continuous g := Real.continuous_sin.comp <| continuous_snd.comp <|
    hα_c1.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t ↦ (projIcc a b hab.le t).2
  have hy_eq : EqOn (fun τ ↦ y₀ + ∫ t in s₀..τ, g t)
      (fun τ ↦ y₀ + ∫ t in s₀..τ, Real.sin (α t).2) (Icc a b) := fun τ hτ ↦ by
    dsimp only; congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hp : (projIcc a b hab.le t : ℝ) = t :=
      congr_arg Subtype.val (projIcc_of_mem hab.le (uIcc_subset_Icc hs₀ hτ ht))
    simp only [g, hp]
  have hy_hasDeriv : ∀ s ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ y₀ + ∫ t in s₀..τ, Real.sin (α t).2)
        (Real.sin (α s).2) (Icc a b) s := fun s hs ↦ by
    have hd := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable s₀ s)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    have hd_glob := ((hasDerivAt_const s y₀).fun_add hd).congr_deriv (zero_add _)
    have hp : (projIcc a b hab.le s : ℝ) = s := congr_arg Subtype.val (projIcc_of_mem hab.le hs)
    have hgs : g s = Real.sin (α s).2 := by simp only [g, hp]
    exact hgs ▸ hd_glob.hasDerivWithinAt.congr hy_eq.symm (hy_eq hs).symm
  have hy_c1 : ContDiffOn ℝ 1 (fun s ↦ y₀ + ∫ t in s₀..s, Real.sin (α t).2) (Icc a b) := by
    rw [contDiffOn_one_iff_derivWithin huI]
    exact ⟨fun s hs ↦ (hy_hasDeriv s hs).differentiableWithinAt,
      (Real.continuous_sin.comp_continuousOn hθ_c1.continuousOn).congr
        fun s hs ↦ (hy_hasDeriv s hs).derivWithin (huI s hs)⟩
  refine ⟨hx_c1, hy_c1, hθ_c1, fun s hs ↦ ?_⟩
  obtain ⟨hmem, hdα⟩ := hpt s hs
  have hd_pair : HasDerivWithinAt α (phasePlaneVec (α s)) (Icc a b) s :=
    hdα ▸ (hα_c1.differentiableOn one_ne_zero s hs).hasDerivWithinAt
  exact ⟨hmem.1, hmem.2,
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hd_pair).derivWithin
      (huI s hs),
    (hy_hasDeriv s hs).derivWithin (huI s hs),
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hd_pair).derivWithin
      (huI s hs)⟩

/-- Local existence of a `C¹` trajectory of `phasePlaneVec` through every initial state
`p₀ ∈ phasePlaneDomain` at any initial arc-length parameter `s₀`. -/
theorem exists_local_isPhasePlaneSolOn_Icc {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ phasePlaneDomain) (s₀ : ℝ) :
    ∃ ε > 0, ∃ α : ℝ → ℝ × ℝ,
      IsPhasePlaneSolOn (Icc (s₀ - ε) (s₀ + ε)) α ∧ α s₀ = p₀ := by
  have hcd : ContDiffAt ℝ 1 phasePlaneVec p₀ :=
    (contDiffOn_phasePlaneVec.of_le (by norm_num)).contDiffAt
      (isOpen_phasePlaneDomain.mem_nhds hp₀)
  obtain ⟨α, hα0, ε₀, hε₀, hα_deriv⟩ :=
    hcd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ s₀
  have hα_cont : ContinuousAt α s₀ := (hα_deriv s₀ ⟨by linarith, by linarith⟩).continuousAt
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.1 <|
    hα_cont.preimage_mem_nhds (isOpen_phasePlaneDomain.mem_nhds (hα0.symm ▸ hp₀))
  set ε := min (ε₀ / 2) (ε₁ / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  set J := Ioo (s₀ - 3 * ε / 2) (s₀ + 3 * ε / 2)
  have hJ_sub₀ : J ⊆ Ioo (s₀ - ε₀) (s₀ + ε₀) := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left (ε₀ / 2) (ε₁ / 2)],
      by linarith [ht.2, min_le_left (ε₀ / 2) (ε₁ / 2)]⟩
  have hJ_dom : ∀ t ∈ J, α t ∈ phasePlaneDomain := fun t ht ↦ hball <| by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1, min_le_right (ε₀ / 2) (ε₁ / 2)],
      by linarith [ht.2, min_le_right (ε₀ / 2) (ε₁ / 2)]⟩
  have hα_c1J : ContDiffOn ℝ 1 α J := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun t ht ↦ (hα_deriv t (hJ_sub₀ ht)).differentiableAt.differentiableWithinAt,
      (contDiffOn_phasePlaneVec.continuousOn.comp
        (fun t ht ↦ (hα_deriv t (hJ_sub₀ ht)).continuousAt.continuousWithinAt) hJ_dom).congr
        fun t ht ↦ ?_⟩
    rw [derivWithin_of_isOpen isOpen_Ioo ht, (hα_deriv t (hJ_sub₀ ht)).deriv]; rfl
  have hIcc_sub : Icc (s₀ - ε) (s₀ + ε) ⊆ J := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have huI : UniqueDiffOn ℝ (Icc (s₀ - ε) (s₀ + ε)) := uniqueDiffOn_Icc (by linarith)
  exact ⟨ε, hε, α, ⟨hα_c1J.mono hIcc_sub, fun t ht ↦ ⟨hJ_dom t (hIcc_sub ht),
    ((hα_deriv t (hJ_sub₀ (hIcc_sub ht))).hasDerivWithinAt).derivWithin (huI t ht)⟩⟩, hα0⟩

/-- Uniqueness of phase-plane orbits: any two trajectories on `(a, b)` that pass through a common
point at some `s₀ ∈ (a, b)` coincide on all of `(a, b)`. -/
theorem isPhasePlaneSolOn_eqOn_Ioo {a b s₀ : ℝ} {α β : ℝ → ℝ × ℝ}
    (hs₀ : s₀ ∈ Ioo a b) (hα : IsPhasePlaneSolOn (Ioo a b) α)
    (hβ : IsPhasePlaneSolOn (Ioo a b) β) (heq : α s₀ = β s₀) :
    EqOn α β (Ioo a b) := by
  let S : Set ℝ := {t ∈ Ioo a b | α t = β t}
  suffices hsub : Ioo a b ⊆ S from fun t ht ↦ (hsub ht).2
  refine IsPreconnected.subset_of_closure_inter_subset isPreconnected_Ioo ?_ ⟨s₀, hs₀, hs₀, heq⟩ ?_
  · refine isOpen_iff_mem_nhds.2 fun t₁ ⟨ht₁, hαβ₁⟩ ↦ ?_
    obtain ⟨K, V, hV, hLip⟩ := ((contDiffOn_phasePlaneVec.of_le (by norm_num)).contDiffAt
      (isOpen_phasePlaneDomain.mem_nhds (hα.2 t₁ ht₁).1)).exists_lipschitzOnWith
    have hev_α : ∀ᶠ t in 𝓝 t₁, HasDerivAt α (phasePlaneVec (α t)) t ∧ α t ∈ V := by
      filter_upwards [Ioo_mem_nhds ht₁.1 ht₁.2,
        (hα.1.continuousOn.continuousAt (Ioo_mem_nhds ht₁.1 ht₁.2)).preimage_mem_nhds hV]
        with t ht htV
      have hd := ((hα.1.differentiableOn one_ne_zero t ht).differentiableAt
        (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
      rw [← derivWithin_of_isOpen isOpen_Ioo ht, (hα.2 t ht).2] at hd
      exact ⟨hd, htV⟩
    have hev_β : ∀ᶠ t in 𝓝 t₁, HasDerivAt β (phasePlaneVec (β t)) t ∧ β t ∈ V := by
      filter_upwards [Ioo_mem_nhds ht₁.1 ht₁.2,
        (hβ.1.continuousOn.continuousAt (Ioo_mem_nhds ht₁.1 ht₁.2)).preimage_mem_nhds
          (hαβ₁ ▸ hV)] with t ht htV
      have hd := ((hβ.1.differentiableOn one_ne_zero t ht).differentiableAt
        (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
      rw [← derivWithin_of_isOpen isOpen_Ioo ht, (hβ.2 t ht).2] at hd
      exact ⟨hd, htV⟩
    have hev_eq := ODE_solution_unique_of_eventually (v := fun _ ↦ phasePlaneVec)
      (s := fun _ ↦ V) (Eventually.of_forall fun _ ↦ hLip) hev_α hev_β hαβ₁
    filter_upwards [Ioo_mem_nhds ht₁.1 ht₁.2, hev_eq] with t ht hteq using ⟨ht, hteq⟩
  · rintro t ⟨ht_cl, ht_Ioo⟩
    refine ⟨ht_Ioo, ?_⟩
    by_contra hne
    obtain ⟨U₁, U₂, hU₁, hU₂, hαU, hβU, hdisj⟩ := t2_separation hne
    have hnhds : α ⁻¹' U₁ ∩ β ⁻¹' U₂ ∈ 𝓝[S] t := nhdsWithin_mono t (fun _ (hx : _ ∈ S) ↦ hx.1)
      (inter_mem ((hα.1.continuousOn t ht_Ioo).preimage_mem_nhdsWithin (hU₁.mem_nhds hαU))
        ((hβ.1.continuousOn t ht_Ioo).preimage_mem_nhdsWithin (hU₂.mem_nhds hβU)))
    have : (𝓝[S] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 ht_cl
    obtain ⟨τ, ⟨hτ₁, hτ₂⟩, _, hτ_eq⟩ :=
      Filter.nonempty_of_mem (inter_mem hnhds self_mem_nhdsWithin)
    exact Set.disjoint_left.1 hdisj hτ₁ (hτ_eq ▸ hτ₂)

/-- Time-shift invariance of autonomous phase-plane trajectories: if `α` solves `\eqref{sys}` on
`(a, b)`, then `s ↦ α (s + τ)` solves `\eqref{sys}` on `(a - τ, b - τ)`. -/
theorem IsPhasePlaneSolOn.shift {a b τ : ℝ} {α : ℝ → ℝ × ℝ}
    (hα : IsPhasePlaneSolOn (Ioo a b) α) :
    IsPhasePlaneSolOn (Ioo (a - τ) (b - τ)) (fun s ↦ α (s + τ)) := by
  have hmaps : MapsTo (fun s ↦ s + τ) (Ioo (a - τ) (b - τ)) (Ioo a b) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨hα.1.comp (contDiff_id.add contDiff_const).contDiffOn hmaps, fun s hs ↦ ?_⟩
  have hs' := hmaps hs
  have hmem := (hα.2 (s + τ) hs').1
  have hderivα : HasDerivAt α (phasePlaneVec (α (s + τ))) (s + τ) := by
    have hd := ((hα.1.differentiableOn one_ne_zero (s + τ) hs').differentiableAt
      (Ioo_mem_nhds hs'.1 hs'.2)).hasDerivAt
    rwa [← derivWithin_of_isOpen isOpen_Ioo hs', (hα.2 (s + τ) hs').2] at hd
  refine ⟨hmem, ?_⟩
  rw [derivWithin_of_isOpen isOpen_Ioo hs]
  have hd := (hderivα.scomp s ((hasDerivAt_id' s).add_const τ)).deriv
  rw [one_smul] at hd
  exact hd

/-- Non-intersection of distinct orbits: any two phase-plane trajectories `α` on `(a₁, b₁)` and
`β` on `(a₂, b₂)` passing through the same state `α s₁ = β s₂` coincide up to the time shift
`s₂ - s₁` on the overlapping shifted interval. -/
theorem isPhasePlaneSolOn_shift_eqOn_Ioo {a₁ b₁ a₂ b₂ s₁ s₂ : ℝ} {α β : ℝ → ℝ × ℝ}
    (hs₁ : s₁ ∈ Ioo a₁ b₁) (hs₂ : s₂ ∈ Ioo a₂ b₂)
    (hα : IsPhasePlaneSolOn (Ioo a₁ b₁) α) (hβ : IsPhasePlaneSolOn (Ioo a₂ b₂) β)
    (heq : α s₁ = β s₂) :
    EqOn α (fun s ↦ β (s + (s₂ - s₁)))
      (Ioo (max a₁ (a₂ - (s₂ - s₁))) (min b₁ (b₂ - (s₂ - s₁)))) := by
  set τ := s₂ - s₁
  set a := max a₁ (a₂ - τ)
  set b := min b₁ (b₂ - τ)
  have hs₁' : s₁ ∈ Ioo a b :=
    ⟨max_lt hs₁.1 (by linarith [hs₂.1]), lt_min hs₁.2 (by linarith [hs₂.2])⟩
  have hsub₁ : Ioo a b ⊆ Ioo a₁ b₁ := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hsub₂ : Ioo a b ⊆ Ioo (a₂ - τ) (b₂ - τ) :=
    Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
  have hα_sub : IsPhasePlaneSolOn (Ioo a b) α := by
    refine ⟨hα.1.mono hsub₁, fun s hs ↦ ⟨(hα.2 s (hsub₁ hs)).1, ?_⟩⟩
    rw [derivWithin_of_isOpen isOpen_Ioo hs,
      ← derivWithin_of_isOpen isOpen_Ioo (hsub₁ hs), (hα.2 s (hsub₁ hs)).2]
  have hβ_shift := hβ.shift (τ := τ)
  have hβ_sub : IsPhasePlaneSolOn (Ioo a b) (fun s ↦ β (s + τ)) := by
    refine ⟨hβ_shift.1.mono hsub₂, fun s hs ↦ ⟨(hβ_shift.2 s (hsub₂ hs)).1, ?_⟩⟩
    rw [derivWithin_of_isOpen isOpen_Ioo hs,
      ← derivWithin_of_isOpen isOpen_Ioo (hsub₂ hs), (hβ_shift.2 s (hsub₂ hs)).2]
  have heq' : α s₁ = (fun s ↦ β (s + τ)) s₁ := by
    simpa [τ, add_sub_cancel] using heq
  exact isPhasePlaneSolOn_eqOn_Ioo hs₁' hα_sub hβ_sub heq'

/-- Every point `(x, π / 2 + k π)` with `x ≠ 0` belongs to `phasePlaneDomain`. -/
theorem mem_phasePlaneDomain_pi_div_two_add_int_mul_pi {x : ℝ} (hx : x ≠ 0) (k : ℤ) :
    (x, Real.pi / 2 + k * Real.pi) ∈ phasePlaneDomain := by
  refine ⟨hx, ?_⟩
  rw [show 2 * (Real.pi / 2 + k * Real.pi) = Real.pi + k * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.cos_pi]; norm_num

/-- Characterization of equilibrium points of `phasePlaneVec` inside `phasePlaneDomain`:
`(x, θ) ∈ phasePlaneDomain ∧ phasePlaneVec (x, θ) = (0, 0) ↔ x ≠ 0 ∧ cos θ = 0`. -/
theorem phasePlaneVec_eq_zero_iff {p : ℝ × ℝ} :
    (p ∈ phasePlaneDomain ∧ phasePlaneVec p = (0, 0)) ↔ p.1 ≠ 0 ∧ Real.cos p.2 = 0 := by
  refine ⟨fun ⟨hp, h⟩ ↦ ⟨hp.1, by simpa using congr_arg Prod.fst h⟩, fun ⟨hx, hcos⟩ ↦ ?_⟩
  have h2cos : 2 * Real.cos (2 * p.2) - 1 ≠ 0 := by
    rw [Real.cos_two_mul, hcos]; norm_num
  refine ⟨⟨hx, h2cos⟩, ?_⟩
  ext <;> simp [phasePlaneVec_def, hcos]

/-- Explicit integer characterization of the equilibrium lines of `phasePlaneVec` inside
`phasePlaneDomain` (`x ≠ 0`): `θ = π / 2 + k π`. -/
theorem phasePlaneVec_eq_zero_iff_exists_int {x θ : ℝ} (hx : x ≠ 0) :
    ((x, θ) ∈ phasePlaneDomain ∧ phasePlaneVec (x, θ) = (0, 0)) ↔
      ∃ k : ℤ, θ = Real.pi / 2 + k * Real.pi := by
  rw [phasePlaneVec_eq_zero_iff]
  simp only [hx, ne_eq, not_false_eq_true, true_and, ← Real.sin_add_pi_div_two,
    Real.sin_eq_zero_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n - 1, by push_cast; linarith⟩,
    fun ⟨k, h⟩ ↦ ⟨k + 1, by rw [h]; push_cast; ring⟩⟩

/-- Along any punctured neighborhood of the equilibrium line `θ = π / 2 + k π` (`x ≠ 0`), the
phase-plane slope `θ' / x'` converges to the constant value `-1 / 2`. -/
theorem tendsto_phasePlaneSlope_pi_div_two_add_int_mul_pi {x : ℝ} (hx : x ≠ 0) (k : ℤ) :
    Tendsto (fun θ ↦ (phasePlaneVec (x, θ)).2 / (phasePlaneVec (x, θ)).1)
      (𝓝[≠] (Real.pi / 2 + k * Real.pi)) (𝓝 (-1 / 2)) := by
  set θ₀ := Real.pi / 2 + k * Real.pi
  have h2θ₀ : 2 * θ₀ = Real.pi + k * (2 * Real.pi) := by ring
  have hcos2 : Real.cos (2 * θ₀) = -1 := by rw [h2θ₀, Real.cos_add_int_mul_two_pi, Real.cos_pi]
  have hsin2 : Real.sin (2 * θ₀) = 0 := by rw [h2θ₀, Real.sin_add_int_mul_two_pi, Real.sin_pi]
  let q : ℝ → ℝ := fun θ ↦
    (x * (2 - Real.cos (2 * θ)) - Real.sin (2 * θ)) / (2 * x * (2 * Real.cos (2 * θ) - 1))
  have hq_val : q θ₀ = -1 / 2 := by simp only [q, hcos2, hsin2]; field_simp [hx]; ring
  have hq_cont : ContinuousAt q θ₀ := ContinuousAt.div (by fun_prop) (by fun_prop) <| by
    rw [hcos2]; exact mul_ne_zero (mul_ne_zero two_ne_zero hx) (by norm_num)
  rw [← hq_val]
  refine (hq_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [sdiff_mem_nhdsWithin_compl (Ioo_mem_nhds (a := θ₀ - Real.pi / 2)
    (b := θ₀ + Real.pi / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])) {θ₀}]
    with θ ⟨hθ_Ioo, hθ_ne⟩
  have hcos_ne : Real.cos θ ≠ 0 := fun hc0 ↦ by
    obtain ⟨m, hm⟩ := (phasePlaneVec_eq_zero_iff_exists_int hx).1
      ((phasePlaneVec_eq_zero_iff).2 ⟨hx, hc0⟩)
    have hdiff : |(m - k : ℤ) * Real.pi| < Real.pi := by
      rw [show ((m - k : ℤ) : ℝ) * Real.pi = θ - θ₀ by dsimp only [θ₀]; push_cast; linarith [hm],
        abs_lt]
      exact ⟨by linarith [hθ_Ioo.1, Real.pi_pos], by linarith [hθ_Ioo.2, Real.pi_pos]⟩
    rw [abs_mul, abs_of_pos Real.pi_pos, mul_lt_iff_lt_one_left Real.pi_pos] at hdiff
    have hmk : m = k := sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast hdiff))
    exact hθ_ne (mem_singleton_iff.2 (by rw [hm, hmk]))
  simp only [q, phasePlaneVec_fst, phasePlaneVec_snd, phaseCurvatureRate_def]; field_simp [hcos_ne]

/-- Away from `x = 0` and the critical abscissa `x = criticalSlope = 1 / √3`, trajectories meet
the horizontal line `θ = π / 6` orthogonally (`|θ' / x'| → +∞`). -/
theorem tendsto_abs_phasePlaneSlope_pi_div_six {x : ℝ}
    (hx0 : x ≠ 0) (hxc : x ≠ criticalSlope) :
    Tendsto (fun θ ↦ |(phasePlaneVec (x, θ)).2 / (phasePlaneVec (x, θ)).1|)
      (𝓝[≠] (Real.pi / 6)) atTop := by
  set θ₀ := Real.pi / 6
  let N : ℝ → ℝ := fun θ ↦ x * (2 - Real.cos (2 * θ)) - Real.sin (2 * θ)
  let D : ℝ → ℝ := fun θ ↦ 2 * x * (2 * Real.cos (2 * θ) - 1)
  have h2θ₀ : 2 * θ₀ = Real.pi / 3 := by ring
  have hN0 : N θ₀ ≠ 0 := by
    simp only [N, h2θ₀, Real.cos_pi_div_three, Real.sin_pi_div_three]; intro h0; apply hxc
    rw [criticalSlope_def, eq_div_iff (by positivity : Real.sqrt 3 ≠ 0)]
    have h1 : 3 * x = Real.sqrt 3 := by linarith
    calc x * Real.sqrt 3 = (3 * x) * Real.sqrt 3 / 3 := by ring
      _ = Real.sqrt 3 ^ 2 / 3 := by rw [h1]; ring
      _ = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hD0 : D θ₀ = 0 := by simp [D, h2θ₀, Real.cos_pi_div_three]
  have hN_cont : Continuous fun θ ↦ |N θ| := by dsimp [N]; fun_prop
  have hD_cont : Continuous D := by fun_prop
  have hD_nhdsGT : Tendsto (fun θ ↦ |D θ|) (𝓝[≠] θ₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc0 := (hD_cont.abs.continuousAt (x := θ₀)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {θ₀}ᶜ))
      rwa [hD0, abs_zero] at hc0
    · filter_upwards [sdiff_mem_nhdsWithin_compl
        (Ioo_mem_nhds (a := 0) (b := Real.pi / 3) (by positivity)
          (by linarith [Real.pi_pos])) {θ₀}] with θ ⟨hθ_Ioo, hθ_ne⟩
      rw [mem_Ioi, abs_pos]
      refine mul_ne_zero (mul_ne_zero two_ne_zero hx0) fun hcos_eq ↦ hθ_ne <| mem_singleton_iff.2 ?_
      have hc : Real.cos (2 * θ) = Real.cos (Real.pi / 3) := by rw [Real.cos_pi_div_three]; linarith
      have h2_eq := Real.injOn_cos ⟨by linarith [hθ_Ioo.1], by linarith [hθ_Ioo.2, Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hc
      dsimp only [θ₀]; linarith
  refine (Tendsto.pos_mul_atTop (abs_pos.2 hN0)
    (hN_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_inv_nhdsGT_zero.comp hD_nhdsGT)).congr' ?_
  filter_upwards [sdiff_mem_nhdsWithin_compl
    (Ioo_mem_nhds (a := 0) (b := Real.pi / 3) (by positivity)
      (by linarith [Real.pi_pos])) {θ₀}] with θ ⟨hθ_Ioo, _⟩
  have hcos_ne : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ_Ioo.1, Real.pi_pos], by linarith [hθ_Ioo.2, Real.pi_pos]⟩).ne'
  simp only [Function.comp_apply, N, D, phasePlaneVec_fst, phasePlaneVec_snd,
    phaseCurvatureRate_def, ← div_eq_mul_inv, ← abs_div]
  congr 1; field_simp [hcos_ne]

/-- Away from `x = 0` and `x = -criticalSlope = -1 / √3`, trajectories meet the horizontal line
`θ = -π / 6` orthogonally (`|θ' / x'| → +∞`). -/
theorem tendsto_abs_phasePlaneSlope_neg_pi_div_six {x : ℝ}
    (hx0 : x ≠ 0) (hxc : x ≠ -criticalSlope) :
    Tendsto (fun θ ↦ |(phasePlaneVec (x, θ)).2 / (phasePlaneVec (x, θ)).1|)
      (𝓝[≠] (-Real.pi / 6)) atTop := by
  have hbase := tendsto_abs_phasePlaneSlope_pi_div_six (neg_ne_zero.2 hx0)
    (fun h ↦ hxc (neg_eq_iff_eq_neg.1 h))
  have hmap : Tendsto (fun t : ℝ ↦ -t) (𝓝[≠] (-Real.pi / 6)) (𝓝[≠] (Real.pi / 6)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa [neg_div] using (continuous_neg (G := ℝ)).continuousAt (x := -Real.pi / 6)
        |>.tendsto.mono_left (nhdsWithin_le_nhds (s := {-Real.pi / 6}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with θ hθ h0
      rw [mem_singleton_iff] at h0; exact hθ (mem_singleton_iff.2 (by linarith))
  refine (hbase.comp hmap).congr fun θ ↦ ?_
  simp only [Function.comp_apply, phasePlaneVec_fst, phasePlaneVec_snd, Real.cos_neg]
  rw [phaseCurvatureRate_neg]

/-- Across the axis `θ = 0` (`x ≠ 0`), the phase-plane vector field evaluates to `(1, 1 / 2)`
(hence has constant slope `dθ / dx = +1 / 2`). -/
theorem phasePlaneVec_zero_angle {x : ℝ} (hx : x ≠ 0) : phasePlaneVec (x, 0) = (1, 1 / 2) := by
  ext; · simp
  · exact phaseCurvatureRate_zero_right hx

theorem phasePlaneSlope_zero_angle {x : ℝ} (hx : x ≠ 0) :
    (phasePlaneVec (x, 0)).2 / (phasePlaneVec (x, 0)).1 = 1 / 2 := by
  rw [phasePlaneVec_zero_angle hx]; norm_num


end Papers.arxiv_2605_11641
