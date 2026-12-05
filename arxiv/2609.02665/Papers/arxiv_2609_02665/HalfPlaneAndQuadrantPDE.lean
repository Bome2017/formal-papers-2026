module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis S. Grebenkov, "Survival in a
   partially reactive wedge", arXiv:2609.02665 (v1), https://arxiv.org/abs/2609.02665. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ScaledErfc
public import Papers.arxiv_2609_02665.Defs
public import Papers.arxiv_2609_02665.ExactIntegerWedge
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exact Survival Probability PDE Solutions for the Half-Plane and Quadrant

Formalization of the scaled complementary error function `erfcx` and the exact time-dependent
survival probabilities for the partially reactive half-plane (`n = 1`, `α = π`) and quadrant
(`n = 2`, `α = π / 2`) discussed in Section 2 (`wedge_v6.tex:158–174`) and Section 2.3
(`wedge_v6.tex:335–345`).

We prove:
1. Scaled complementary error function `erfcx` reused from `PaperLib`'s `Real.erfcx`, with
   its ODE, two-sided Mill's ratio bounds, and large-argument asymptotic `erfcx(z) * (√π z) → 1`
   from `Real.erfcx` and `TauCeti.Real.erfcAsympSum_even_lt_erfc` without auxiliary axioms.
2. Exact 1D and 2D classical polar diffusion PDE satisfaction (`IsWedgeRobinDiffusionSolution`)
   for both the half-plane (`α = π`) and quadrant (`α = π / 2`) survival probabilities (including
   `C^{1,2}` regularity, boundary differentiability, apex single-valuedness, and continuity),
   together with reflecting (`q → 0⁺`), absorbing (`q → ∞`), and initial (`t → 0⁺`) limits.
3. Exact long-time convergence (`t → ∞`) of both `halfPlaneRobinSurvival` (`n = 1`) and the
   Cartesian-product quadrant survival probability `quadrantRobinSurvival` (`n = 2`) to
   `matchedSurvivalAsymptotic` at the apex (`erfcx(q √(D t))` and `[erfcx(q √(D t))]^2`) and at
   arbitrary interior or boundary starting points `(r, φ)`.

## Main declarations

- `Papers.arxiv_2609_02665.erfcx`,
  `Papers.arxiv_2609_02665.erfcx_zero`,
  `Papers.arxiv_2609_02665.erfcx_pos`,
  `Papers.arxiv_2609_02665.continuous_erfcx`,
  `Papers.arxiv_2609_02665.hasDerivAt_erfcx`,
  `Papers.arxiv_2609_02665.erfcx_lt_inv_sqrt_pi_mul`,
  `Papers.arxiv_2609_02665.inv_sqrt_pi_mul_one_sub_lt_erfcx`,
  `Papers.arxiv_2609_02665.tendsto_erfcx_mul_sqrt_pi`:
  Scaled complementary error function (reusing `Real.erfcx` from
  `PaperLib.Analysis.SpecialFunctions.ScaledErfc`), ODE, two-sided Mill's ratio bounds,
  and `z → ∞` asymptotic.
- `Papers.arxiv_2609_02665.halfLineRobinSurvival`,
  `Papers.arxiv_2609_02665.halfLineRobinSurvival_zero_space`,
  `Papers.arxiv_2609_02665.halfLineRobinSurvival_robin_zero`,
  `Papers.arxiv_2609_02665.halfLineRobinSurvival_heat_eq`,
  `Papers.arxiv_2609_02665.tendsto_halfLineRobinSurvival_reflecting`,
  `Papers.arxiv_2609_02665.tendsto_halfLineRobinSurvival_absorbing`,
  `Papers.arxiv_2609_02665.tendsto_halfLineRobinSurvival_mul_sqrt_pi`:
  1D Robin half-line survival probability, boundary condition, heat equation, reflecting/absorbing
  limits, and exact long-time scaling `S_q(t | x) * (√π q √(D t)) → 1 + q x`.
- `Papers.arxiv_2609_02665.halfPlaneRobinSurvival`,
  `Papers.arxiv_2609_02665.halfPlaneRobinSurvival_isWedgeRobinDiffusionSolution`,
  `Papers.arxiv_2609_02665.tendsto_halfPlaneRobinSurvival_div_matched`:
  Exact 2D polar PDE solution on `Ω_π` and full spatial long-time convergence to
  `matchedSurvivalAsymptotic` for `n = 1`.
- `Papers.arxiv_2609_02665.quadrantRobinSurvival`,
  `Papers.arxiv_2609_02665.quadrantRobinSurvival_apex`,
  `Papers.arxiv_2609_02665.quadrantRobinSurvival_isWedgeRobinDiffusionSolution`,
  `Papers.arxiv_2609_02665.tendsto_quadrantRobinSurvival_apex_div_matched`,
  `Papers.arxiv_2609_02665.tendsto_quadrantRobinSurvival_div_matched`:
  Exact quadrant (`n = 2`, `α = π / 2`) survival probability, `[erfcx(q √(D t))]^2` apex identity,
  exact 2D polar PDE solution on `Ω_{π / 2}`, and full spatial long-time convergence to
  `matchedSurvivalAsymptotic`.

## Source correspondence

- `wedge_v6.tex`, Section 2 (`lines 158–174`) and Section 2.3
  (`lines 335–345`, Eqs. (3), (14)–(15)).
-/

public section

namespace Papers.arxiv_2609_02665

open Real Filter Asymptotics
open scoped Topology Papers.arxiv_2609_02665

/-! ### 1. Calculus and Two-Sided Mill's Ratio Bounds for `erfcx` -/

/-- Scaled complementary error function `erfcx(x) = exp(x^2) * erfc(x)` (Section 2.3, line 339),
reusing `Real.erfcx` from `PaperLib.Analysis.SpecialFunctions.ScaledErfc`. -/
public noncomputable abbrev erfcx : ℝ → ℝ := Real.erfcx

lemma erfcx_def (x : ℝ) : erfcx x = Real.exp (x ^ 2) * TauCeti.Real.erfc x :=
  Real.erfcx_def x

/-- Normalization `erfcx(0) = 1`. -/
theorem erfcx_zero : erfcx 0 = 1 :=
  Real.erfcx_zero

/-- Strict positivity `erfcx(x) > 0` for all `x ∈ ℝ`. -/
theorem erfcx_pos (x : ℝ) : 0 < erfcx x :=
  Real.erfcx_pos x

/-- Continuity of `erfcx` on `ℝ`. -/
theorem continuous_erfcx : Continuous erfcx :=
  Real.continuous_erfcx

/-- Ordinary differential identity `erfcx'(x) = 2 x erfcx(x) - 2 / √π`. -/
theorem hasDerivAt_erfcx (x : ℝ) :
    HasDerivAt erfcx (2 * x * erfcx x - 2 / Real.sqrt Real.pi) x :=
  Real.hasDerivAt_erfcx x

/-- Upper Mill's ratio bound `erfcx(z) < 1 / (√π z)` for all `z > 0`. -/
theorem erfcx_lt_inv_sqrt_pi_mul {z : ℝ} (hz : 0 < z) :
    erfcx z < 1 / (Real.sqrt Real.pi * z) :=
  Real.erfcx_lt_inv hz

/-- Lower second-order Mill's ratio bound `(1 / (√π z)) * (1 - 1 / (2 z^2)) < erfcx(z)` for all
`z > 0`. -/
theorem inv_sqrt_pi_mul_one_sub_lt_erfcx {z : ℝ} (hz : 0 < z) :
    (1 / (Real.sqrt Real.pi * z)) * (1 - 1 / (2 * z ^ 2)) < erfcx z := by
  have hlt := TauCeti.Real.erfcAsympSum_even_lt_erfc 1 hz
  have hsum :
      TauCeti.Real.erfcAsympSum (2 * 1) z =
        Real.exp (-z ^ 2) / (Real.sqrt Real.pi * z) * (1 - 1 / (2 * z ^ 2)) := by
    rw [show (2 * 1 : ℕ) = 2 by rfl, TauCeti.Real.erfcAsympSum_def, Finset.sum_range_succ,
      Finset.sum_range_one, TauCeti.Real.erfcAsympCoeff_zero,
      TauCeti.Real.erfcAsympCoeff_succ, TauCeti.Real.erfcAsympCoeff_zero]
    congr 1
    simp only [Nat.cast_zero, mul_zero, pow_zero, one_mul, div_one, mul_one, pow_one]
    ring
  rw [hsum] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos (z ^ 2))
  rw [← erfcx_def] at hmul
  refine lt_of_eq_of_lt ?_ hmul
  have hcancel : Real.exp (z ^ 2) * Real.exp (-z ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    (1 / (Real.sqrt Real.pi * z)) * (1 - 1 / (2 * z ^ 2))
      = (Real.exp (z ^ 2) * Real.exp (-z ^ 2)) *
          (1 / (Real.sqrt Real.pi * z) * (1 - 1 / (2 * z ^ 2))) := by
        rw [hcancel, one_mul]
    _ = Real.exp (z ^ 2) *
          (Real.exp (-z ^ 2) / (Real.sqrt Real.pi * z) * (1 - 1 / (2 * z ^ 2))) := by
        ring

/-- Leading large-argument asymptotic `erfcx(z) * (√π * z) → 1` as `z → ∞` (line 341). -/
theorem tendsto_erfcx_mul_sqrt_pi :
    Filter.Tendsto (fun z ↦ erfcx z * (Real.sqrt Real.pi * z)) Filter.atTop (nhds 1) := by
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hlim := Real.tendsto_mul_erfcx_atTop.const_mul (Real.sqrt Real.pi)
  rw [mul_one_div_cancel hpi_ne] at hlim
  exact hlim.congr fun z ↦ by ring

/-! ### 2. Exact One-Dimensional Half-Line Robin Survival Probability -/

/-- Exact survival probability `S_q^{(1)}(t | x)` of 1D Brownian motion with diffusivity `D` on
`x > 0` subject to the partially reactive Robin condition `-∂_x S + q S = 0` at `x = 0`:
`erf(x / (2 √(D t))) + exp(-x^2 / (4 D t)) * erfcx(x / (2 √(D t)) + q √(D t))`. -/
noncomputable def halfLineRobinSurvival (q D t x : ℝ) : ℝ :=
  TauCeti.Real.erf (x / (2 * Real.sqrt (D * t))) +
    Real.exp (-x ^ 2 / (4 * D * t)) *
      erfcx (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t))

lemma halfLineRobinSurvival_def (q D t x : ℝ) :
    halfLineRobinSurvival q D t x =
      TauCeti.Real.erf (x / (2 * Real.sqrt (D * t))) +
        Real.exp (-x ^ 2 / (4 * D * t)) *
          erfcx (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) := by
  unfold halfLineRobinSurvival
  rfl

/-- At the boundary `x = 0`, `halfLineRobinSurvival q D t 0 = erfcx(q √(D t))` (Section 2.3,
line 338). -/
@[simp]
theorem halfLineRobinSurvival_zero_space (q D t : ℝ) :
    halfLineRobinSurvival q D t 0 = erfcx (q * Real.sqrt (D * t)) := by
  simp [halfLineRobinSurvival_def]

/-- Equivalent unscaled complementary-error-function representation for `D > 0` and `t > 0`:
`halfLineRobinSurvival q D t x = erf(x / (2 √(D t))) + exp(q x + q^2 D t) erfc(x / (2 √(D t)) +
q √(D t))`. -/
theorem halfLineRobinSurvival_eq_exp_erfc {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (q x : ℝ) :
    halfLineRobinSurvival q D t x =
      TauCeti.Real.erf (x / (2 * Real.sqrt (D * t))) +
        Real.exp (q * x + q ^ 2 * D * t) *
          TauCeti.Real.erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) := by
  have hDt_pos : 0 < D * t := mul_pos hD ht
  have hs_sq : Real.sqrt (D * t) ^ 2 = D * t := Real.sq_sqrt (le_of_lt hDt_pos)
  have hs_ne : Real.sqrt (D * t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hDt_pos)
  rw [halfLineRobinSurvival_def, erfcx_def, ← mul_assoc, ← Real.exp_add]
  congr 2
  have hexp :
      -x ^ 2 / (4 * D * t) + (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) ^ 2 =
        q * x + q ^ 2 * D * t := by
    have hD_ne : D ≠ 0 := ne_of_gt hD
    have ht_ne : t ≠ 0 := ne_of_gt ht
    calc
      -x ^ 2 / (4 * D * t) + (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) ^ 2
        = -x ^ 2 / (4 * D * t) +
            (x ^ 2 / (4 * Real.sqrt (D * t) ^ 2) + q * x +
              q ^ 2 * Real.sqrt (D * t) ^ 2) := by
            field_simp
            ring
      _ = q * x + q ^ 2 * D * t := by
            rw [hs_sq]
            ring
  rw [hexp]

private lemma exp_neg_div_two_sqrt_sq {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    Real.exp (-(x / (2 * Real.sqrt (D * t))) ^ 2) = Real.exp (-x ^ 2 / (4 * D * t)) := by
  have hs_sq : Real.sqrt (D * t) ^ 2 = D * t := Real.sq_sqrt (le_of_lt (mul_pos hD ht))
  congr 1
  calc
    -(x / (2 * Real.sqrt (D * t))) ^ 2 = -x ^ 2 / (4 * Real.sqrt (D * t) ^ 2) := by ring
    _ = -x ^ 2 / (4 * D * t) := by
        rw [hs_sq]
        ring

private lemma exp_robin_gaussian_cancel {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (q x : ℝ) :
    Real.exp (q * x + q ^ 2 * D * t) *
        Real.exp (-(x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) ^ 2) =
      Real.exp (-x ^ 2 / (4 * D * t)) := by
  have hDt_pos : 0 < D * t := mul_pos hD ht
  have hs_ne : Real.sqrt (D * t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hDt_pos)
  have hs_sq : Real.sqrt (D * t) ^ 2 = D * t := Real.sq_sqrt (le_of_lt hDt_pos)
  rw [← Real.exp_add]
  congr 1
  calc
    q * x + q ^ 2 * D * t + -(x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) ^ 2
      = q * x + q ^ 2 * D * t -
          (x ^ 2 / (4 * Real.sqrt (D * t) ^ 2) + q * x +
            q ^ 2 * Real.sqrt (D * t) ^ 2) := by
        field_simp
        ring
    _ = -x ^ 2 / (4 * D * t) := by
        rw [hs_sq]
        ring

/-- Spatial derivative of `halfLineRobinSurvival`: the Gaussian derivatives cancel identically,
leaving `∂_x S_q(t | x) = q exp(q x + q^2 D t) erfc(x / (2 √(D t)) + q √(D t))`. -/
theorem hasDerivAt_halfLineRobinSurvival_space
    {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (q x : ℝ) :
    HasDerivAt (halfLineRobinSurvival q D t)
      (q * Real.exp (q * x + q ^ 2 * D * t) *
        TauCeti.Real.erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t))) x := by
  have hDt_pos : 0 < D * t := mul_pos hD ht
  have hs_pos : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr hDt_pos
  have hfn :
      halfLineRobinSurvival q D t = fun y ↦
        TauCeti.Real.erf (y / (2 * Real.sqrt (D * t))) +
          Real.exp (q * y + q ^ 2 * D * t) *
            TauCeti.Real.erfc (y / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) := by
    ext y
    exact halfLineRobinSurvival_eq_exp_erfc hD ht q y
  rw [hfn]
  have hu : HasDerivAt (fun y : ℝ ↦ y / (2 * Real.sqrt (D * t)))
      (1 / (2 * Real.sqrt (D * t))) x := by
    simpa [one_div] using (hasDerivAt_id x).div_const (2 * Real.sqrt (D * t))
  have huq :
      HasDerivAt (fun y : ℝ ↦ y / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t))
        (1 / (2 * Real.sqrt (D * t))) x :=
    hu.add_const (q * Real.sqrt (D * t))
  have herf :
      HasDerivAt (fun y : ℝ ↦ TauCeti.Real.erf (y / (2 * Real.sqrt (D * t))))
        (2 / Real.sqrt Real.pi * Real.exp (-(x / (2 * Real.sqrt (D * t))) ^ 2) *
          (1 / (2 * Real.sqrt (D * t)))) x :=
    (TauCeti.Real.hasDerivAt_erf (x / (2 * Real.sqrt (D * t)))).comp x hu
  have hexp :
      HasDerivAt (fun y : ℝ ↦ Real.exp (q * y + q ^ 2 * D * t))
        (Real.exp (q * x + q ^ 2 * D * t) * q) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ q * y + q ^ 2 * D * t) q x := by
      simpa using ((hasDerivAt_id x).const_mul q).add_const (q ^ 2 * D * t)
    exact hlin.exp
  have herfc :
      HasDerivAt
        (fun y : ℝ ↦ TauCeti.Real.erfc (y / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)))
        (-(2 / Real.sqrt Real.pi *
            Real.exp (-(x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) ^ 2)) *
          (1 / (2 * Real.sqrt (D * t)))) x :=
    (TauCeti.Real.hasDerivAt_erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t))).comp x huq
  refine (herf.add (hexp.mul herfc)).congr_deriv ?_
  have hexp_cancel :
      Real.exp (q * x + q ^ 2 * D * t) *
          Real.exp (-(x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) ^ 2) =
        Real.exp (-(x / (2 * Real.sqrt (D * t))) ^ 2) :=
    (exp_robin_gaussian_cancel hD ht q x).trans (exp_neg_div_two_sqrt_sq hD ht x).symm
  calc
    2 / Real.sqrt Real.pi * Real.exp (-(x / (2 * Real.sqrt (D * t))) ^ 2) *
          (1 / (2 * Real.sqrt (D * t))) +
        (Real.exp (q * x + q ^ 2 * D * t) * q *
            TauCeti.Real.erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) +
          Real.exp (q * x + q ^ 2 * D * t) *
            (-(2 / Real.sqrt Real.pi *
                Real.exp (-(x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) ^ 2)) *
              (1 / (2 * Real.sqrt (D * t)))))
      = q * Real.exp (q * x + q ^ 2 * D * t) *
            TauCeti.Real.erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) +
          (2 / Real.sqrt Real.pi * (1 / (2 * Real.sqrt (D * t)))) *
            (Real.exp (-(x / (2 * Real.sqrt (D * t))) ^ 2) -
              Real.exp (q * x + q ^ 2 * D * t) *
                Real.exp (-(x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) ^ 2)) := by
          ring
    _ = q * Real.exp (q * x + q ^ 2 * D * t) *
          TauCeti.Real.erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) := by
          rw [hexp_cancel, sub_self, mul_zero, add_zero]

/-- Second spatial derivative of `halfLineRobinSurvival`. -/
theorem hasDerivAt_halfLineRobinSurvival_space2
    {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (q x : ℝ) :
    HasDerivAt (fun y ↦ deriv (halfLineRobinSurvival q D t) y)
      (q ^ 2 * Real.exp (q * x + q ^ 2 * D * t) *
          TauCeti.Real.erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) -
        q / (Real.sqrt Real.pi * Real.sqrt (D * t)) * Real.exp (-x ^ 2 / (4 * D * t))) x := by
  have hDt_pos : 0 < D * t := mul_pos hD ht
  have hs_ne : Real.sqrt (D * t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hDt_pos)
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hfn :
      (fun y ↦ deriv (halfLineRobinSurvival q D t) y) = fun y ↦
        q * (Real.exp (q * y + q ^ 2 * D * t) *
          TauCeti.Real.erfc (y / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t))) := by
    ext y
    rw [(hasDerivAt_halfLineRobinSurvival_space hD ht q y).deriv]
    ring
  rw [hfn]
  have huq :
      HasDerivAt (fun y : ℝ ↦ y / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t))
        (1 / (2 * Real.sqrt (D * t))) x :=
    ((hasDerivAt_id x).div_const (2 * Real.sqrt (D * t)) |>.congr_deriv
      (by simp [one_div])).add_const (q * Real.sqrt (D * t))
  have hexp :
      HasDerivAt (fun y : ℝ ↦ Real.exp (q * y + q ^ 2 * D * t))
        (Real.exp (q * x + q ^ 2 * D * t) * q) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ q * y + q ^ 2 * D * t) q x := by
      simpa using ((hasDerivAt_id x).const_mul q).add_const (q ^ 2 * D * t)
    exact hlin.exp
  have herfc :
      HasDerivAt
        (fun y : ℝ ↦ TauCeti.Real.erfc (y / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)))
        (-(2 / Real.sqrt Real.pi *
            Real.exp (-(x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) ^ 2)) *
          (1 / (2 * Real.sqrt (D * t)))) x :=
    (TauCeti.Real.hasDerivAt_erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t))).comp x huq
  refine ((hexp.mul herfc).const_mul q).congr_deriv ?_
  have hexp_cancel := exp_robin_gaussian_cancel hD ht q x
  calc
    q * (Real.exp (q * x + q ^ 2 * D * t) * q *
          TauCeti.Real.erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) +
        Real.exp (q * x + q ^ 2 * D * t) *
          (-(2 / Real.sqrt Real.pi *
              Real.exp (-(x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) ^ 2)) *
            (1 / (2 * Real.sqrt (D * t)))))
      = q ^ 2 * Real.exp (q * x + q ^ 2 * D * t) *
            TauCeti.Real.erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) -
          q * (2 / Real.sqrt Real.pi * (1 / (2 * Real.sqrt (D * t)))) *
            (Real.exp (q * x + q ^ 2 * D * t) *
              Real.exp (-(x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) ^ 2)) := by
          ring
    _ = q ^ 2 * Real.exp (q * x + q ^ 2 * D * t) *
            TauCeti.Real.erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) -
          q / (Real.sqrt Real.pi * Real.sqrt (D * t)) * Real.exp (-x ^ 2 / (4 * D * t)) := by
          rw [hexp_cancel]
          field_simp

/-- `halfLineRobinSurvival` satisfies the 1D Robin boundary condition `-∂_x S + q S = 0` at `x = 0`
for all `D > 0` and `t > 0`. -/
theorem halfLineRobinSurvival_robin_zero {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (q : ℝ) :
    -deriv (halfLineRobinSurvival q D t) 0 + q * halfLineRobinSurvival q D t 0 = 0 := by
  rw [(hasDerivAt_halfLineRobinSurvival_space hD ht q 0).deriv, halfLineRobinSurvival_zero_space,
    erfcx_def]
  simp only [mul_zero, zero_add, zero_div]
  have hpow : (q * Real.sqrt (D * t)) ^ 2 = q ^ 2 * D * t := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt (mul_pos hD ht))]
    ring
  rw [hpow]
  ring

private lemma hasDerivAt_halfLineRobinSurvival_time {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    (q x : ℝ) :
    HasDerivAt (fun τ ↦ halfLineRobinSurvival q D τ x)
      (2 / Real.sqrt Real.pi * Real.exp (-(x / (2 * Real.sqrt (D * t))) ^ 2) *
          (-x * D / (4 * Real.sqrt (D * t) ^ 3)) +
        (Real.exp (q * x + q ^ 2 * D * t) * (q ^ 2 * D) *
            TauCeti.Real.erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) +
          Real.exp (q * x + q ^ 2 * D * t) *
            (-(2 / Real.sqrt Real.pi *
                Real.exp (-(x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) ^ 2)) *
              (-x * D / (4 * Real.sqrt (D * t) ^ 3) +
                q * (D / (2 * Real.sqrt (D * t))))))) t := by
  have hDt_pos : 0 < D * t := mul_pos hD ht
  have hs_pos : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr hDt_pos
  have hs_ne : Real.sqrt (D * t) ≠ 0 := ne_of_gt hs_pos
  have hev : (fun τ ↦ halfLineRobinSurvival q D τ x) =ᶠ[nhds t] fun τ ↦
      TauCeti.Real.erf (x / (2 * Real.sqrt (D * τ))) +
        Real.exp (q * x + q ^ 2 * D * τ) *
          TauCeti.Real.erfc (x / (2 * Real.sqrt (D * τ)) + q * Real.sqrt (D * τ)) := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact halfLineRobinSurvival_eq_exp_erfc hD hτ q x
  have hsqrt : HasDerivAt (fun τ : ℝ ↦ Real.sqrt (D * τ)) (D / (2 * Real.sqrt (D * t))) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ D * τ) D t := by
      simpa using (hasDerivAt_id t).const_mul D
    exact hlin.sqrt (ne_of_gt hDt_pos)
  have hu :
      HasDerivAt (fun τ : ℝ ↦ x / (2 * Real.sqrt (D * τ)))
        (-x * D / (4 * Real.sqrt (D * t) ^ 3)) t := by
    have h2s : HasDerivAt (fun τ : ℝ ↦ 2 * Real.sqrt (D * τ)) (D / Real.sqrt (D * t)) t := by
      refine (hsqrt.const_mul 2).congr_deriv ?_
      field_simp
    have hinv :
        HasDerivAt (fun τ : ℝ ↦ x * (2 * Real.sqrt (D * τ))⁻¹)
          (x * (-(D / Real.sqrt (D * t)) / (2 * Real.sqrt (D * t)) ^ 2)) t :=
      (h2s.inv (mul_ne_zero two_ne_zero hs_ne)).const_mul x
    have hfn_u :
        (fun τ : ℝ ↦ x / (2 * Real.sqrt (D * τ))) =
          fun τ : ℝ ↦ x * (2 * Real.sqrt (D * τ))⁻¹ := by
      ext τ
      ring
    rw [hfn_u]
    refine hinv.congr_deriv ?_
    field_simp
    ring
  have huq :
      HasDerivAt (fun τ : ℝ ↦ x / (2 * Real.sqrt (D * τ)) + q * Real.sqrt (D * τ))
        (-x * D / (4 * Real.sqrt (D * t) ^ 3) + q * (D / (2 * Real.sqrt (D * t)))) t :=
    hu.add (hsqrt.const_mul q)
  have herf :
      HasDerivAt (fun τ : ℝ ↦ TauCeti.Real.erf (x / (2 * Real.sqrt (D * τ))))
        (2 / Real.sqrt Real.pi * Real.exp (-(x / (2 * Real.sqrt (D * t))) ^ 2) *
          (-x * D / (4 * Real.sqrt (D * t) ^ 3))) t :=
    (TauCeti.Real.hasDerivAt_erf (x / (2 * Real.sqrt (D * t)))).comp t hu
  have hexp :
      HasDerivAt (fun τ : ℝ ↦ Real.exp (q * x + q ^ 2 * D * τ))
        (Real.exp (q * x + q ^ 2 * D * t) * (q ^ 2 * D)) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ q * x + q ^ 2 * D * τ) (q ^ 2 * D) t := by
      have hm : HasDerivAt (fun τ : ℝ ↦ (q ^ 2 * D) * τ) (q ^ 2 * D) t := by
        simpa using (hasDerivAt_id t).const_mul (q ^ 2 * D)
      simpa [add_comm, mul_assoc] using hm.const_add (q * x)
    exact hlin.exp
  have herfc :
      HasDerivAt
        (fun τ : ℝ ↦ TauCeti.Real.erfc (x / (2 * Real.sqrt (D * τ)) + q * Real.sqrt (D * τ)))
        (-(2 / Real.sqrt Real.pi *
            Real.exp (-(x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) ^ 2)) *
          (-x * D / (4 * Real.sqrt (D * t) ^ 3) + q * (D / (2 * Real.sqrt (D * t))))) t :=
    (TauCeti.Real.hasDerivAt_erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t))).comp t huq
  exact (herf.add (hexp.mul herfc)).congr_of_eventuallyEq hev

/-- `halfLineRobinSurvival` satisfies the 1D heat equation `∂_t S = D ∂_x^2 S` for all `D > 0`,
`t > 0`, and `x ∈ ℝ`. -/
theorem halfLineRobinSurvival_heat_eq {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (q x : ℝ) :
    deriv (fun τ ↦ halfLineRobinSurvival q D τ x) t =
      D * deriv (fun y ↦ deriv (halfLineRobinSurvival q D t) y) x := by
  have hDt_pos : 0 < D * t := mul_pos hD ht
  have hs_pos : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr hDt_pos
  have hs_ne : Real.sqrt (D * t) ≠ 0 := ne_of_gt hs_pos
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  rw [(hasDerivAt_halfLineRobinSurvival_time hD ht q x).deriv,
    (hasDerivAt_halfLineRobinSurvival_space2 hD ht q x).deriv]
  have hexp1 := exp_neg_div_two_sqrt_sq hD ht x
  have hexp2 := exp_robin_gaussian_cancel hD ht q x
  calc
    2 / Real.sqrt Real.pi * Real.exp (-(x / (2 * Real.sqrt (D * t))) ^ 2) *
          (-x * D / (4 * Real.sqrt (D * t) ^ 3)) +
        (Real.exp (q * x + q ^ 2 * D * t) * (q ^ 2 * D) *
            TauCeti.Real.erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) +
          Real.exp (q * x + q ^ 2 * D * t) *
            (-(2 / Real.sqrt Real.pi *
                Real.exp (-(x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) ^ 2)) *
              (-x * D / (4 * Real.sqrt (D * t) ^ 3) +
                q * (D / (2 * Real.sqrt (D * t))))))
      = D * (q ^ 2 * Real.exp (q * x + q ^ 2 * D * t) *
            TauCeti.Real.erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t))) +
          2 / Real.sqrt Real.pi * (-x * D / (4 * Real.sqrt (D * t) ^ 3)) *
            (Real.exp (-(x / (2 * Real.sqrt (D * t))) ^ 2) -
              Real.exp (q * x + q ^ 2 * D * t) *
                Real.exp (-(x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) ^ 2)) -
          2 / Real.sqrt Real.pi * (q * (D / (2 * Real.sqrt (D * t)))) *
            (Real.exp (q * x + q ^ 2 * D * t) *
              Real.exp (-(x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) ^ 2)) := by
          ring
    _ = D * (q ^ 2 * Real.exp (q * x + q ^ 2 * D * t) *
            TauCeti.Real.erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) -
          q / (Real.sqrt Real.pi * Real.sqrt (D * t)) * Real.exp (-x ^ 2 / (4 * D * t))) := by
          rw [hexp1, hexp2, sub_self, mul_zero, add_zero]
          field_simp

/-- Reflecting limit (`q → 0`): for `D > 0` and `t > 0`, `halfLineRobinSurvival q D t x → 1` as
`q → 0`. -/
theorem tendsto_halfLineRobinSurvival_reflecting {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    Filter.Tendsto (fun q ↦ halfLineRobinSurvival q D t x) (nhds 0) (nhds 1) := by
  have hcont : Continuous (fun q : ℝ ↦ halfLineRobinSurvival q D t x) := by
    have hfn : (fun q : ℝ ↦ halfLineRobinSurvival q D t x) = fun q ↦
        TauCeti.Real.erf (x / (2 * Real.sqrt (D * t))) +
          Real.exp (q * x + q ^ 2 * D * t) *
            TauCeti.Real.erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) := by
      ext q
      exact halfLineRobinSurvival_eq_exp_erfc hD ht q x
    rw [hfn]
    refine continuous_const.add ?_
    refine (Real.continuous_exp.comp
      ((continuous_id.mul continuous_const).add
        (((continuous_pow 2).mul continuous_const).mul continuous_const))).mul ?_
    exact TauCeti.Real.continuous_erfc.comp
      (continuous_const.add (continuous_id.mul continuous_const))
  have hval : halfLineRobinSurvival 0 D t x = 1 := by
    rw [halfLineRobinSurvival_eq_exp_erfc hD ht 0 x, TauCeti.Real.erfc_def]
    simp
  rw [← hval]
  exact hcont.tendsto 0

/-- Absorbing limit (`q → ∞`): for `D > 0`, `t > 0`, and `x ∈ ℝ`, `halfLineRobinSurvival q D t x →
erf(x / (2 √(D t)))` as `q → ∞`. -/
theorem tendsto_halfLineRobinSurvival_absorbing
    {D t x : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Filter.Tendsto (fun q ↦ halfLineRobinSurvival q D t x) Filter.atTop
      (nhds (TauCeti.Real.erf (x / (2 * Real.sqrt (D * t))))) := by
  set s : ℝ := Real.sqrt (D * t)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hD ht)
  have hw_atTop : Filter.Tendsto (fun q : ℝ ↦ x / (2 * s) + q * s) Filter.atTop Filter.atTop :=
    Filter.Tendsto.add_atTop tendsto_const_nhds (Filter.Tendsto.atTop_mul_const hs_pos tendsto_id)
  have herfcx_zero :
      Filter.Tendsto (fun q : ℝ ↦ erfcx (x / (2 * s) + q * s)) Filter.atTop (nhds 0) := by
    have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hinv : Filter.Tendsto (fun w : ℝ ↦ 1 / (Real.sqrt Real.pi * w)) Filter.atTop (nhds 0) := by
      have hm := tendsto_inv_atTop_zero.const_mul (Real.sqrt Real.pi)⁻¹
      rw [mul_zero] at hm
      refine hm.congr fun w ↦ ?_
      field_simp
    have herfcx_atTop : Filter.Tendsto erfcx Filter.atTop (nhds 0) := by
      refine squeeze_zero' (Eventually.of_forall fun w ↦ le_of_lt (erfcx_pos w)) ?_ hinv
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
      exact le_of_lt (erfcx_lt_inv_sqrt_pi_mul hw)
    exact herfcx_atTop.comp hw_atTop
  have hrem :
      Filter.Tendsto
        (fun q : ℝ ↦ Real.exp (-x ^ 2 / (4 * D * t)) * erfcx (x / (2 * s) + q * s))
        Filter.atTop (nhds 0) := by
    have hm := herfcx_zero.const_mul (Real.exp (-x ^ 2 / (4 * D * t)))
    rwa [mul_zero] at hm
  have hsum := hrem.const_add (TauCeti.Real.erf (x / (2 * s)))
  rw [add_zero] at hsum
  exact hsum

/-- Initial condition (`t → 0⁺`): for `D > 0` and `x > 0`, `halfLineRobinSurvival q D t x → 1` as
`t → 0⁺`. -/
theorem tendsto_halfLineRobinSurvival_nhdsGT_zero
    {D x : ℝ} (hD : 0 < D) (hx : 0 < x) (q : ℝ) :
    Filter.Tendsto (fun t ↦ halfLineRobinSurvival q D t x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hsqrt_zero :
      Filter.Tendsto (fun t : ℝ ↦ Real.sqrt (D * t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ ↦ Real.sqrt (D * t)) :=
        Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
      have h0 : Real.sqrt (D * 0) = 0 := by simp
      simpa [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.sqrt_pos.mpr (mul_pos hD ht)
  have hu_atTop :
      Filter.Tendsto (fun t : ℝ ↦ x / (2 * Real.sqrt (D * t)))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have h2s :
        Filter.Tendsto (fun t : ℝ ↦ 2 * Real.sqrt (D * t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 := (tendsto_nhdsWithin_iff.mp hsqrt_zero).1.const_mul 2
        rwa [mul_zero] at h0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hD ht))
    have hinv := Filter.Tendsto.atTop_mul_const hx (tendsto_inv_nhdsGT_zero.comp h2s)
    refine hinv.congr fun t ↦ ?_
    dsimp only [Function.comp_apply]
    ring
  have herf_lim :
      Filter.Tendsto (fun t : ℝ ↦ TauCeti.Real.erf (x / (2 * Real.sqrt (D * t))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    TauCeti.Real.tendsto_erf_atTop.comp hu_atTop
  have hw_atTop :
      Filter.Tendsto (fun t : ℝ ↦ x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hqs :
        Filter.Tendsto (fun t : ℝ ↦ q * Real.sqrt (D * t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hm := (tendsto_nhdsWithin_iff.mp hsqrt_zero).1.const_mul q
      rwa [mul_zero] at hm
    exact Filter.Tendsto.atTop_add hu_atTop hqs
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have herfcx_lim :
      Filter.Tendsto (fun t : ℝ ↦ erfcx (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hinv : Filter.Tendsto (fun w : ℝ ↦ 1 / (Real.sqrt Real.pi * w)) Filter.atTop (nhds 0) := by
      have hm := tendsto_inv_atTop_zero.const_mul (Real.sqrt Real.pi)⁻¹
      rw [mul_zero] at hm
      exact hm.congr fun w ↦ by field_simp
    have herfcx_atTop : Filter.Tendsto erfcx Filter.atTop (nhds 0) := by
      refine squeeze_zero' (Eventually.of_forall fun w ↦ le_of_lt (erfcx_pos w)) ?_ hinv
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
      exact le_of_lt (erfcx_lt_inv_sqrt_pi_mul hw)
    exact herfcx_atTop.comp hw_atTop
  have hprod_lim :
      Filter.Tendsto
        (fun t : ℝ ↦
          Real.exp (-x ^ 2 / (4 * D * t)) *
            erfcx (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine squeeze_zero' ?_ ?_ herfcx_lim
    · filter_upwards [self_mem_nhdsWithin] with t _
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (erfcx_pos _))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hexp_le : Real.exp (-x ^ 2 / (4 * D * t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hden : 0 < 4 * D * t := by positivity
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hden)
      exact mul_le_of_le_one_left (le_of_lt (erfcx_pos _)) hexp_le
  have hsum := herf_lim.add hprod_lim
  rwa [add_zero] at hsum

/-- Exact long-time asymptotic of `halfLineRobinSurvival`: for `q > 0`, `D > 0`, and any `x ∈ ℝ`,
`halfLineRobinSurvival q D t x * (√π * q * √(D t)) → 1 + q * x` as `t → ∞`. -/
theorem tendsto_halfLineRobinSurvival_mul_sqrt_pi
    {q D : ℝ} (hq : 0 < q) (hD : 0 < D) (x : ℝ) :
    Filter.Tendsto
      (fun t ↦ halfLineRobinSurvival q D t x * (Real.sqrt Real.pi * q * Real.sqrt (D * t)))
      Filter.atTop (nhds (1 + q * x)) := by
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hq_ne : q ≠ 0 := ne_of_gt hq
  have hs_atTop : Filter.Tendsto (fun t : ℝ ↦ Real.sqrt (D * t)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (Filter.Tendsto.const_mul_atTop hD tendsto_id)
  have hterm1 :
      Filter.Tendsto
        (fun t : ℝ ↦
          TauCeti.Real.erf (x / (2 * Real.sqrt (D * t))) *
            (Real.sqrt Real.pi * q * Real.sqrt (D * t)))
        Filter.atTop (nhds (q * x)) := by
    by_cases hx0 : x = 0
    · subst hx0
      simp only [zero_div, TauCeti.Real.erf_zero, zero_mul, mul_zero]
      exact tendsto_const_nhds
    · have herf0 : HasDerivAt TauCeti.Real.erf (2 / Real.sqrt Real.pi) 0 := by
        simpa using TauCeti.Real.hasDerivAt_erf 0
      have hslope :
          Filter.Tendsto (fun u : ℝ ↦ TauCeti.Real.erf u / u)
            (nhdsWithin 0 {0}ᶜ) (nhds (2 / Real.sqrt Real.pi)) := by
        simpa [div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp herf0
      have hu_nhds :
          Filter.Tendsto (fun t : ℝ ↦ x / (2 * Real.sqrt (D * t)))
            Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h2s : Filter.Tendsto (fun t : ℝ ↦ 2 * Real.sqrt (D * t))
              Filter.atTop Filter.atTop :=
            Filter.Tendsto.const_mul_atTop zero_lt_two hs_atTop
          have hm := (tendsto_inv_atTop_zero.comp h2s).const_mul x
          rw [mul_zero] at hm
          exact hm.congr fun t ↦ by
            dsimp only [Function.comp_apply]
            ring
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have hs_ne : Real.sqrt (D * t) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (mul_pos hD ht))
          exact div_ne_zero hx0 (mul_ne_zero two_ne_zero hs_ne)
      have hcomp := (hslope.comp hu_nhds).mul_const (Real.sqrt Real.pi * q * x / 2)
      have hval : (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi * q * x / 2) = q * x := by
        field_simp
      rw [hval] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [Function.comp_apply]
      have hs_ne : Real.sqrt (D * t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos hD ht))
      field_simp
  have hterm2 :
      Filter.Tendsto
        (fun t : ℝ ↦
          Real.exp (-x ^ 2 / (4 * D * t)) *
            erfcx (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) *
            (Real.sqrt Real.pi * q * Real.sqrt (D * t)))
        Filter.atTop (nhds 1) := by
    have hexp_lim :
        Filter.Tendsto (fun t : ℝ ↦ Real.exp (-x ^ 2 / (4 * D * t)))
          Filter.atTop (nhds 1) := by
      have harg : Filter.Tendsto (fun t : ℝ ↦ -x ^ 2 / (4 * D * t)) Filter.atTop (nhds 0) := by
        have h4Dt : Filter.Tendsto (fun t : ℝ ↦ 4 * D * t) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop (by positivity : 0 < 4 * D) tendsto_id
        have hm := (tendsto_inv_atTop_zero.comp h4Dt).const_mul (-x ^ 2)
        rw [mul_zero] at hm
        exact hm.congr fun t ↦ by
          dsimp only [Function.comp_apply]
          ring
      have hc := (Real.continuous_exp.tendsto 0).comp harg
      rw [Real.exp_zero] at hc
      exact hc.congr fun _ ↦ rfl
    have hu_zero :
        Filter.Tendsto (fun t : ℝ ↦ x / (2 * Real.sqrt (D * t))) Filter.atTop (nhds 0) := by
      have h2s : Filter.Tendsto (fun t : ℝ ↦ 2 * Real.sqrt (D * t)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop zero_lt_two hs_atTop
      have hm := (tendsto_inv_atTop_zero.comp h2s).const_mul x
      rw [mul_zero] at hm
      exact hm.congr fun t ↦ by
        dsimp only [Function.comp_apply]
        ring
    have hw_atTop :
        Filter.Tendsto (fun t : ℝ ↦ x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t))
          Filter.atTop Filter.atTop :=
      Filter.Tendsto.add_atTop hu_zero (Filter.Tendsto.const_mul_atTop hq hs_atTop)
    have herfcx_w := tendsto_erfcx_mul_sqrt_pi.comp hw_atTop
    have hrat_lim :
        Filter.Tendsto
          (fun t : ℝ ↦
            (q * Real.sqrt (D * t)) /
              (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)))
          Filter.atTop (nhds 1) := by
      have hden_lim :
          Filter.Tendsto (fun t : ℝ ↦ x / (2 * q * D * t) + 1) Filter.atTop (nhds 1) := by
        have h2qDt : Filter.Tendsto (fun t : ℝ ↦ 2 * q * D * t) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop (by positivity : 0 < 2 * q * D) tendsto_id
        have hm := (tendsto_inv_atTop_zero.comp h2qDt).const_mul x
        rw [mul_zero] at hm
        have h1 : Filter.Tendsto (fun t : ℝ ↦ x / (2 * q * D * t)) Filter.atTop (nhds 0) :=
          hm.congr fun t ↦ by
            dsimp only [Function.comp_apply]
            ring
        simpa using h1.add_const (1 : ℝ)
      have hinv_den :
          Filter.Tendsto (fun t : ℝ ↦ (x / (2 * q * D * t) + 1)⁻¹) Filter.atTop (nhds 1) := by
        simpa using hden_lim.inv₀ one_ne_zero
      refine hinv_den.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hDt_pos : 0 < D * t := mul_pos hD ht
      have hs_ne : Real.sqrt (D * t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hDt_pos)
      have hs_sq : Real.sqrt (D * t) ^ 2 = D * t := Real.sq_sqrt (le_of_lt hDt_pos)
      have hD_ne : D ≠ 0 := ne_of_gt hD
      have ht_ne : t ≠ 0 := ne_of_gt ht
      have hrewrite :
          x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t) =
            (q * Real.sqrt (D * t)) * (x / (2 * q * D * t) + 1) := by
        calc
          x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)
            = (q * Real.sqrt (D * t)) *
                (x / (2 * q * Real.sqrt (D * t) ^ 2) + 1) := by
                field_simp
          _ = (q * Real.sqrt (D * t)) * (x / (2 * q * D * t) + 1) := by
                rw [hs_sq]
                ring
      calc
        (x / (2 * q * D * t) + 1)⁻¹
          = ((q * Real.sqrt (D * t)) * 1) /
              ((q * Real.sqrt (D * t)) * (x / (2 * q * D * t) + 1)) := by
              rw [mul_div_mul_left 1 _ (mul_ne_zero hq_ne hs_ne), one_div]
        _ = (q * Real.sqrt (D * t)) /
              (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) := by
              rw [mul_one, hrewrite]
    have hmul3 := (hexp_lim.mul herfcx_w).mul hrat_lim
    rw [mul_one, mul_one] at hmul3
    refine hmul3.congr' ?_
    filter_upwards [hw_atTop.eventually_gt_atTop (0 : ℝ)] with t hwt
    dsimp only [Function.comp_apply]
    generalize x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t) = w at hwt ⊢
    have hw_ne : w ≠ 0 := ne_of_gt hwt
    field_simp
  have hsum := hterm1.add hterm2
  rw [add_comm (q * x) 1] at hsum
  refine hsum.congr fun t ↦ ?_
  rw [halfLineRobinSurvival_def, add_mul]

/-! ### 3. Two-Dimensional Half-Plane (`n = 1`) and Quadrant (`n = 2`) Survival Solutions -/

/-- Exact 2D polar survival probability `S_q(t | r, φ) = halfLineRobinSurvival q D t (r cos φ)` in
the half-plane wedge `Ω_π = {(r, φ) : r > 0, -π / 2 < φ < π / 2}` (`n = 1`, Section 2.3,
lines 337–342). -/
noncomputable def halfPlaneRobinSurvival (q D t r φ : ℝ) : ℝ :=
  halfLineRobinSurvival q D t (r * Real.cos φ)

lemma halfPlaneRobinSurvival_def (q D t r φ : ℝ) :
    halfPlaneRobinSurvival q D t r φ = halfLineRobinSurvival q D t (r * Real.cos φ) := by
  unfold halfPlaneRobinSurvival
  rfl

/-- At the half-plane apex `r = 0`, `halfPlaneRobinSurvival q D t 0 φ = erfcx(q √(D t))`
(line 338). -/
@[simp]
theorem halfPlaneRobinSurvival_apex (q D t φ : ℝ) :
    halfPlaneRobinSurvival q D t 0 φ = erfcx (q * Real.sqrt (D * t)) := by
  simp [halfPlaneRobinSurvival_def]

private lemma polarLaplacian_comp_rcos {F F' F'' : ℝ → ℝ}
    (hF1 : ∀ x : ℝ, HasDerivAt F (F' x) x)
    (hF2 : ∀ x : ℝ, HasDerivAt F' (F'' x) x)
    {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    polarLaplacian (fun ρ ψ ↦ F (ρ * Real.cos ψ)) r φ = F'' (r * Real.cos φ) := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hd_r : ∀ ρ : ℝ,
      HasDerivAt (fun s ↦ F (s * Real.cos φ)) (F' (ρ * Real.cos φ) * Real.cos φ) ρ := by
    intro ρ
    have hlin : HasDerivAt (fun s : ℝ ↦ s * Real.cos φ) (Real.cos φ) ρ := by
      simpa using (hasDerivAt_id ρ).mul_const (Real.cos φ)
    exact (hF1 (ρ * Real.cos φ)).comp ρ hlin
  have hfn_r1 :
      (fun ρ ↦ deriv (fun s ↦ F (s * Real.cos φ)) ρ) =
        fun ρ ↦ F' (ρ * Real.cos φ) * Real.cos φ := by
    ext ρ
    exact (hd_r ρ).deriv
  have hd_r2 :
      HasDerivAt (fun ρ ↦ F' (ρ * Real.cos φ) * Real.cos φ)
        ((F'' (r * Real.cos φ) * Real.cos φ) * Real.cos φ) r := by
    have hlin : HasDerivAt (fun s : ℝ ↦ s * Real.cos φ) (Real.cos φ) r := by
      simpa using (hasDerivAt_id r).mul_const (Real.cos φ)
    exact ((hF2 (r * Real.cos φ)).comp r hlin).mul_const (Real.cos φ)
  have hd_ang : ∀ ψ : ℝ,
      HasDerivAt (fun θ ↦ F (r * Real.cos θ))
        (F' (r * Real.cos ψ) * (r * -Real.sin ψ)) ψ := by
    intro ψ
    have hcos : HasDerivAt (fun θ : ℝ ↦ r * Real.cos θ) (r * -Real.sin ψ) ψ :=
      (Real.hasDerivAt_cos ψ).const_mul r
    exact (hF1 (r * Real.cos ψ)).comp ψ hcos
  have hfn_a1 :
      (fun ψ ↦ deriv (fun θ ↦ F (r * Real.cos θ)) ψ) =
        fun ψ ↦ F' (r * Real.cos ψ) * (-r * Real.sin ψ) := by
    ext ψ
    rw [(hd_ang ψ).deriv]
    ring
  have hd_a2 :
      HasDerivAt (fun ψ ↦ F' (r * Real.cos ψ) * (-r * Real.sin ψ))
        ((F'' (r * Real.cos φ) * (r * -Real.sin φ)) * (-r * Real.sin φ) +
          F' (r * Real.cos φ) * (-r * Real.cos φ)) φ := by
    have hcos : HasDerivAt (fun θ : ℝ ↦ r * Real.cos θ) (r * -Real.sin φ) φ :=
      (Real.hasDerivAt_cos φ).const_mul r
    have hsin : HasDerivAt (fun θ : ℝ ↦ -r * Real.sin θ) (-r * Real.cos φ) φ :=
      (Real.hasDerivAt_sin φ).const_mul (-r)
    exact ((hF2 (r * Real.cos φ)).comp φ hcos).mul hsin
  rw [polarLaplacian_def, hfn_r1, hd_r2.deriv, (hd_r r).deriv, hfn_a1, hd_a2.deriv]
  have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  calc
    F'' (r * Real.cos φ) * Real.cos φ * Real.cos φ +
        1 / r * (F' (r * Real.cos φ) * Real.cos φ) +
        1 / r ^ 2 *
          (F'' (r * Real.cos φ) * (r * -Real.sin φ) * (-r * Real.sin φ) +
            F' (r * Real.cos φ) * (-r * Real.cos φ))
      = F'' (r * Real.cos φ) * (Real.cos φ ^ 2 + (r ^ 2 / r ^ 2) * Real.sin φ ^ 2) +
          F' (r * Real.cos φ) * Real.cos φ * (1 / r - r / r ^ 2) := by
        ring
    _ = F'' (r * Real.cos φ) := by
        have hr2 : r ^ 2 / r ^ 2 = 1 := div_self (pow_ne_zero 2 hr_ne)
        have hrdiff : 1 / r - r / r ^ 2 = 0 := by
          field_simp
          ring
        rw [hr2, one_mul, htrig, mul_one, hrdiff, mul_zero, add_zero]

private lemma contDiff_two_halfLineRobinSurvival {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (q : ℝ) :
    ContDiff ℝ 2 (halfLineRobinSurvival q D t) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_halfLineRobinSurvival_space hD ht q x).differentiableAt, by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_halfLineRobinSurvival_space2 hD ht q x).differentiableAt, by simp, ?_⟩
  rw [contDiff_zero]
  have hfn :
      deriv (deriv (halfLineRobinSurvival q D t)) = fun x : ℝ ↦
        q ^ 2 * Real.exp (q * x + q ^ 2 * D * t) *
            TauCeti.Real.erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) -
          q / (Real.sqrt Real.pi * Real.sqrt (D * t)) * Real.exp (-x ^ 2 / (4 * D * t)) := by
    ext x
    exact (hasDerivAt_halfLineRobinSurvival_space2 hD ht q x).deriv
  rw [hfn]
  have hlin1 : Continuous (fun x : ℝ ↦ q * x + q ^ 2 * D * t) :=
    (continuous_const.mul continuous_id).add continuous_const
  have hlin2 : Continuous (fun x : ℝ ↦ x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t)) :=
    (continuous_id.div_const _).add continuous_const
  have hterm1 : Continuous (fun x : ℝ ↦
      q ^ 2 * Real.exp (q * x + q ^ 2 * D * t) *
        TauCeti.Real.erfc (x / (2 * Real.sqrt (D * t)) + q * Real.sqrt (D * t))) :=
    (continuous_const.mul (Real.continuous_exp.comp hlin1)).mul
      (TauCeti.Real.continuous_erfc.comp hlin2)
  have hterm2 : Continuous (fun x : ℝ ↦
      q / (Real.sqrt Real.pi * Real.sqrt (D * t)) * Real.exp (-x ^ 2 / (4 * D * t))) :=
    continuous_const.mul
      (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const (4 * D * t)))
  exact hterm1.sub hterm2

/-- `halfPlaneRobinSurvival q D` is an exact classical solution of the full 2D polar wedge Robin
diffusion initial-boundary value problem `IsWedgeRobinDiffusionSolution π D q` on `Ω_π` for every
`D > 0` and `q ∈ ℝ`. -/
theorem halfPlaneRobinSurvival_isWedgeRobinDiffusionSolution
    {D : ℝ} (hD : 0 < D) (q : ℝ) :
    IsWedgeRobinDiffusionSolution Real.pi D q (halfPlaneRobinSurvival q D) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have hsmooth : ContDiff ℝ 2 (Function.uncurry (halfPlaneRobinSurvival q D t)) := by
      have hfn : Function.uncurry (halfPlaneRobinSurvival q D t) =
          halfLineRobinSurvival q D t ∘ fun p : ℝ × ℝ ↦ p.1 * Real.cos p.2 := by
        ext ⟨r, φ⟩
        exact halfPlaneRobinSurvival_def q D t r φ
      rw [hfn]
      exact (contDiff_two_halfLineRobinSurvival hD ht q).comp
        (contDiff_fst.mul contDiff_snd.cos)
    exact ⟨hsmooth.contDiffOn, hsmooth.continuous.continuousOn, fun φ _ _ ↦ by
      simp [halfPlaneRobinSurvival_apex]⟩
  · intro t r φ ht hmem
    have hr : 0 < r := hmem.1
    refine ⟨(hasDerivAt_halfLineRobinSurvival_time hD ht q (r * Real.cos φ)).differentiableAt, ?_⟩
    let F : ℝ → ℝ := halfLineRobinSurvival q D t
    let F' : ℝ → ℝ := deriv F
    let F'' : ℝ → ℝ := fun x ↦ deriv F' x
    have hF1 : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x ↦
      (hasDerivAt_halfLineRobinSurvival_space hD ht q x).differentiableAt.hasDerivAt
    have hF2 : ∀ x : ℝ, HasDerivAt F' (F'' x) x := fun x ↦
      (hasDerivAt_halfLineRobinSurvival_space2 hD ht q x).differentiableAt.hasDerivAt
    have hlap : polarLaplacian (halfPlaneRobinSurvival q D t) r φ = F'' (r * Real.cos φ) :=
      polarLaplacian_comp_rcos hF1 hF2 hr φ
    rw [hlap]
    exact halfLineRobinSurvival_heat_eq hD ht q (r * Real.cos φ)
  · intro t r ht hr
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hd_ang : ∀ ψ : ℝ,
        HasDerivAt (fun θ ↦ halfPlaneRobinSurvival q D t r θ)
          (deriv (halfLineRobinSurvival q D t) (r * Real.cos ψ) * (r * -Real.sin ψ)) ψ := by
      intro ψ
      have hcos : HasDerivAt (fun θ : ℝ ↦ r * Real.cos θ) (r * -Real.sin ψ) ψ :=
        (Real.hasDerivAt_cos ψ).const_mul r
      have hf := (hasDerivAt_halfLineRobinSurvival_space hD ht q (r * Real.cos ψ)).differentiableAt
      exact hf.hasDerivAt.comp ψ hcos
    have hbc := halfLineRobinSurvival_robin_zero hD ht q
    have hneg : -Real.pi / 2 = -(Real.pi / 2) := by ring
    refine ⟨(hd_ang (Real.pi / 2)).differentiableAt,
      by rw [hneg]; exact (hd_ang (-(Real.pi / 2))).differentiableAt, ?_, ?_⟩
    · rw [robinBoundaryUpper_def, (hd_ang (Real.pi / 2)).deriv, halfPlaneRobinSurvival_def,
        Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero]
      calc
        1 / r * (deriv (halfLineRobinSurvival q D t) 0 * (r * -1)) +
            q * halfLineRobinSurvival q D t 0
          = (r / r) * (-deriv (halfLineRobinSurvival q D t) 0) +
              q * halfLineRobinSurvival q D t 0 := by ring
        _ = 0 := by rw [div_self hr_ne, one_mul, hbc]
    · rw [robinBoundaryLower_def, hneg, (hd_ang (-(Real.pi / 2))).deriv,
        halfPlaneRobinSurvival_def, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
        Real.sin_pi_div_two, mul_zero]
      calc
        -(1 / r) * (deriv (halfLineRobinSurvival q D t) 0 * (r * -(-1))) +
            q * halfLineRobinSurvival q D t 0
          = (r / r) * (-deriv (halfLineRobinSurvival q D t) 0) +
              q * halfLineRobinSurvival q D t 0 := by ring
        _ = 0 := by rw [div_self hr_ne, one_mul, hbc]
  · intro r φ ⟨hr, hφ_low, hφ_high⟩
    have hx_pos : 0 < r * Real.cos φ :=
      mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ_high⟩)
    exact tendsto_halfLineRobinSurvival_nhdsGT_zero hD hx_pos q

/-- Full spatial long-time matched asymptotics for the half-plane (`n = 1`, `α = π`): for every
`q > 0`, `D > 0`, `r ≥ 0`, and `-π / 2 ≤ φ ≤ π / 2`, the ratio of the exact PDE survival
probability `halfPlaneRobinSurvival q D t r φ` to `matchedSurvivalAsymptotic` tends to `1` as
`t → ∞` (Eqs. (3), (14), and line 341). -/
theorem tendsto_halfPlaneRobinSurvival_div_matched
    {q D r φ : ℝ} (hq : 0 < q) (hD : 0 < D) (hr : 0 ≤ r)
    (hφ_low : -(Real.pi / 2) ≤ φ) (hφ_high : φ ≤ Real.pi / 2) :
    Filter.Tendsto
      (fun t ↦
        halfPlaneRobinSurvival q D t r φ /
          matchedSurvivalAsymptotic (Real.pi / ((1 : ℕ) : ℝ)) (exactConnectionCoeff 1)
            (exactInnerPoly 1) q D t r φ)
      Filter.atTop (nhds 1) := by
  have hx_nonneg : 0 ≤ r * Real.cos φ :=
    mul_nonneg hr (Real.cos_nonneg_of_mem_Icc ⟨hφ_low, hφ_high⟩)
  have h1qx_pos : 0 < 1 + q * (r * Real.cos φ) := by positivity
  have h1qx_ne : 1 + q * (r * Real.cos φ) ≠ 0 := ne_of_gt h1qx_pos
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hq_ne : q ≠ 0 := ne_of_gt hq
  have hlim :=
    (tendsto_halfLineRobinSurvival_mul_sqrt_pi hq hD (r * Real.cos φ)).div_const
      (1 + q * (r * Real.cos φ))
  rw [div_self h1qx_ne] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hs_pos : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr (mul_pos hD ht)
  have hs_ne : Real.sqrt (D * t) ≠ 0 := ne_of_gt hs_pos
  rw [halfPlaneRobinSurvival_def, matchedSurvivalAsymptotic_def,
    matchedPrefactor_pi_div_nat le_rfl, exactWedgePrefactor_def]
  have hpref1 :
      (2 : ℝ) ^ (2 - ((1 : ℕ) : ℝ)) / Real.pi * Real.Gamma (1 + ((1 : ℕ) : ℝ) / 2) =
        1 / Real.sqrt Real.pi := by
    have := exactWedgePrefactor_one_apex 1 0
    rwa [exactWedgePrefactor_apex] at this
  rw [hpref1, exactInnerPoly_one, wedgeExponent_pi_div_nat one_ne_zero, Nat.cast_one,
    Real.rpow_neg_one]
  field_simp

/-- Exact survival probability `S_q^{(2)}(t | r, φ)` in the quadrant wedge
`Ω_{π / 2} = {(r, φ) : r > 0, -π / 4 < φ < π / 4}` (`n = 2`), obtained by rotating the quadrant
onto `{x_1 > 0, x_2 > 0}` with `x_1 = r (cos φ - sin φ) / √2` and `x_2 = r (cos φ + sin φ) / √2`
and taking the product of the two independent 1D Robin survival probabilities (Section 2.3,
lines 342–345). -/
noncomputable def quadrantRobinSurvival (q D t r φ : ℝ) : ℝ :=
  halfLineRobinSurvival q D t (r * (Real.cos φ - Real.sin φ) / Real.sqrt 2) *
    halfLineRobinSurvival q D t (r * (Real.cos φ + Real.sin φ) / Real.sqrt 2)

lemma quadrantRobinSurvival_def (q D t r φ : ℝ) :
    quadrantRobinSurvival q D t r φ =
      halfLineRobinSurvival q D t (r * (Real.cos φ - Real.sin φ) / Real.sqrt 2) *
        halfLineRobinSurvival q D t (r * (Real.cos φ + Real.sin φ) / Real.sqrt 2) := by
  unfold quadrantRobinSurvival
  rfl

/-- At the quadrant apex `r = 0`, `quadrantRobinSurvival q D t 0 φ = [erfcx(q √(D t))]^2`
(Section 2.3, lines 343–344). -/
@[simp]
theorem quadrantRobinSurvival_apex (q D t φ : ℝ) :
    quadrantRobinSurvival q D t 0 φ = erfcx (q * Real.sqrt (D * t)) ^ 2 := by
  rw [quadrantRobinSurvival_def]
  simp [sq]

private lemma cos_add_pi_div_four (φ : ℝ) :
    Real.cos (φ + Real.pi / 4) = (Real.cos φ - Real.sin φ) / Real.sqrt 2 := by
  rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
  field_simp
  ring_nf
  rw [hsq]
  ring

private lemma cos_sub_pi_div_four (φ : ℝ) :
    Real.cos (φ - Real.pi / 4) = (Real.cos φ + Real.sin φ) / Real.sqrt 2 := by
  rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
  field_simp
  ring_nf
  rw [hsq]
  ring

private lemma quadrant_x1_eq (r φ : ℝ) :
    r * (Real.cos φ - Real.sin φ) / Real.sqrt 2 = r * Real.cos (φ + Real.pi / 4) := by
  rw [mul_div_assoc, cos_add_pi_div_four]

private lemma quadrant_x2_eq (r φ : ℝ) :
    r * (Real.cos φ + Real.sin φ) / Real.sqrt 2 = r * Real.cos (φ - Real.pi / 4) := by
  rw [mul_div_assoc, cos_sub_pi_div_four]

private lemma hasDerivAt_comp_rcos_shift_rad {F F' : ℝ → ℝ}
    (hF1 : ∀ x : ℝ, HasDerivAt F (F' x) x) (φ a ρ : ℝ) :
    HasDerivAt (fun s ↦ F (s * Real.cos (φ + a)))
      (F' (ρ * Real.cos (φ + a)) * Real.cos (φ + a)) ρ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s * Real.cos (φ + a)) (Real.cos (φ + a)) ρ := by
    simpa using (hasDerivAt_id ρ).mul_const (Real.cos (φ + a))
  exact (hF1 (ρ * Real.cos (φ + a))).comp ρ hlin

private lemma hasDerivAt_comp_rcos_shift_rad2 {F' F'' : ℝ → ℝ}
    (hF2 : ∀ x : ℝ, HasDerivAt F' (F'' x) x) (φ a r : ℝ) :
    HasDerivAt (fun ρ ↦ F' (ρ * Real.cos (φ + a)) * Real.cos (φ + a))
      (F'' (r * Real.cos (φ + a)) * Real.cos (φ + a) * Real.cos (φ + a)) r := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s * Real.cos (φ + a)) (Real.cos (φ + a)) r := by
    simpa using (hasDerivAt_id r).mul_const (Real.cos (φ + a))
  exact ((hF2 (r * Real.cos (φ + a))).comp r hlin).mul_const (Real.cos (φ + a))

private lemma hasDerivAt_comp_rcos_shift_ang {F F' : ℝ → ℝ}
    (hF1 : ∀ x : ℝ, HasDerivAt F (F' x) x) (r a ψ : ℝ) :
    HasDerivAt (fun θ ↦ F (r * Real.cos (θ + a)))
      (F' (r * Real.cos (ψ + a)) * (-r * Real.sin (ψ + a))) ψ := by
  have hadd : HasDerivAt (fun θ : ℝ ↦ θ + a) 1 ψ := (hasDerivAt_id ψ).add_const a
  have hcos : HasDerivAt (fun θ : ℝ ↦ r * Real.cos (θ + a)) (-r * Real.sin (ψ + a)) ψ := by
    refine ((Real.hasDerivAt_cos (ψ + a)).comp ψ hadd |>.const_mul r).congr_deriv ?_
    ring
  exact (hF1 (r * Real.cos (ψ + a))).comp ψ hcos

private lemma hasDerivAt_comp_rcos_shift_ang2 {F' F'' : ℝ → ℝ}
    (hF2 : ∀ x : ℝ, HasDerivAt F' (F'' x) x) (r a φ : ℝ) :
    HasDerivAt (fun ψ ↦ F' (r * Real.cos (ψ + a)) * (-r * Real.sin (ψ + a)))
      (F'' (r * Real.cos (φ + a)) * (-r * Real.sin (φ + a)) * (-r * Real.sin (φ + a)) +
        F' (r * Real.cos (φ + a)) * (-r * Real.cos (φ + a))) φ := by
  have hadd : HasDerivAt (fun θ : ℝ ↦ θ + a) 1 φ := (hasDerivAt_id φ).add_const a
  have hcos : HasDerivAt (fun θ : ℝ ↦ r * Real.cos (θ + a)) (-r * Real.sin (φ + a)) φ := by
    refine ((Real.hasDerivAt_cos (φ + a)).comp φ hadd |>.const_mul r).congr_deriv ?_
    ring
  have hsin : HasDerivAt (fun θ : ℝ ↦ -r * Real.sin (θ + a)) (-r * Real.cos (φ + a)) φ := by
    refine ((Real.hasDerivAt_sin (φ + a)).comp φ hadd |>.const_mul (-r)).congr_deriv ?_
    ring
  exact ((hF2 (r * Real.cos (φ + a))).comp φ hcos).mul hsin

private lemma polarLaplacian_mul_ortho {F₁ F₁' F₁'' F₂ F₂' F₂'' : ℝ → ℝ}
    (h1_1 : ∀ x : ℝ, HasDerivAt F₁ (F₁' x) x)
    (h1_2 : ∀ x : ℝ, HasDerivAt F₁' (F₁'' x) x)
    (h2_1 : ∀ x : ℝ, HasDerivAt F₂ (F₂' x) x)
    (h2_2 : ∀ x : ℝ, HasDerivAt F₂' (F₂'' x) x)
    {a b : ℝ} (hcos : Real.cos (a - b) = 0)
    {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    polarLaplacian
        (fun ρ ψ ↦ F₁ (ρ * Real.cos (ψ + a)) * F₂ (ρ * Real.cos (ψ + b))) r φ =
      F₁'' (r * Real.cos (φ + a)) * F₂ (r * Real.cos (φ + b)) +
        F₁ (r * Real.cos (φ + a)) * F₂'' (r * Real.cos (φ + b)) := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hd_r : ∀ ρ : ℝ,
      HasDerivAt (fun s ↦ F₁ (s * Real.cos (φ + a)) * F₂ (s * Real.cos (φ + b)))
        (F₁' (ρ * Real.cos (φ + a)) * Real.cos (φ + a) * F₂ (ρ * Real.cos (φ + b)) +
          F₁ (ρ * Real.cos (φ + a)) *
            (F₂' (ρ * Real.cos (φ + b)) * Real.cos (φ + b))) ρ := fun ρ ↦
    (hasDerivAt_comp_rcos_shift_rad h1_1 φ a ρ).mul
      (hasDerivAt_comp_rcos_shift_rad h2_1 φ b ρ)
  have hfn_r1 :
      (fun ρ ↦ deriv (fun s ↦ F₁ (s * Real.cos (φ + a)) * F₂ (s * Real.cos (φ + b))) ρ) =
        fun ρ ↦ F₁' (ρ * Real.cos (φ + a)) * Real.cos (φ + a) * F₂ (ρ * Real.cos (φ + b)) +
          F₁ (ρ * Real.cos (φ + a)) *
            (F₂' (ρ * Real.cos (φ + b)) * Real.cos (φ + b)) := by
    ext ρ
    exact (hd_r ρ).deriv
  have hd_r2 :
      HasDerivAt
        (fun ρ ↦
          F₁' (ρ * Real.cos (φ + a)) * Real.cos (φ + a) * F₂ (ρ * Real.cos (φ + b)) +
            F₁ (ρ * Real.cos (φ + a)) *
              (F₂' (ρ * Real.cos (φ + b)) * Real.cos (φ + b)))
        ((F₁'' (r * Real.cos (φ + a)) * Real.cos (φ + a) * Real.cos (φ + a) *
            F₂ (r * Real.cos (φ + b)) +
          F₁' (r * Real.cos (φ + a)) * Real.cos (φ + a) *
            (F₂' (r * Real.cos (φ + b)) * Real.cos (φ + b))) +
          (F₁' (r * Real.cos (φ + a)) * Real.cos (φ + a) *
              (F₂' (r * Real.cos (φ + b)) * Real.cos (φ + b)) +
            F₁ (r * Real.cos (φ + a)) *
              (F₂'' (r * Real.cos (φ + b)) * Real.cos (φ + b) * Real.cos (φ + b)))) r :=
    ((hasDerivAt_comp_rcos_shift_rad2 h1_2 φ a r).mul
        (hasDerivAt_comp_rcos_shift_rad h2_1 φ b r)).add
      ((hasDerivAt_comp_rcos_shift_rad h1_1 φ a r).mul
        (hasDerivAt_comp_rcos_shift_rad2 h2_2 φ b r))
  have hd_a : ∀ ψ : ℝ,
      HasDerivAt (fun θ ↦ F₁ (r * Real.cos (θ + a)) * F₂ (r * Real.cos (θ + b)))
        (F₁' (r * Real.cos (ψ + a)) * (-r * Real.sin (ψ + a)) * F₂ (r * Real.cos (ψ + b)) +
          F₁ (r * Real.cos (ψ + a)) *
            (F₂' (r * Real.cos (ψ + b)) * (-r * Real.sin (ψ + b)))) ψ := fun ψ ↦
    (hasDerivAt_comp_rcos_shift_ang h1_1 r a ψ).mul
      (hasDerivAt_comp_rcos_shift_ang h2_1 r b ψ)
  have hfn_a1 :
      (fun ψ ↦ deriv (fun θ ↦ F₁ (r * Real.cos (θ + a)) * F₂ (r * Real.cos (θ + b))) ψ) =
        fun ψ ↦
          F₁' (r * Real.cos (ψ + a)) * (-r * Real.sin (ψ + a)) * F₂ (r * Real.cos (ψ + b)) +
            F₁ (r * Real.cos (ψ + a)) *
              (F₂' (r * Real.cos (ψ + b)) * (-r * Real.sin (ψ + b))) := by
    ext ψ
    exact (hd_a ψ).deriv
  have hd_a2 :
      HasDerivAt
        (fun ψ ↦
          F₁' (r * Real.cos (ψ + a)) * (-r * Real.sin (ψ + a)) * F₂ (r * Real.cos (ψ + b)) +
            F₁ (r * Real.cos (ψ + a)) *
              (F₂' (r * Real.cos (ψ + b)) * (-r * Real.sin (ψ + b))))
        (((F₁'' (r * Real.cos (φ + a)) * (-r * Real.sin (φ + a)) * (-r * Real.sin (φ + a)) +
              F₁' (r * Real.cos (φ + a)) * (-r * Real.cos (φ + a))) *
            F₂ (r * Real.cos (φ + b)) +
          F₁' (r * Real.cos (φ + a)) * (-r * Real.sin (φ + a)) *
            (F₂' (r * Real.cos (φ + b)) * (-r * Real.sin (φ + b)))) +
          (F₁' (r * Real.cos (φ + a)) * (-r * Real.sin (φ + a)) *
              (F₂' (r * Real.cos (φ + b)) * (-r * Real.sin (φ + b))) +
            F₁ (r * Real.cos (φ + a)) *
              (F₂'' (r * Real.cos (φ + b)) * (-r * Real.sin (φ + b)) * (-r * Real.sin (φ + b)) +
                F₂' (r * Real.cos (φ + b)) * (-r * Real.cos (φ + b))))) φ :=
    ((hasDerivAt_comp_rcos_shift_ang2 h1_2 r a φ).mul
        (hasDerivAt_comp_rcos_shift_ang h2_1 r b φ)).add
      ((hasDerivAt_comp_rcos_shift_ang h1_1 r a φ).mul
        (hasDerivAt_comp_rcos_shift_ang2 h2_2 r b φ))
  rw [polarLaplacian_def, hfn_r1, hd_r2.deriv, (hd_r r).deriv, hfn_a1, hd_a2.deriv]
  have htrig1 : Real.cos (φ + a) ^ 2 + Real.sin (φ + a) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (φ + a)
  have htrig2 : Real.cos (φ + b) ^ 2 + Real.sin (φ + b) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (φ + b)
  have hcross :
      Real.cos (φ + a) * Real.cos (φ + b) + Real.sin (φ + a) * Real.sin (φ + b) = 0 := by
    rw [← Real.cos_sub]
    simpa [add_sub_add_left_eq_sub] using hcos
  trans F₁'' (r * Real.cos (φ + a)) * F₂ (r * Real.cos (φ + b)) *
      (Real.cos (φ + a) ^ 2 + Real.sin (φ + a) ^ 2) +
    F₁ (r * Real.cos (φ + a)) * F₂'' (r * Real.cos (φ + b)) *
      (Real.cos (φ + b) ^ 2 + Real.sin (φ + b) ^ 2) +
    2 * F₁' (r * Real.cos (φ + a)) * F₂' (r * Real.cos (φ + b)) *
      (Real.cos (φ + a) * Real.cos (φ + b) + Real.sin (φ + a) * Real.sin (φ + b))
  · field_simp
    ring
  · rw [htrig1, htrig2, hcross]
    ring

/-- `quadrantRobinSurvival q D` is an exact classical solution of the full 2D polar wedge Robin
diffusion initial-boundary value problem `IsWedgeRobinDiffusionSolution (π / 2) D q` on
`Ω_{π / 2}` for every `D > 0` and `q ∈ ℝ` (Section 2.3, lines 342–345). -/
theorem quadrantRobinSurvival_isWedgeRobinDiffusionSolution
    {D : ℝ} (hD : 0 < D) (q : ℝ) :
    IsWedgeRobinDiffusionSolution (Real.pi / 2) D q (quadrantRobinSurvival q D) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have hsmooth : ContDiff ℝ 2 (Function.uncurry (quadrantRobinSurvival q D t)) := by
      have hfn : Function.uncurry (quadrantRobinSurvival q D t) =
          fun p : ℝ × ℝ ↦
            halfLineRobinSurvival q D t (p.1 * (Real.cos p.2 - Real.sin p.2) / Real.sqrt 2) *
              halfLineRobinSurvival q D t
                (p.1 * (Real.cos p.2 + Real.sin p.2) / Real.sqrt 2) := by
        ext ⟨r, φ⟩
        exact quadrantRobinSurvival_def q D t r φ
      rw [hfn]
      have h1 : ContDiff ℝ 2
          (fun p : ℝ × ℝ ↦
            halfLineRobinSurvival q D t (p.1 * (Real.cos p.2 - Real.sin p.2) / Real.sqrt 2)) :=
        (contDiff_two_halfLineRobinSurvival hD ht q).comp
          ((contDiff_fst.mul (contDiff_snd.cos.sub contDiff_snd.sin)).div_const (Real.sqrt 2))
      have h2 : ContDiff ℝ 2
          (fun p : ℝ × ℝ ↦
            halfLineRobinSurvival q D t (p.1 * (Real.cos p.2 + Real.sin p.2) / Real.sqrt 2)) :=
        (contDiff_two_halfLineRobinSurvival hD ht q).comp
          ((contDiff_fst.mul (contDiff_snd.cos.add contDiff_snd.sin)).div_const (Real.sqrt 2))
      exact h1.mul h2
    exact ⟨hsmooth.contDiffOn, hsmooth.continuous.continuousOn, fun φ _ _ ↦ by
      simp [quadrantRobinSurvival_apex]⟩
  · intro t r φ ht hmem
    have hr : 0 < r := hmem.1
    let x₁ : ℝ := r * Real.cos (φ + Real.pi / 4)
    let x₂ : ℝ := r * Real.cos (φ - Real.pi / 4)
    have hfn_t : (fun s ↦ quadrantRobinSurvival q D s r φ) =
        fun s ↦ halfLineRobinSurvival q D s x₁ * halfLineRobinSurvival q D s x₂ := by
      ext s
      rw [quadrantRobinSurvival_def, quadrant_x1_eq, quadrant_x2_eq]
    have hd1 := hasDerivAt_halfLineRobinSurvival_time hD ht q x₁
    have hd2 := hasDerivAt_halfLineRobinSurvival_time hD ht q x₂
    have hprod_diff : DifferentiableAt ℝ (fun s ↦ quadrantRobinSurvival q D s r φ) t := by
      rw [hfn_t]
      exact hd1.differentiableAt.mul hd2.differentiableAt
    refine ⟨hprod_diff, ?_⟩
    have hderiv_t :
        deriv (fun s ↦ quadrantRobinSurvival q D s r φ) t =
          deriv (fun s ↦ halfLineRobinSurvival q D s x₁) t * halfLineRobinSurvival q D t x₂ +
            halfLineRobinSurvival q D t x₁ * deriv (fun s ↦ halfLineRobinSurvival q D s x₂) t := by
      rw [hfn_t]
      exact (hd1.differentiableAt.hasDerivAt.mul hd2.differentiableAt.hasDerivAt).deriv
    let F : ℝ → ℝ := halfLineRobinSurvival q D t
    let F' : ℝ → ℝ := deriv F
    let F'' : ℝ → ℝ := fun x ↦ deriv F' x
    have hF1 : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x ↦
      (hasDerivAt_halfLineRobinSurvival_space hD ht q x).differentiableAt.hasDerivAt
    have hF2 : ∀ x : ℝ, HasDerivAt F' (F'' x) x := fun x ↦
      (hasDerivAt_halfLineRobinSurvival_space2 hD ht q x).differentiableAt.hasDerivAt
    have hfn_space :
        quadrantRobinSurvival q D t = fun ρ ψ ↦
          F (ρ * Real.cos (ψ + Real.pi / 4)) * F (ρ * Real.cos (ψ + -(Real.pi / 4))) := by
      ext ρ ψ
      rw [quadrantRobinSurvival_def, quadrant_x1_eq, quadrant_x2_eq, sub_eq_add_neg]
    have hcos_ortho : Real.cos (Real.pi / 4 - -(Real.pi / 4)) = 0 := by
      have harg : Real.pi / 4 - -(Real.pi / 4) = Real.pi / 2 := by ring
      rw [harg, Real.cos_pi_div_two]
    have hlap :
        polarLaplacian (quadrantRobinSurvival q D t) r φ =
          F'' x₁ * F x₂ + F x₁ * F'' x₂ := by
      rw [hfn_space]
      simpa [x₁, x₂, sub_eq_add_neg] using
        polarLaplacian_mul_ortho hF1 hF2 hF1 hF2 hcos_ortho hr φ
    rw [hderiv_t, hlap, halfLineRobinSurvival_heat_eq hD ht q x₁,
      halfLineRobinSurvival_heat_eq hD ht q x₂]
    dsimp only [F, F', F'']
    ring
  · intro t r ht hr
    have hr_ne : r ≠ 0 := ne_of_gt hr
    let F : ℝ → ℝ := halfLineRobinSurvival q D t
    let F' : ℝ → ℝ := deriv F
    have hF1 : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x ↦
      (hasDerivAt_halfLineRobinSurvival_space hD ht q x).differentiableAt.hasDerivAt
    have hfn_ang : (fun θ ↦ quadrantRobinSurvival q D t r θ) = fun θ ↦
        F (r * Real.cos (θ + Real.pi / 4)) * F (r * Real.cos (θ + -(Real.pi / 4))) := by
      ext θ
      rw [quadrantRobinSurvival_def, quadrant_x1_eq, quadrant_x2_eq, sub_eq_add_neg]
    have hd_ang : ∀ ψ : ℝ,
        HasDerivAt (fun θ ↦ quadrantRobinSurvival q D t r θ)
          (F' (r * Real.cos (ψ + Real.pi / 4)) * (-r * Real.sin (ψ + Real.pi / 4)) *
              F (r * Real.cos (ψ + -(Real.pi / 4))) +
            F (r * Real.cos (ψ + Real.pi / 4)) *
              (F' (r * Real.cos (ψ + -(Real.pi / 4))) *
                (-r * Real.sin (ψ + -(Real.pi / 4))))) ψ := by
      intro ψ
      rw [hfn_ang]
      exact (hasDerivAt_comp_rcos_shift_ang hF1 r (Real.pi / 4) ψ).mul
        (hasDerivAt_comp_rcos_shift_ang hF1 r (-(Real.pi / 4)) ψ)
    have hbc := halfLineRobinSurvival_robin_zero hD ht q
    have hup_add : Real.pi / 2 / 2 + Real.pi / 4 = Real.pi / 2 := by ring
    have hup_sub : Real.pi / 2 / 2 + -(Real.pi / 4) = 0 := by ring
    have hlo_add : -(Real.pi / 2) / 2 + Real.pi / 4 = 0 := by ring
    have hlo_sub : -(Real.pi / 2) / 2 + -(Real.pi / 4) = -(Real.pi / 2) := by ring
    refine ⟨(hd_ang (Real.pi / 2 / 2)).differentiableAt,
      (hd_ang (-(Real.pi / 2) / 2)).differentiableAt, ?_, ?_⟩
    · rw [robinBoundaryUpper_def, (hd_ang (Real.pi / 2 / 2)).deriv,
        congrFun hfn_ang (Real.pi / 2 / 2), hup_add, hup_sub, Real.cos_pi_div_two,
        Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
      simp only [mul_zero, mul_one]
      trans (-F' 0 + q * F 0) * F r
      · field_simp
        ring
      · rw [hbc, zero_mul]
    · rw [robinBoundaryLower_def, (hd_ang (-(Real.pi / 2) / 2)).deriv,
        congrFun hfn_ang (-(Real.pi / 2) / 2), hlo_add, hlo_sub, Real.cos_zero,
        Real.sin_zero, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
      simp only [mul_zero, mul_one]
      trans F r * (-F' 0 + q * F 0)
      · field_simp
        ring
      · rw [hbc, mul_zero]
  · intro r φ ⟨hr, hφ_low, hφ_high⟩
    have hx1_pos : 0 < r * (Real.cos φ - Real.sin φ) / Real.sqrt 2 := by
      rw [quadrant_x1_eq]
      exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    have hx2_pos : 0 < r * (Real.cos φ + Real.sin φ) / Real.sqrt 2 := by
      rw [quadrant_x2_eq]
      exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    have h1 := tendsto_halfLineRobinSurvival_nhdsGT_zero hD hx1_pos q
    have h2 := tendsto_halfLineRobinSurvival_nhdsGT_zero hD hx2_pos q
    simpa [quadrantRobinSurvival_def] using h1.mul h2

/-- Algebraic Cartesian factorization of the quadrant inner harmonic polynomial `u_2(q r, φ)` into
the product `(1 + q x_1)(1 + q x_2)` of the two rotated 1D Robin linear factors. -/
theorem exactInnerPoly_two_eq_cartesian_prod (q r φ : ℝ) :
    exactInnerPoly 2 (q * r) φ =
      (1 + q * (r * (Real.cos φ - Real.sin φ) / Real.sqrt 2)) *
        (1 + q * (r * (Real.cos φ + Real.sin φ) / Real.sqrt 2)) := by
  rw [exactInnerPoly_two, Real.cos_two_mul']
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpow3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, hsq2]
  have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
  field_simp
  ring_nf
  rw [hpow3, hsq2]
  ring

/-- Full spatial long-time matched asymptotics for the quadrant (`n = 2`, `α = π / 2`): for every
`q > 0`, `D > 0`, `r ≥ 0`, and `-π / 4 ≤ φ ≤ π / 4`, the ratio of the exact quadrant survival
probability `quadrantRobinSurvival q D t r φ` to `matchedSurvivalAsymptotic` tends to `1` as
`t → ∞` (Eqs. (3), (14), and lines 343–345). -/
theorem tendsto_quadrantRobinSurvival_div_matched
    {q D r φ : ℝ} (hq : 0 < q) (hD : 0 < D) (hr : 0 ≤ r)
    (hφ_low : -(Real.pi / 4) ≤ φ) (hφ_high : φ ≤ Real.pi / 4) :
    Filter.Tendsto
      (fun t ↦
        quadrantRobinSurvival q D t r φ /
          matchedSurvivalAsymptotic (Real.pi / ((2 : ℕ) : ℝ)) (exactConnectionCoeff 2)
            (exactInnerPoly 2) q D t r φ)
      Filter.atTop (nhds 1) := by
  set x₁ : ℝ := r * (Real.cos φ - Real.sin φ) / Real.sqrt 2
  set x₂ : ℝ := r * (Real.cos φ + Real.sin φ) / Real.sqrt 2
  have hx1_nonneg : 0 ≤ x₁ := by
    have hangle : Real.cos (φ + Real.pi / 4) =
        (Real.cos φ - Real.sin φ) / Real.sqrt 2 := by
      rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
      field_simp
      ring_nf
      rw [hsq]
      ring
    have hcos_nonneg : 0 ≤ Real.cos (φ + Real.pi / 4) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    dsimp only [x₁]
    rw [mul_div_assoc, ← hangle]
    exact mul_nonneg hr hcos_nonneg
  have hx2_nonneg : 0 ≤ x₂ := by
    have hangle : Real.cos (φ - Real.pi / 4) =
        (Real.cos φ + Real.sin φ) / Real.sqrt 2 := by
      rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
      field_simp
      ring_nf
      rw [hsq]
      ring
    have hcos_nonneg : 0 ≤ Real.cos (φ - Real.pi / 4) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    dsimp only [x₂]
    rw [mul_div_assoc, ← hangle]
    exact mul_nonneg hr hcos_nonneg
  have h1x1_ne : 1 + q * x₁ ≠ 0 := ne_of_gt (by positivity)
  have h1x2_ne : 1 + q * x₂ ≠ 0 := ne_of_gt (by positivity)
  have hprod_ne : (1 + q * x₁) * (1 + q * x₂) ≠ 0 := mul_ne_zero h1x1_ne h1x2_ne
  have hlim1 := tendsto_halfLineRobinSurvival_mul_sqrt_pi hq hD x₁
  have hlim2 := tendsto_halfLineRobinSurvival_mul_sqrt_pi hq hD x₂
  have hlim := (hlim1.mul hlim2).div_const ((1 + q * x₁) * (1 + q * x₂))
  rw [div_self hprod_ne] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hDt_pos : 0 < D * t := mul_pos hD ht
  have hs_pos : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr hDt_pos
  have hs_ne : Real.sqrt (D * t) ≠ 0 := ne_of_gt hs_pos
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_nonneg
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hq_ne : q ≠ 0 := ne_of_gt hq
  have hpref2 :
      (2 : ℝ) ^ (2 - ((2 : ℕ) : ℝ)) / Real.pi * Real.Gamma (1 + ((2 : ℕ) : ℝ) / 2) =
        1 / Real.pi := by
    have := exactWedgePrefactor_two_apex 1 0
    rwa [exactWedgePrefactor_apex] at this
  rw [quadrantRobinSurvival_def, matchedSurvivalAsymptotic_def,
    matchedPrefactor_pi_div_nat (by omega), exactWedgePrefactor_def, hpref2,
    exactInnerPoly_two_eq_cartesian_prod, wedgeExponent_pi_div_nat (by omega),
    Real.rpow_neg (le_of_lt (mul_pos hq hs_pos)), Real.rpow_natCast]
  change (halfLineRobinSurvival q D t x₁ * (Real.sqrt Real.pi * q * Real.sqrt (D * t)) *
      (halfLineRobinSurvival q D t x₂ * (Real.sqrt Real.pi * q * Real.sqrt (D * t)))) /
      ((1 + q * x₁) * (1 + q * x₂)) =
    (halfLineRobinSurvival q D t x₁ * halfLineRobinSurvival q D t x₂) /
      (1 / Real.pi * ((1 + q * x₁) * (1 + q * x₂)) * ((q * Real.sqrt (D * t)) ^ 2)⁻¹)
  calc
    (halfLineRobinSurvival q D t x₁ * (Real.sqrt Real.pi * q * Real.sqrt (D * t)) *
        (halfLineRobinSurvival q D t x₂ * (Real.sqrt Real.pi * q * Real.sqrt (D * t)))) /
        ((1 + q * x₁) * (1 + q * x₂))
      = (halfLineRobinSurvival q D t x₁ * halfLineRobinSurvival q D t x₂) *
          ((Real.sqrt Real.pi * Real.sqrt Real.pi) * (q * Real.sqrt (D * t)) ^ 2) /
          ((1 + q * x₁) * (1 + q * x₂)) := by ring
    _ = (halfLineRobinSurvival q D t x₁ * halfLineRobinSurvival q D t x₂) /
          (1 / Real.pi * ((1 + q * x₁) * (1 + q * x₂)) *
            ((q * Real.sqrt (D * t)) ^ 2)⁻¹) := by
          rw [hpi_sq]
          field_simp

/-- Quadrant apex check (`n = 2`, line 344): `[erfcx(q √(D t))]^2 * (π q^2 D t) → 1` as `t → ∞`. -/
theorem tendsto_quadrantRobinSurvival_apex_div_matched
    {q D : ℝ} (hq : 0 < q) (hD : 0 < D) :
    Filter.Tendsto
      (fun t ↦ erfcx (q * Real.sqrt (D * t)) ^ 2 * (Real.pi * q ^ 2 * D * t))
      Filter.atTop (nhds 1) := by
  have h0_low : -(Real.pi / 4) ≤ (0 : ℝ) := by linarith [Real.pi_pos]
  have h0_high : (0 : ℝ) ≤ Real.pi / 4 := by linarith [Real.pi_pos]
  have hlim := tendsto_quadrantRobinSurvival_div_matched hq hD le_rfl h0_low h0_high
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hDt_pos : 0 < D * t := mul_pos hD ht
  have hs_pos : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr hDt_pos
  have hs_sq : Real.sqrt (D * t) ^ 2 = D * t := Real.sq_sqrt (le_of_lt hDt_pos)
  rw [quadrantRobinSurvival_apex, matchedSurvivalAsymptotic_def,
    matchedPrefactor_pi_div_nat (by omega), exactWedgePrefactor_two_apex,
    wedgeExponent_pi_div_nat (by omega), Real.rpow_neg (le_of_lt (mul_pos hq hs_pos)),
    Real.rpow_natCast, mul_pow, hs_sq]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hq_ne : q ≠ 0 := ne_of_gt hq
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have ht_ne : t ≠ 0 := ne_of_gt ht
  field_simp

end Papers.arxiv_2609_02665
