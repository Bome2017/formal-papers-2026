module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip J. Elias, Qiyu Sun, Nader Motee,
   "From Hamilton-Jacobi-Bellman to Riccati via Carleman: The Scalar Case", arXiv:2610.04873
   (v1), https://arxiv.org/abs/2610.04873. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2610_04873.CarlemanRecursion
public import Papers.arxiv_2610_04873.ClosedForm
public import Papers.arxiv_2610_04873.Stability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Polynomial

/-!
# Section 5, Example 3: Fast-Intermediate Glycolysis Model

This module formalizes Section 5, Example 3 of Philip J. Elias, Qiyu Sun, and Nader Motee,
*From Hamilton--Jacobi--Bellman to Riccati via Carleman: The Scalar Case* (`arXiv:2610.04873v1`,
`2026-10-04`), under standard Lean axioms.

The autocatalytic glycolysis model with PFK enzyme activity `u` and ATP concentration `y > 0`
is governed by `ẏ = u γ(y) - c` with `γ(y) = 2 y^a / (1 + y^(2h))` and `c > 0`. Shifting
around equilibrium `x = y - 1`, `u = c + v` gives `f(x) = c (γ(1 + x) - 1)`, `g(x) = γ(1 + x)`,
and `q(x) = w x^2` (`w > 0`). We prove the standing assumptions, closed-form HJB control and
global exponential ATP recovery from any `y(0) > 0`, existence and uniqueness of the unstable
equilibrium `y_u ∈ (0, 1)` for `0 < a < h` (including the Figure 3 parameters `a = 1, h = 2`),
low-ATP blowup as `y → 0⁺`, and finite-time failure of every bounded polynomial controller—and
hence every finite Carleman truncation `u_N = c + v_N` and LQR (`N = 1`)—near `y = 0`.

## Main declarations

* `Papers.«arxiv-2610.04873».glycoGamma`, `glycoF`, `glycoG`, `glycoQ`, `glycoS`,
  `glycoOptimalControl`: glycolysis model functions and closed-form optimal feedback.
* `Papers.«arxiv-2610.04873».hamDelta_glyco`, `glyco_detectable`: standing assumptions and
  linearized Hamiltonian discriminant `Δ = c^2 (a - h)^2 + w / r > 0`.
* `Papers.«arxiv-2610.04873».c_add_hjbOptimalControl_eq_glyco`, `glyco_optimal_recovery`:
  exact equivalence with `hjbOptimalControl` and global exponential recovery from `y(0) > 0`.
* `Papers.«arxiv-2610.04873».glyco_unstable_equilibrium_exists_unique`,
  `glyco_fig3_equilibrium`: unstable equilibrium `y_u ∈ (0, 1)` and Figure 3 verification.
* `Papers.«arxiv-2610.04873».tendsto_glycoOptimalControl_nhdsGT_zero`,
  `glyco_polynomial_feedback_failure`, `glycoTruncControl`,
  `glyco_carleman_truncation_failure`, `glyco_lqr_truncation_failure`: low-ATP blowup and
  finite-time drop of bounded polynomial, Carleman-truncated, and LQR (`N = 1`) controllers.

## Source correspondence

* `root.tex`, Section 5, Example 3 (lines 840–857) and
  Figure `\ref{fig:example_3}`.

## Formalization notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2610_04873

section Definitions

/-- ATP production factor `γ(y) = 2 y^a / (1 + y^(2h))` per unit PFK activity. -/
noncomputable def glycoGamma (a h y : ℝ) : ℝ := 2 * y ^ a / (1 + y ^ (2 * h))

theorem glycoGamma_def (a h y : ℝ) :
    glycoGamma a h y = 2 * y ^ a / (1 + y ^ (2 * h)) := (rfl)

/-- Shifted glycolysis drift `f(x) = c (γ(1 + x) - 1)` around equilibrium `y = 1`. -/
noncomputable def glycoF (a h c x : ℝ) : ℝ := c * (glycoGamma a h (1 + x) - 1)

theorem glycoF_def (a h c x : ℝ) :
    glycoF a h c x = c * (glycoGamma a h (1 + x) - 1) := (rfl)

/-- Shifted glycolysis input coefficient `g(x) = γ(1 + x)`. -/
noncomputable def glycoG (a h x : ℝ) : ℝ := glycoGamma a h (1 + x)

theorem glycoG_def (a h x : ℝ) : glycoG a h x = glycoGamma a h (1 + x) := (rfl)

/-- Quadratic state cost `q(x) = w x^2`. -/
def glycoQ (w x : ℝ) : ℝ := w * x ^ 2

theorem glycoQ_def (w x : ℝ) : glycoQ w x = w * x ^ 2 := (rfl)

/-- Optimal-control radical `S(y) = √(f(y - 1)^2 + (w / r) γ(y)^2 (y - 1)^2)`. -/
noncomputable def glycoS (a h c w r y : ℝ) : ℝ :=
  Real.sqrt (glycoF a h c (y - 1) ^ 2 + (w / r) * glycoGamma a h y ^ 2 * (y - 1) ^ 2)

theorem glycoS_def (a h c w r y : ℝ) :
    glycoS a h c w r y =
      Real.sqrt (glycoF a h c (y - 1) ^ 2 + (w / r) * glycoGamma a h y ^ 2 * (y - 1) ^ 2) := (rfl)

/-- Closed-form optimal PFK feedback `u*(y) = (c - sgn(y - 1) S(y)) / γ(y)`. -/
noncomputable def glycoOptimalControl (a h c w r y : ℝ) : ℝ :=
  (c - Real.sign (y - 1) * glycoS a h c w r y) / glycoGamma a h y

theorem glycoOptimalControl_def (a h c w r y : ℝ) :
    glycoOptimalControl a h c w r y =
      (c - Real.sign (y - 1) * glycoS a h c w r y) / glycoGamma a h y := (rfl)

@[simp] theorem glycoGamma_one (a h : ℝ) : glycoGamma a h 1 = 1 := by
  rw [glycoGamma_def, Real.one_rpow, Real.one_rpow]; norm_num

@[simp] theorem glycoF_zero (a h c : ℝ) : glycoF a h c 0 = 0 := by
  rw [glycoF_def, add_zero, glycoGamma_one, sub_self, mul_zero]

@[simp] theorem glycoG_zero (a h : ℝ) : glycoG a h 0 = 1 := by
  rw [glycoG_def, add_zero, glycoGamma_one]

@[simp] theorem glycoQ_zero (w : ℝ) : glycoQ w 0 = 0 := by simp [glycoQ_def]
@[simp] theorem glycoS_one (a h c w r : ℝ) : glycoS a h c w r 1 = 0 := by simp [glycoS_def]
@[simp] theorem glycoOptimalControl_one (a h c w r : ℝ) :
    glycoOptimalControl a h c w r 1 = c := by simp [glycoOptimalControl_def]

theorem glycoGamma_pos (a h : ℝ) {y : ℝ} (hy : 0 < y) : 0 < glycoGamma a h y := by
  rw [glycoGamma_def]
  have hya := Real.rpow_pos_of_pos hy a; have hy2h := Real.rpow_pos_of_pos hy (2 * h); positivity

theorem glycoGamma_ne_zero (a h : ℝ) {y : ℝ} (hy : 0 < y) : glycoGamma a h y ≠ 0 :=
  (glycoGamma_pos a h hy).ne'

theorem glycoGamma_lt_two_mul_rpow (a h : ℝ) {y : ℝ} (hy : 0 < y) :
    glycoGamma a h y < 2 * y ^ a := by
  rw [glycoGamma_def]
  have hya := Real.rpow_pos_of_pos hy a; have hy2h := Real.rpow_pos_of_pos hy (2 * h)
  exact div_lt_self (by positivity) (by linarith)

theorem glycoG_pos (a h : ℝ) {x : ℝ} (hx : -1 < x) : 0 < glycoG a h x :=
  glycoGamma_pos a h (by linarith)

theorem glycoG_ne_zero (a h : ℝ) {x : ℝ} (hx : -1 < x) : glycoG a h x ≠ 0 :=
  (glycoG_pos a h hx).ne'

theorem glycoS_nonneg (a h c w r y : ℝ) : 0 ≤ glycoS a h c w r y := Real.sqrt_nonneg _

theorem glycoS_pos (a h c : ℝ) {w r y : ℝ} (hw : 0 < w) (hr : 0 < r)
    (hy : 0 < y) (hy1 : y ≠ 1) : 0 < glycoS a h c w r y := by
  rw [glycoS_def, Real.sqrt_pos]
  have hterm : 0 < (w / r) * glycoGamma a h y ^ 2 * (y - 1) ^ 2 :=
    mul_pos (mul_pos (div_pos hw hr) (sq_pos_of_pos (glycoGamma_pos a h hy)))
      (sq_pos_of_ne_zero (sub_ne_zero.2 hy1))
  linarith [sq_nonneg (glycoF a h c (y - 1))]

theorem glycoQ_nonneg {w : ℝ} (hw : 0 ≤ w) (x : ℝ) : 0 ≤ glycoQ w x := by
  rw [glycoQ_def]; positivity

theorem glycoQ_eq_zero_iff {w : ℝ} (hw : 0 < w) (x : ℝ) : glycoQ w x = 0 ↔ x = 0 := by
  rw [glycoQ_def, mul_eq_zero, sq_eq_zero_iff]; simp [hw.ne']

end Definitions

section StandingAssumptions

theorem hasDerivAt_glycoGamma (a h : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (glycoGamma a h)
      (2 * y ^ (a - 1) * (a - (2 * h - a) * y ^ (2 * h)) / (1 + y ^ (2 * h)) ^ 2) y := by
  have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s ^ a) (2 * (a * y ^ (a - 1))) y :=
    (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul 2
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + s ^ (2 * h)) (2 * h * y ^ (2 * h - 1)) y := by
    simpa using (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_add 1
  have hden0 : 1 + y ^ (2 * h) ≠ 0 := by have hy2h := Real.rpow_pos_of_pos hy (2 * h); linarith
  have hdiv := (hnum.div hden hden0).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (glycoGamma_def a h s).symm)
  refine hdiv.congr_deriv ?_
  have hmul : y ^ a * y ^ (2 * h - 1) = y ^ (a - 1) * y ^ (2 * h) := by
    rw [show y ^ a = y ^ (a - 1) * y by rw [← Real.rpow_add_one hy.ne' (a - 1), sub_add_cancel],
      show y ^ (2 * h) = y ^ (2 * h - 1) * y by
        rw [← Real.rpow_add_one hy.ne' (2 * h - 1), sub_add_cancel]]
    ring
  calc (2 * (a * y ^ (a - 1)) * (1 + y ^ (2 * h)) - 2 * y ^ a * (2 * h * y ^ (2 * h - 1))) /
        (1 + y ^ (2 * h)) ^ 2
      = (2 * a * y ^ (a - 1) * (1 + y ^ (2 * h)) - 4 * h * (y ^ a * y ^ (2 * h - 1))) /
          (1 + y ^ (2 * h)) ^ 2 := by ring
    _ = 2 * y ^ (a - 1) * (a - (2 * h - a) * y ^ (2 * h)) / (1 + y ^ (2 * h)) ^ 2 := by
        rw [hmul]; ring

theorem hasDerivAt_glycoGamma_one (a h : ℝ) : HasDerivAt (glycoGamma a h) (a - h) 1 := by
  refine (hasDerivAt_glycoGamma a h zero_lt_one).congr_deriv ?_
  rw [Real.one_rpow, Real.one_rpow]; ring

theorem deriv_glycoGamma_one (a h : ℝ) : deriv (glycoGamma a h) 1 = a - h :=
  (hasDerivAt_glycoGamma_one a h).deriv

theorem continuousOn_glycoGamma_Ioi (a h : ℝ) : ContinuousOn (glycoGamma a h) (Ioi 0) :=
  fun _ hy ↦ (hasDerivAt_glycoGamma a h hy).continuousAt.continuousWithinAt

private lemma analyticAt_rpow_const (p : ℝ) {y : ℝ} (hy : 0 < y) :
    AnalyticAt ℝ (fun s : ℝ ↦ s ^ p) y := by
  refine ((analyticAt_log hy).mul (analyticAt_const (v := p))).rexp'.congr ?_
  filter_upwards [Ioi_mem_nhds hy] with s hs; exact (Real.rpow_def_of_pos hs p).symm

theorem analyticAt_glycoGamma (a h : ℝ) {y : ℝ} (hy : 0 < y) :
    AnalyticAt ℝ (glycoGamma a h) y := by
  have hnum := (analyticAt_const (v := (2 : ℝ))).mul (analyticAt_rpow_const a hy)
  have hden := (analyticAt_const (v := (1 : ℝ))).add (analyticAt_rpow_const (2 * h) hy)
  have hden0 : 1 + y ^ (2 * h) ≠ 0 := by have hy2h := Real.rpow_pos_of_pos hy (2 * h); linarith
  exact (hnum.div hden hden0).congr (Eventually.of_forall fun s ↦ (glycoGamma_def a h s).symm)

theorem analyticAt_glycoG (a h : ℝ) {x : ℝ} (hx : -1 < x) : AnalyticAt ℝ (glycoG a h) x := by
  have hadd : AnalyticAt ℝ (fun z : ℝ ↦ 1 + z) x :=
    (analyticAt_const (v := (1 : ℝ))).add analyticAt_id
  exact ((analyticAt_glycoGamma a h (by linarith)).comp hadd).congr
    (Eventually.of_forall fun z ↦ (glycoG_def a h z).symm)

theorem analyticAt_glycoF (a h c : ℝ) {x : ℝ} (hx : -1 < x) : AnalyticAt ℝ (glycoF a h c) x :=
  ((analyticAt_const (v := c)).mul
    ((analyticAt_glycoG a h hx).sub (analyticAt_const (v := (1 : ℝ))))).congr
    (Eventually.of_forall fun z ↦ by dsimp; rw [glycoF_def, glycoG_def])

theorem analyticAt_glycoQ (w x : ℝ) : AnalyticAt ℝ (glycoQ w) x :=
  ((analyticAt_const (v := w)).mul (analyticAt_id.pow 2)).congr
    (Eventually.of_forall fun z ↦ (glycoQ_def w z).symm)

theorem hasDerivAt_glycoF_zero (a h c : ℝ) : HasDerivAt (glycoF a h c) (c * (a - h)) 0 := by
  have hcomp : HasDerivAt (fun x : ℝ ↦ glycoGamma a h (1 + x)) (a - h) 0 := by
    simpa [Function.comp_def] using (hasDerivAt_glycoGamma_one a h).comp_of_eq 0
      ((hasDerivAt_id (0 : ℝ)).const_add 1) (add_zero 1).symm
  have hF : HasDerivAt (fun x : ℝ ↦ c * (glycoGamma a h (1 + x) - 1)) (c * (a - h)) 0 := by
    simpa [mul_one] using (hcomp.sub_const 1).const_mul c
  exact hF.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (glycoF_def a h c x).symm)

theorem hasDerivAt_glycoQ (w x : ℝ) : HasDerivAt (glycoQ w) (2 * w * x) x :=
  ((((hasDerivAt_id x).pow 2).const_mul w).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (glycoQ_def w z).symm)).congr_deriv (by simp; ring)

@[simp] theorem deriv_glycoQ_zero (w : ℝ) : deriv (glycoQ w) 0 = 0 := by
  simp [(hasDerivAt_glycoQ w 0).deriv]

theorem taylorCoeff_glycoF_one (a h c : ℝ) : taylorCoeff (glycoF a h c) 1 = c * (a - h) := by
  rw [taylorCoeff_one, (hasDerivAt_glycoF_zero a h c).deriv]

theorem taylorCoeff_glycoG_zero (a h : ℝ) : taylorCoeff (glycoG a h) 0 = 1 := by
  rw [taylorCoeff_zero, glycoG_zero]

theorem taylorCoeff_glycoQ_two (w : ℝ) : taylorCoeff (glycoQ w) 2 = w := by
  have hd1 : dslope (glycoQ w) 0 = fun x ↦ w * x := by
    ext x; by_cases hx : x = 0
    · subst hx; simp [dslope_same]
    · simp [dslope_of_ne, hx, slope_def_field, glycoQ_def]; field_simp [hx]
  have hd2 : dslope (dslope (glycoQ w) 0) 0 = fun _ ↦ w := by
    rw [hd1]; ext x; by_cases hx : x = 0
    · subst hx; have hderiv : deriv (fun z : ℝ ↦ w * z) 0 = w := by simp
      simp [dslope_same, hderiv]
    · simp [dslope_of_ne, hx, slope_def_field]
  rw [← taylorCoeff_dslope, ← taylorCoeff_dslope, taylorCoeff_zero, hd2]

theorem hamDelta_glyco (a h c w r : ℝ) :
    hamDelta (glycoF a h c) (glycoG a h) (glycoQ w) r = c ^ 2 * (a - h) ^ 2 + w / r := by
  rw [hamDelta_def, taylorCoeff_glycoF_one, taylorCoeff_glycoQ_two, taylorCoeff_glycoG_zero]; ring

theorem hamDelta_glyco_pos (a h c : ℝ) {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    0 < hamDelta (glycoF a h c) (glycoG a h) (glycoQ w) r := by
  rw [hamDelta_glyco]; have hsq : 0 ≤ c ^ 2 * (a - h) ^ 2 := by positivity
  linarith [div_pos hw hr]

theorem glyco_detectable (a h c : ℝ) {w : ℝ} (hw : 0 < w) :
    (∀ x ∈ Ioi (-1 : ℝ), 0 ≤ glycoQ w x) ∧
      (∀ x ∈ Ioi (-1 : ℝ), glycoF a h c x = 0 → glycoQ w x = 0 → x = 0) :=
  ⟨fun x _ ↦ glycoQ_nonneg hw.le x, fun x _ _ hqx ↦ (glycoQ_eq_zero_iff hw x).1 hqx⟩

end StandingAssumptions

section OptimalControlAndRecovery

private lemma sign_mul_abs_eq (t : ℝ) : Real.sign t * |t| = t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, abs_of_neg ht]; ring
  · simp
  · rw [Real.sign_of_pos ht, abs_of_pos ht]; ring

/-- Closed-form equivalence `c + u*(y - 1) = glycoOptimalControl ... y` for all `y > 0`. -/
theorem c_add_hjbOptimalControl_eq_glyco (a h c w r : ℝ) {y : ℝ} (hy : 0 < y) :
    c + hjbOptimalControl (glycoF a h c) (glycoG a h) (glycoQ w) r (y - 1) =
      glycoOptimalControl a h c w r y := by
  have hg_eq : glycoG a h (y - 1) = glycoGamma a h y := by rw [glycoG_def]; ring_nf
  have hf_eq : glycoF a h c (y - 1) = c * (glycoGamma a h y - 1) := by rw [glycoF_def]; ring_nf
  have hsq : (y - 1) ^ 2 * carlemanL (glycoF a h c) (glycoG a h) (glycoQ w) r (y - 1) =
      glycoF a h c (y - 1) ^ 2 + (w / r) * glycoGamma a h y ^ 2 * (y - 1) ^ 2 := by
    have hs := sq_mul_carlemanL r (glycoF_zero a h c) (glycoQ_zero w) (deriv_glycoQ_zero w)
      (analyticAt_glycoF a h c (by norm_num)).differentiableAt
      (analyticAt_glycoG a h (by norm_num)).differentiableAt
      (analyticAt_glycoQ w 0).differentiableAt (y - 1)
    rw [hs, glycoQ_def, hg_eq]; ring
  have hS_eq : |y - 1| * Real.sqrt (carlemanL (glycoF a h c) (glycoG a h) (glycoQ w) r (y - 1)) =
      glycoS a h c w r y := by
    rw [glycoS_def, ← Real.sqrt_sq (abs_nonneg (y - 1)), ← Real.sqrt_mul (sq_nonneg _),
      sq_abs, hsq]
  have hyS : (y - 1) * Real.sqrt (carlemanL (glycoF a h c) (glycoG a h) (glycoQ w) r (y - 1)) =
      Real.sign (y - 1) * glycoS a h c w r y := by
    rw [← hS_eq, ← mul_assoc, sign_mul_abs_eq]
  rw [hjbOptimalControl_def, hg_eq, hf_eq, hyS, glycoOptimalControl_def]
  field_simp [glycoGamma_ne_zero a h hy]; ring

theorem glyco_closedLoop_rhs (a h c w r : ℝ) {y : ℝ} (hy : 0 < y) :
    glycoOptimalControl a h c w r y * glycoGamma a h y - c =
      -Real.sign (y - 1) * glycoS a h c w r y := by
  rw [glycoOptimalControl_def]; field_simp [glycoGamma_ne_zero a h hy]; ring

theorem glycoOptimalControl_lt_one (a h c : ℝ) {w r y : ℝ} (hw : 0 < w) (hr : 0 < r)
    (hy0 : 0 < y) (hy1 : y < 1) :
    glycoOptimalControl a h c w r y =
        c / glycoGamma a h y + glycoS a h c w r y / glycoGamma a h y ∧
      c / glycoGamma a h y < glycoOptimalControl a h c w r y := by
  have heq : glycoOptimalControl a h c w r y =
      c / glycoGamma a h y + glycoS a h c w r y / glycoGamma a h y := by
    rw [glycoOptimalControl_def, Real.sign_of_neg (sub_neg.2 hy1)]; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact lt_add_of_pos_right _
    (div_pos (glycoS_pos a h c hw hr hy0 hy1.ne) (glycoGamma_pos a h hy0))

private lemma glyco_barrier_le {g g' : ℝ → ℝ} {B : ℝ}
    (hg_c : ContinuousOn g (Ici 0)) (hg_d : ∀ t ≥ 0, HasDerivWithinAt g (g' t) (Ici t) t)
    (hg0 : g 0 ≤ B) (hdec : ∀ s ≥ 0, B ≤ g s → g' s ≤ 0) {t : ℝ} (ht : 0 ≤ t) : g t ≤ B := by
  by_contra hnot; push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 t | g s ≤ B}
  have hS_closed : IsClosed S :=
    (hg_c.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht⟩, hg0⟩ hS_bd
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by linarith [heq ▸ ht₀_mem.2]
  have hgt : ∀ s ∈ Ioc t₀ t, B < g s := fun s hs ↦ by
    by_contra hle; push Not at hle
    exact not_le_of_gt hs.1 (le_csSup hS_bd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩)
  have ht₀_ge : B ≤ g t₀ := by
    have hne : (𝓝[Ioc t₀ t] t₀).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT ht₀_lt]; infer_instance
    exact ge_of_tendsto ((hg_c t₀ ht₀_mem.1.1).mono
      fun s (hs : s ∈ Ioc t₀ t) ↦ ht₀_mem.1.1.trans hs.1.le)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt s hs).le)
  have hle_exp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hg_c.mono fun s (hs : s ∈ Icc t₀ t) ↦ ht₀_mem.1.1.trans hs.1)
    (fun s hs ↦ hg_d s (ht₀_mem.1.1.trans hs.1))
    (fun s hs ↦ by
      have hBs : B ≤ g s :=
        (hs.1.eq_or_lt).elim (fun h ↦ h ▸ ht₀_ge) fun h ↦ (hgt s ⟨h, hs.2.le⟩).le
      simpa using hdec s (ht₀_mem.1.1.trans hs.1) hBs)
    ⟨ht₀_lt.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle_exp; linarith [ht₀_mem.2]

/-- **Global exponential ATP recovery** from any `y(0) > 0`: `y(t)` remains inside the compact
interval `[min (y 0) 1, max (y 0) 1] ⊂ (0, ∞)` and converges exponentially to `1`. -/
theorem glyco_optimal_recovery (a h c : ℝ) {w r : ℝ} (hw : 0 < w) (hr : 0 < r)
    {y : ℝ → ℝ} (hy_c : ContinuousOn y (Ici 0)) (hy0 : 0 < y 0)
    (hy_pos : ∀ t ≥ 0, 0 < y t)
    (hy_ode : ∀ t ≥ 0,
      HasDerivWithinAt y (glycoOptimalControl a h c w r (y t) * glycoGamma a h (y t) - c)
        (Ici t) t) :
    (∀ t ≥ 0, y t ∈ Icc (min (y 0) 1) (max (y 0) 1)) ∧
      ∃ μ : ℝ, 0 < μ ∧ (∀ t ≥ 0, |y t - 1| ≤ |y 0 - 1| * Real.exp (-μ * t)) ∧
        Tendsto y atTop (𝓝 1) := by
  have hy_icc : ∀ t ≥ 0, y t ∈ Icc (min (y 0) 1) (max (y 0) 1) := fun t ht ↦ by
    refine ⟨?_, glyco_barrier_le hy_c hy_ode (le_max_left _ _) (fun s hs hge ↦ ?_) ht⟩
    · have hlow := glyco_barrier_le (g := fun s ↦ -y s) (B := -min (y 0) 1) hy_c.neg
        (fun s hs ↦ (hy_ode s hs).neg) (neg_le_neg (min_le_left _ _))
        (fun s hs hge ↦ ?_) ht
      · linarith
      · rw [glyco_closedLoop_rhs a h c w r (hy_pos s hs)]
        have hsgn : Real.sign (y s - 1) ≤ 0 := by
          rcases (sub_nonpos.2 (show y s ≤ 1 by linarith [min_le_right (y 0) 1])).eq_or_lt with
            h0 | hneg
          · rw [h0, Real.sign_zero]
          · rw [Real.sign_of_neg hneg]; norm_num
        linarith [mul_nonpos_of_nonpos_of_nonneg hsgn (glycoS_nonneg a h c w r (y s))]
    · rw [glyco_closedLoop_rhs a h c w r (hy_pos s hs)]
      have hsgn : 0 ≤ Real.sign (y s - 1) := by
        rcases (sub_nonneg.2 ((le_max_right (y 0) 1).trans hge)).eq_or_lt with h0 | hpos
        · rw [← h0, Real.sign_zero]
        · rw [Real.sign_of_pos hpos]; norm_num
      linarith [mul_nonneg hsgn (glycoS_nonneg a h c w r (y s))]
  let a₀ : ℝ := min (y 0) 1 - 1; let b₀ : ℝ := max (y 0) 1 - 1
  have hgt_neg1 : ∀ z ∈ Icc a₀ b₀, -1 < z := fun z hz ↦ by
    have hm : 0 < min (y 0) 1 := lt_min hy0 zero_lt_one; linarith [hz.1]
  let x : ℝ → ℝ := fun t ↦ y t - 1
  have hx_ode : ∀ t ≥ 0,
      HasDerivWithinAt x
        (glycoF a h c (x t) +
          glycoG a h (x t) * hjbOptimalControl (glycoF a h c) (glycoG a h) (glycoQ w) r (x t))
        (Ici t) t := fun t ht ↦ by
    refine ((hy_ode t ht).sub_const 1).congr_deriv ?_
    have hctl := c_add_hjbOptimalControl_eq_glyco a h c w r (hy_pos t ht)
    have hf_eq : glycoF a h c (x t) = c * (glycoGamma a h (y t) - 1) := by
      dsimp [x]; rw [glycoF_def]; ring_nf
    have hg_eq : glycoG a h (x t) = glycoGamma a h (y t) := by
      dsimp [x]; rw [glycoG_def]; ring_nf
    dsimp [x] at hctl ⊢; rw [hf_eq, hg_eq, ← hctl]; ring
  obtain ⟨μ, hμ, hbd, hlim⟩ := closedLoop_abs_exp_decay hr (glycoF_zero a h c) (glycoQ_zero w)
    (deriv_glycoQ_zero w) (by rw [taylorCoeff_glycoQ_two]; exact hw)
    (by rw [taylorCoeff_glycoG_zero]; exact one_ne_zero)
    (analyticAt_glycoF a h c (by norm_num)) (analyticAt_glycoG a h (by norm_num))
    (analyticAt_glycoQ w 0) (sub_nonpos.2 (min_le_right _ _)) (sub_nonneg.2 (le_max_right _ _))
    (fun z hz ↦ (analyticAt_glycoF a h c (hgt_neg1 z hz)).continuousAt.continuousWithinAt)
    (fun z hz ↦ (analyticAt_glycoG a h (hgt_neg1 z hz)).continuousAt.continuousWithinAt)
    (fun z _ ↦ (analyticAt_glycoQ w z).continuousAt.continuousWithinAt)
    (fun z _ ↦ glycoQ_nonneg hw.le z) (fun z hz ↦ glycoG_ne_zero a h (hgt_neg1 z hz))
    (fun z _ _ hqz ↦ (glycoQ_eq_zero_iff hw z).1 hqz) (hy_c.sub continuousOn_const)
    (fun t ht ↦ ⟨sub_le_sub_right (hy_icc t ht).1 1, sub_le_sub_right (hy_icc t ht).2 1⟩)
    hx_ode
  have hlim' : Tendsto (fun t ↦ x t + 1) atTop (𝓝 (0 + 1)) := hlim.add_const (1 : ℝ)
  rw [zero_add] at hlim'
  exact ⟨hy_icc, μ, hμ, hbd, hlim'.congr fun t ↦ by dsimp [x]; ring⟩

end OptimalControlAndRecovery

section EquilibriumAndFig3

theorem glyco_threshold_pos_iff (a h c u : ℝ) {y : ℝ} (hy : 0 < y) :
    0 < u * glycoGamma a h y - c ↔ c / glycoGamma a h y < u := by
  rw [sub_pos, div_lt_iff₀ (glycoGamma_pos a h hy)]

theorem glyco_threshold_neg_iff (a h c u : ℝ) {y : ℝ} (hy : 0 < y) :
    u * glycoGamma a h y - c < 0 ↔ u < c / glycoGamma a h y := by
  rw [sub_neg, lt_div_iff₀ (glycoGamma_pos a h hy)]

/-- Peak point `y_* = (a / (2h - a))^(1 / (2h))` of `γ(y)` when `0 < a < h`. -/
noncomputable def glycoPeak (a h : ℝ) : ℝ := (a / (2 * h - a)) ^ (1 / (2 * h))

theorem glycoPeak_def (a h : ℝ) : glycoPeak a h = (a / (2 * h - a)) ^ (1 / (2 * h)) := (rfl)

theorem glycoPeak_pos {a h : ℝ} (ha : 0 < a) (hah : a < h) : 0 < glycoPeak a h := by
  rw [glycoPeak_def]; exact Real.rpow_pos_of_pos (div_pos ha (by linarith)) _

theorem glycoPeak_lt_one {a h : ℝ} (ha : 0 < a) (hah : a < h) : glycoPeak a h < 1 := by
  rw [glycoPeak_def]
  exact Real.rpow_lt_one (div_pos ha (by linarith)).le
    ((div_lt_one (by linarith)).2 (by linarith)) (one_div_pos.2 (by linarith))

theorem glycoPeak_rpow {a h : ℝ} (ha : 0 < a) (hah : a < h) :
    glycoPeak a h ^ (2 * h) = a / (2 * h - a) := by
  rw [glycoPeak_def, ← Real.rpow_mul (div_pos ha (by linarith)).le,
    one_div_mul_cancel (by linarith), Real.rpow_one]

theorem glycoGamma_deriv_pos_of_lt_peak {a h y : ℝ} (ha : 0 < a) (hah : a < h)
    (hy0 : 0 < y) (hyp : y < glycoPeak a h) :
    0 < 2 * y ^ (a - 1) * (a - (2 * h - a) * y ^ (2 * h)) / (1 + y ^ (2 * h)) ^ 2 := by
  have hrpow : y ^ (2 * h) < a / (2 * h - a) := by
    simpa [glycoPeak_rpow ha hah] using Real.rpow_lt_rpow hy0.le hyp (by linarith : 0 < 2 * h)
  have hnum : 0 < a - (2 * h - a) * y ^ (2 * h) :=
    sub_pos.2 ((lt_div_iff₀' (by linarith : 0 < 2 * h - a)).1 hrpow)
  have hya := Real.rpow_pos_of_pos hy0 (a - 1); have hy2h := Real.rpow_pos_of_pos hy0 (2 * h)
  positivity

theorem glycoGamma_deriv_neg_of_peak_lt {a h y : ℝ} (ha : 0 < a) (hah : a < h)
    (hpy : glycoPeak a h < y) :
    2 * y ^ (a - 1) * (a - (2 * h - a) * y ^ (2 * h)) / (1 + y ^ (2 * h)) ^ 2 < 0 := by
  have hy0 : 0 < y := (glycoPeak_pos ha hah).trans hpy
  have hrpow : a / (2 * h - a) < y ^ (2 * h) := by
    simpa [glycoPeak_rpow ha hah] using
      Real.rpow_lt_rpow (glycoPeak_pos ha hah).le hpy (by linarith : 0 < 2 * h)
  have hnum : a - (2 * h - a) * y ^ (2 * h) < 0 :=
    sub_neg.2 ((div_lt_iff₀' (by linarith : 0 < 2 * h - a)).1 hrpow)
  have hya := Real.rpow_pos_of_pos hy0 (a - 1); have hy2h := Real.rpow_pos_of_pos hy0 (2 * h)
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hnum) (by positivity)

theorem glycoGamma_strictMonoOn_Ioc {a h : ℝ} (ha : 0 < a) (hah : a < h) :
    StrictMonoOn (glycoGamma a h) (Ioc 0 (glycoPeak a h)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 (glycoPeak a h))
    (f' := fun y ↦ 2 * y ^ (a - 1) * (a - (2 * h - a) * y ^ (2 * h)) / (1 + y ^ (2 * h)) ^ 2)
    ((continuousOn_glycoGamma_Ioi a h).mono Ioc_subset_Ioi_self)
    (fun y hy ↦ by
      rw [interior_Ioc] at hy; exact (hasDerivAt_glycoGamma a h hy.1).hasDerivWithinAt)
    (fun y hy ↦ by
      rw [interior_Ioc] at hy; exact glycoGamma_deriv_pos_of_lt_peak ha hah hy.1 hy.2)

theorem glycoGamma_strictAntiOn_Ici {a h : ℝ} (ha : 0 < a) (hah : a < h) :
    StrictAntiOn (glycoGamma a h) (Ici (glycoPeak a h)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici (glycoPeak a h))
    (f' := fun y ↦ 2 * y ^ (a - 1) * (a - (2 * h - a) * y ^ (2 * h)) / (1 + y ^ (2 * h)) ^ 2)
    ((continuousOn_glycoGamma_Ioi a h).mono (Ici_subset_Ioi.2 (glycoPeak_pos ha hah)))
    (fun y hy ↦ by
      rw [interior_Ici] at hy
      exact (hasDerivAt_glycoGamma a h ((glycoPeak_pos ha hah).trans hy)).hasDerivWithinAt)
    (fun y hy ↦ by rw [interior_Ici] at hy; exact glycoGamma_deriv_neg_of_peak_lt ha hah hy)

theorem one_lt_glycoGamma_peak {a h : ℝ} (ha : 0 < a) (hah : a < h) :
    1 < glycoGamma a h (glycoPeak a h) := by
  have hp_lt := glycoPeak_lt_one ha hah
  simpa using (glycoGamma_strictAntiOn_Ici ha hah) le_rfl hp_lt.le hp_lt

theorem tendsto_glycoGamma_nhdsGT_zero {a : ℝ} (ha : 0 < a) (h : ℝ) :
    Tendsto (glycoGamma a h) (𝓝[>] 0) (𝓝 0) := by
  have hlim_pow : Tendsto (fun y : ℝ ↦ 2 * y ^ a) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ ↦ y ^ a) (𝓝[>] 0) (𝓝 (0 ^ a)) :=
      (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow ha.ne'] at h0; simpa using h0.const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_pow
    (eventually_nhdsWithin_of_forall fun _ hy ↦ (glycoGamma_pos a h hy).le)
    (eventually_nhdsWithin_of_forall fun _ hy ↦ (glycoGamma_lt_two_mul_rpow a h hy).le)

theorem glyco_unstable_equilibrium_properties {a h : ℝ} (ha : 0 < a) (hah : a < h)
    {y_u : ℝ} (hy_u : y_u ∈ Ioo 0 1) (hgam : glycoGamma a h y_u = 1) :
    (∀ y ∈ Ioo 0 y_u, glycoGamma a h y < 1) ∧
      (∀ y ∈ Ioo y_u 1, 1 < glycoGamma a h y) ∧ 0 < deriv (glycoGamma a h) y_u := by
  have hp_lt := glycoPeak_lt_one ha hah; have hgp := one_lt_glycoGamma_peak ha hah
  have hyu_lt_p : y_u < glycoPeak a h := by
    by_contra hnot; push Not at hnot
    rcases eq_or_lt_of_le hnot with rfl | _
    · linarith
    · have h' : 1 < glycoGamma a h y_u := by
        simpa using (glycoGamma_strictAntiOn_Ici ha hah) hnot hp_lt.le hy_u.2
      linarith
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · linarith [(glycoGamma_strictMonoOn_Ioc ha hah)
      ⟨hy.1, hy.2.le.trans hyu_lt_p.le⟩ ⟨hy_u.1, hyu_lt_p.le⟩ hy.2]
  · rcases le_total y (glycoPeak a h) with hyp | hpy
    · linarith [(glycoGamma_strictMonoOn_Ioc ha hah)
        ⟨hy_u.1, hyu_lt_p.le⟩ ⟨hy_u.1.trans hy.1, hyp⟩ hy.1]
    · rcases eq_or_lt_of_le hpy with rfl | _
      · exact hgp
      · simpa using (glycoGamma_strictAntiOn_Ici ha hah) hpy hp_lt.le hy.2
  · rw [(hasDerivAt_glycoGamma a h hy_u.1).deriv]
    exact glycoGamma_deriv_pos_of_lt_peak ha hah hy_u.1 hyu_lt_p

/-- Existence and uniqueness of the unstable equilibrium `y_u ∈ (0, 1)` (`γ(y_u) = 1`) for
`0 < a < h`. -/
theorem glyco_unstable_equilibrium_exists_unique {a h : ℝ} (ha : 0 < a) (hah : a < h) :
    ∃! y_u : ℝ, y_u ∈ Ioo 0 1 ∧ glycoGamma a h y_u = 1 := by
  have hp_pos := glycoPeak_pos ha hah; have hp_lt := glycoPeak_lt_one ha hah
  have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), glycoGamma a h y < 1 / 2 :=
    tendsto_glycoGamma_nhdsGT_zero ha h (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨y₀, hy₀_gam, hy₀_mem⟩ := (hev.and (Ioo_mem_nhdsGT hp_pos)).exists
  have hcont : ContinuousOn (glycoGamma a h) (Icc y₀ (glycoPeak a h)) :=
    (continuousOn_glycoGamma_Ioi a h).mono fun _ hy ↦ hy₀_mem.1.trans_le hy.1
  obtain ⟨y_u, hyu_icc, hyu_eq⟩ := intermediate_value_Icc hy₀_mem.2.le hcont
    ⟨by linarith, (one_lt_glycoGamma_peak ha hah).le⟩
  have hyu_oo : y_u ∈ Ioo 0 1 := ⟨hy₀_mem.1.trans_le hyu_icc.1, hyu_icc.2.trans_lt hp_lt⟩
  obtain ⟨hlow, hhigh, _⟩ := glyco_unstable_equilibrium_properties ha hah hyu_oo hyu_eq
  refine ⟨y_u, ⟨hyu_oo, hyu_eq⟩, fun z ⟨hz_oo, hz_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy z y_u with hlt | rfl | hgt
  · linarith [hlow z ⟨hz_oo.1, hlt⟩]
  · rfl
  · linarith [hhigh z ⟨hgt, hz_oo.2⟩]

theorem glyco_uncontrolled_drift_sign {a h c : ℝ} (ha : 0 < a) (hah : a < h) (hc : 0 < c)
    {y_u : ℝ} (hy_u : y_u ∈ Ioo 0 1) (hgam : glycoGamma a h y_u = 1) :
    (∀ y ∈ Ioo 0 y_u, c * glycoGamma a h y - c < 0) ∧
      c * glycoGamma a h y_u - c = 0 ∧
      (∀ y ∈ Ioo y_u 1, 0 < c * glycoGamma a h y - c) := by
  obtain ⟨hlow, hhigh, _⟩ := glyco_unstable_equilibrium_properties ha hah hy_u hgam
  exact ⟨fun y hy ↦ by nlinarith [hlow y hy], by rw [hgam]; ring,
    fun y hy ↦ by nlinarith [hhigh y hy]⟩

/-- Equilibrium check at parameters `a = 1, h = 2`: the unstable equilibrium `y_u ∈ (0, 1)`
solves `y_u^3 + y_u^2 + y_u - 1 = 0` and lies in `(1/2, 3/5)`. -/
theorem glyco_fig3_equilibrium {y_u : ℝ} (hy_u : y_u ∈ Ioo 0 1)
    (hgam : glycoGamma 1 2 y_u = 1) :
    y_u ^ 3 + y_u ^ 2 + y_u - 1 = 0 ∧ y_u ∈ Ioo (1 / 2 : ℝ) (3 / 5) := by
  have hy4 : y_u ^ (2 * (2 : ℝ)) = y_u ^ (4 : ℕ) := by
    rw [show (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpoly4 : y_u ^ 4 - 2 * y_u + 1 = 0 := by
    rw [glycoGamma_def, hy4, Real.rpow_one] at hgam
    have hden : 1 + y_u ^ 4 ≠ 0 := by positivity [pow_pos hy_u.1 4]
    rw [div_eq_one_iff_eq hden] at hgam; linarith
  have hcubic : y_u ^ 3 + y_u ^ 2 + y_u - 1 = 0 := by
    have hfac : (y_u - 1) * (y_u ^ 3 + y_u ^ 2 + y_u - 1) = 0 := by linear_combination hpoly4
    exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hy_u.2.ne)
  obtain ⟨hlow, hhigh, _⟩ :=
    glyco_unstable_equilibrium_properties zero_lt_one (by norm_num : (1 : ℝ) < 2) hy_u hgam
  have hhalf_val : glycoGamma 1 2 (1 / 2) = 16 / 17 := by
    rw [glycoGamma_def, Real.rpow_one,
      show (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have h35_val : glycoGamma 1 2 (3 / 5) = 375 / 353 := by
    rw [glycoGamma_def, Real.rpow_one,
      show (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  refine ⟨hcubic, ?_, ?_⟩
  · by_contra hle; push Not at hle
    rcases hle.eq_or_lt with rfl | hlt
    · linarith [hhalf_val]
    · linarith [hhigh (1 / 2) ⟨hlt, by norm_num⟩, hhalf_val]
  · by_contra hge; push Not at hge
    rcases hge.eq_or_lt with heq | hlt
    · rw [← heq] at hgam; linarith [h35_val]
    · linarith [hlow (3 / 5) ⟨by norm_num, hlt⟩, h35_val]

theorem glyco_fig3_equilibrium_exists_unique :
    ∃! y_u : ℝ, y_u ∈ Ioo (1 / 2 : ℝ) (3 / 5) ∧
      glycoGamma 1 2 y_u = 1 ∧ y_u ^ 3 + y_u ^ 2 + y_u - 1 = 0 := by
  obtain ⟨y_u, ⟨hyu_oo, hyu_eq⟩, huniq⟩ :=
    glyco_unstable_equilibrium_exists_unique zero_lt_one (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hcubic, hyu_box⟩ := glyco_fig3_equilibrium hyu_oo hyu_eq
  refine ⟨y_u, ⟨hyu_box, hyu_eq, hcubic⟩, fun z ⟨hz_box, hz_eq, _⟩ ↦
    huniq z ⟨⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hz_box.1,
      hz_box.2.trans (by norm_num)⟩, hz_eq⟩⟩

end EquilibriumAndFig3

section LowATPBlowupAndFailure

theorem tendsto_div_glycoGamma_nhdsGT_zero {a : ℝ} (ha : 0 < a) (h : ℝ)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun y ↦ c / glycoGamma a h y) (𝓝[>] 0) atTop := by
  have hgam_lim : Tendsto (glycoGamma a h) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_glycoGamma_nhdsGT_zero ha h)
      (eventually_nhdsWithin_of_forall fun _ hy ↦ glycoGamma_pos a h hy)
  simpa only [Function.comp_def, div_eq_mul_inv] using
    (Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero).comp hgam_lim

theorem tendsto_glycoOptimalControl_nhdsGT_zero {a : ℝ} (ha : 0 < a) (h : ℝ)
    {c w r : ℝ} (hc : 0 < c) (hw : 0 < w) (hr : 0 < r) :
    Tendsto (glycoOptimalControl a h c w r) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ (tendsto_div_glycoGamma_nhdsGT_zero ha h hc)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
  exact (glycoOptimalControl_lt_one a h c hw hr hy.1 hy.2).2.le

/-- Any feedback controller bounded above on `(0, 1]` falls strictly below the holding activity
`c / γ(y)` on `(0, δ)` near `0`, causing negative net drift `< -c / 2`. -/
theorem glyco_bounded_feedback_threshold_violation {a c M : ℝ} (ha : 0 < a) (h : ℝ)
    (hc : 0 < c) {u : ℝ → ℝ} (hu : ∀ y ∈ Ioc 0 1, u y ≤ M) :
    ∃ δ ∈ Ioo (0 : ℝ) 1,
      ∀ y ∈ Ioo 0 δ, u y * glycoGamma a h y - c < -c / 2 ∧ u y < c / glycoGamma a h y := by
  have hlim : Tendsto (fun y ↦ M * glycoGamma a h y - c) (𝓝[>] 0) (𝓝 (M * 0 - c)) :=
    ((tendsto_glycoGamma_nhdsGT_zero ha h).const_mul M).sub_const c
  rw [mul_zero, zero_sub] at hlim
  obtain ⟨r₀, hr₀, hr₀_sub⟩ :=
    Metric.mem_nhdsWithin_iff.1 (hlim (Iio_mem_nhds (show -c < -c / 2 by linarith)))
  let δ : ℝ := min r₀ (1 / 2)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨δ, ⟨lt_min hr₀ (by norm_num), hδ1⟩, fun y hy ↦ ?_⟩
  have hy0 : 0 < y := hy.1; have hyδ : y < δ := hy.2
  have hy_ball : y ∈ Metric.ball (0 : ℝ) r₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy0]
    exact hyδ.trans_le (min_le_left _ _)
  have hM_lt : M * glycoGamma a h y - c < -c / 2 := hr₀_sub ⟨hy_ball, hy0⟩
  have hgam_pos := glycoGamma_pos a h hy0
  have hu_le : u y ≤ M := hu y ⟨hy0, (hyδ.trans hδ1).le⟩
  have hdrift : u y * glycoGamma a h y - c < -c / 2 := by nlinarith
  exact ⟨hdrift, (glyco_threshold_neg_iff a h c (u y) hy0).1 (by linarith)⟩

private lemma glyco_linear_drop_on_Icc {a h c δ : ℝ} {u y : ℝ → ℝ}
    (hviol : ∀ z ∈ Ioo 0 δ, u z * glycoGamma a h z - c < -c / 2)
    (hy_c : ContinuousOn y (Ici 0))
    (hy_ode : ∀ t ≥ 0, y t ∈ Ioo 0 δ →
      HasDerivWithinAt y (u (y t) * glycoGamma a h (y t) - c) (Ici t) t)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (hmem : ∀ s ∈ Ico t₁ t₂, y s ∈ Ioo 0 δ) :
    y t₂ + (c / 2) * t₂ ≤ y t₁ + (c / 2) * t₁ := by
  have hZ := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun s ↦ y s + (c / 2) * s)
    (V' := fun s ↦ (u (y s) * glycoGamma a h (y s) - c) + c / 2)
    (a := t₁) (b := t₂) (lam := 0)
    ((hy_c.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ht₁))).add
      (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ by
      have hd_lin : HasDerivWithinAt (fun τ : ℝ ↦ (c / 2) * τ) (c / 2) (Ici s) s := by
        simpa using ((hasDerivAt_id s).const_mul (c / 2)).hasDerivWithinAt
      exact (hy_ode s (ht₁.trans hs.1) (hmem s hs)).add hd_lin)
    (fun s hs ↦ by linarith [hviol (y s) (hmem s hs)]) ⟨h12, le_rfl⟩
  simpa using hZ

/-- Any trajectory starting in `(0, δ)` under a controller violating `u γ(y) - c < -c/2`
stays below `δ`, decreases at rate `≥ c/2`, reaches `≤ 0` within `2 y(0) / c`, and cannot stay
positive on `[0, ∞)`. -/
theorem glyco_bounded_feedback_trajectory_drop {a h c δ : ℝ} (hc : 0 < c)
    {u : ℝ → ℝ} (hviol : ∀ y ∈ Ioo 0 δ, u y * glycoGamma a h y - c < -c / 2)
    {y : ℝ → ℝ} (hy_c : ContinuousOn y (Ici 0)) (hy0 : y 0 ∈ Ioo 0 δ)
    (hy_ode : ∀ t ≥ 0, y t ∈ Ioo 0 δ →
      HasDerivWithinAt y (u (y t) * glycoGamma a h (y t) - c) (Ici t) t) :
    (∀ T ≥ 0, (∀ t ∈ Icc 0 T, 0 < y t) →
      (∀ t ∈ Icc 0 T, y t < δ ∧ y t ≤ y 0 - (c / 2) * t) ∧ StrictAntiOn y (Icc 0 T)) ∧
      (∃ t ∈ Ioc 0 (2 * y 0 / c), y t ≤ 0) ∧ ¬ (∀ t ≥ 0, 0 < y t) := by
  have hbelow : ∀ T ≥ 0, (∀ t ∈ Icc 0 T, 0 < y t) → ∀ t ∈ Icc 0 T, y t < δ := by
    intro T _ hpos t ht; by_contra hge; push Not at hge
    let S : Set ℝ := {s ∈ Icc 0 t | δ ≤ y s}
    have hS_closed : IsClosed S :=
      (hy_c.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, hge⟩ hS_bd
    have ht₀_pos : 0 < t₀ :=
      lt_of_le_of_ne ht₀_mem.1.1 fun heq ↦ by linarith [heq ▸ ht₀_mem.2, hy0.2]
    have hlt_delta : ∀ s ∈ Ico 0 t₀, y s < δ := fun s hs ↦ by
      by_contra hnot; push Not at hnot
      exact not_le_of_gt hs.2 (csInf_le hS_bd ⟨⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩, hnot⟩)
    have hZ := glyco_linear_drop_on_Icc hviol hy_c hy_ode le_rfl ht₀_pos.le
      fun s hs ↦ ⟨hpos s ⟨hs.1, hs.2.le.trans (ht₀_mem.1.2.trans ht.2)⟩, hlt_delta s hs⟩
    have hc2t := mul_pos (half_pos hc) ht₀_pos
    linarith [ht₀_mem.2, hy0.2]
  have hpart1 : ∀ T ≥ 0, (∀ t ∈ Icc 0 T, 0 < y t) →
      (∀ t ∈ Icc 0 T, y t < δ ∧ y t ≤ y 0 - (c / 2) * t) ∧ StrictAntiOn y (Icc 0 T) := by
    intro T hT hpos; have hlt := hbelow T hT hpos
    have hseg : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, t₁ ≤ t₂ →
        y t₂ + (c / 2) * t₂ ≤ y t₁ + (c / 2) * t₁ := fun t₁ ht₁ t₂ ht₂ h12 ↦
      glyco_linear_drop_on_Icc hviol hy_c hy_ode ht₁.1 h12
        fun s hs ↦ ⟨hpos s ⟨ht₁.1.trans hs.1, hs.2.le.trans ht₂.2⟩,
          hlt s ⟨ht₁.1.trans hs.1, hs.2.le.trans ht₂.2⟩⟩
    refine ⟨fun t ht ↦ ⟨hlt t ht, by linarith [hseg 0 ⟨le_rfl, hT⟩ t ht ht.1]⟩,
      fun t₁ ht₁ t₂ ht₂ hlt12 ↦ ?_⟩
    have := hseg t₁ ht₁ t₂ ht₂ hlt12.le; nlinarith [half_pos hc]
  have hpart2 : ∃ t ∈ Ioc 0 (2 * y 0 / c), y t ≤ 0 := by
    let T : ℝ := 2 * y 0 / c; have hT : 0 < T := div_pos (mul_pos two_pos hy0.1) hc
    by_contra hnone; push Not at hnone
    have hpos : ∀ t ∈ Icc 0 T, 0 < y t := fun t ht ↦
      (ht.1.eq_or_lt).elim (fun h ↦ h ▸ hy0.1) fun ht0 ↦ hnone t ⟨ht0, ht.2⟩
    have hbd := (hpart1 T hT.le hpos).1 T ⟨hT.le, le_rfl⟩
    have hzero : (c / 2) * T = y 0 := by dsimp [T]; field_simp [hc.ne']
    linarith [hpos T ⟨hT.le, le_rfl⟩, hbd.2]
  exact ⟨hpart1, hpart2, fun hall ↦ by obtain ⟨t, ht, hle⟩ := hpart2; linarith [hall t ht.1.le]⟩

/-- **Failure of any polynomial controller `P(y - 1)` near `y = 0`**: every polynomial feedback
(including every finite Carleman truncation `u_N = c + v_N` and LQR) drops below `c / γ(y)` near
`0` and drives any trajectory starting in `(0, δ)` to `≤ 0` in finite time `≤ 2 y(0) / c`. -/
theorem glyco_polynomial_feedback_failure {a : ℝ} (ha : 0 < a) (h : ℝ)
    {c : ℝ} (hc : 0 < c) (P : Polynomial ℝ) :
    ∃ δ ∈ Ioo (0 : ℝ) 1,
      (∀ y ∈ Ioo 0 δ,
        P.eval (y - 1) * glycoGamma a h y - c < -c / 2 ∧
          P.eval (y - 1) < c / glycoGamma a h y) ∧
      ∀ {y : ℝ → ℝ}, ContinuousOn y (Ici 0) → y 0 ∈ Ioo 0 δ →
        (∀ t ≥ 0, y t ∈ Ioo 0 δ →
          HasDerivWithinAt y (P.eval (y t - 1) * glycoGamma a h (y t) - c) (Ici t) t) →
        (∃ t ∈ Ioc 0 (2 * y 0 / c), y t ≤ 0) ∧ ¬ (∀ t ≥ 0, 0 < y t) := by
  have hcont : ContinuousOn (fun y : ℝ ↦ P.eval (y - 1)) (Icc (0 : ℝ) 1) :=
    (P.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨yM, _, hyM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0_mem⟩ hcont
  obtain ⟨δ, hδ_mem, hviol⟩ := glyco_bounded_feedback_threshold_violation ha h hc
    (M := P.eval (yM - 1)) (u := fun y ↦ P.eval (y - 1)) fun y hy ↦
      hyM (Ioc_subset_Icc_self hy)
  refine ⟨δ, hδ_mem, hviol, fun hy_c hy0 hy_ode ↦ ?_⟩
  have hdrop := glyco_bounded_feedback_trajectory_drop hc (fun y hy ↦ (hviol y hy).1)
    hy_c hy0 hy_ode
  exact ⟨hdrop.2.1, hdrop.2.2⟩

/-- **Failure of any polynomial controller below `y_u`**: under `0 < a < h`, we may choose
`δ ≤ y_u` in `glyco_polynomial_feedback_failure`. -/
theorem glyco_polynomial_feedback_failure_below_equilibrium {a h c : ℝ}
    (ha : 0 < a) (hah : a < h) (hc : 0 < c) (P : Polynomial ℝ) :
    ∃ y_u ∈ Ioo (0 : ℝ) 1, glycoGamma a h y_u = 1 ∧ ∃ δ ∈ Ioo (0 : ℝ) 1, δ ≤ y_u ∧
      (∀ y ∈ Ioo 0 δ,
        P.eval (y - 1) * glycoGamma a h y - c < -c / 2 ∧
          P.eval (y - 1) < c / glycoGamma a h y) ∧
      ∀ {y : ℝ → ℝ}, ContinuousOn y (Ici 0) → y 0 ∈ Ioo 0 δ →
        (∀ t ≥ 0, y t ∈ Ioo 0 δ →
          HasDerivWithinAt y (P.eval (y t - 1) * glycoGamma a h (y t) - c) (Ici t) t) →
        (∃ t ∈ Ioc 0 (2 * y 0 / c), y t ≤ 0) ∧ ¬ (∀ t ≥ 0, 0 < y t) := by
  obtain ⟨y_u, ⟨hy_u, hgam⟩, _⟩ := glyco_unstable_equilibrium_exists_unique ha hah
  obtain ⟨δ₀, hδ₀, hviol, _⟩ := glyco_polynomial_feedback_failure ha h hc P
  let δ : ℝ := min δ₀ y_u
  have hviol' : ∀ y ∈ Ioo 0 δ, P.eval (y - 1) * glycoGamma a h y - c < -c / 2 ∧
      P.eval (y - 1) < c / glycoGamma a h y :=
    fun y hy ↦ hviol y ⟨hy.1, hy.2.trans_le (min_le_left δ₀ y_u)⟩
  refine ⟨y_u, hy_u, hgam, δ, ⟨lt_min hδ₀.1 hy_u.1, (min_le_left _ _).trans_lt hδ₀.2⟩,
    min_le_right _ _, hviol', fun hy_c hy0 hy_ode ↦ ?_⟩
  have hdrop := glyco_bounded_feedback_trajectory_drop hc (fun y hy ↦ (hviol' y hy).1)
    hy_c hy0 hy_ode
  exact ⟨hdrop.2.1, hdrop.2.2⟩

/-- **LQR affine feedback failure**: no affine feedback `u(y) = c + k (y - 1)` can recover ATP
from sufficiently low initial levels `y(0) ∈ (0, δ)`. -/
theorem glyco_affine_feedback_failure {a : ℝ} (ha : 0 < a) (h : ℝ)
    {c : ℝ} (hc : 0 < c) (k : ℝ) :
    ∃ δ ∈ Ioo (0 : ℝ) 1,
      (∀ y ∈ Ioo 0 δ,
        (c + k * (y - 1)) * glycoGamma a h y - c < -c / 2 ∧
          c + k * (y - 1) < c / glycoGamma a h y) ∧
      ∀ {y : ℝ → ℝ}, ContinuousOn y (Ici 0) → y 0 ∈ Ioo 0 δ →
        (∀ t ≥ 0, y t ∈ Ioo 0 δ →
          HasDerivWithinAt y ((c + k * (y t - 1)) * glycoGamma a h (y t) - c) (Ici t) t) →
        (∃ t ∈ Ioc 0 (2 * y 0 / c), y t ≤ 0) ∧ ¬ (∀ t ≥ 0, 0 < y t) := by
  let P : Polynomial ℝ := Polynomial.C c + Polynomial.C k * Polynomial.X
  have hP : ∀ z : ℝ, P.eval z = c + k * z := fun z ↦ by simp [P]
  simpa only [hP] using glyco_polynomial_feedback_failure ha h hc P

/-- Order-`N` Carleman truncated PFK feedback `u_N(y) = c + v_N(y - 1)`. -/
noncomputable def glycoTruncControl (N : ℕ) (a h c w r y : ℝ) : ℝ :=
  c + liftedFeedbackFin N
    (carlemanPiSol (glycoF a h c) (glycoG a h) (glycoQ w) r) (glycoG a h) r (y - 1)

theorem glycoTruncControl_def (N : ℕ) (a h c w r : ℝ) :
    glycoTruncControl N a h c w r = fun y ↦
      c + liftedFeedbackFin N
        (carlemanPiSol (glycoF a h c) (glycoG a h) (glycoQ w) r) (glycoG a h) r (y - 1) :=
  (rfl)

@[simp] theorem glycoTruncControl_apply (N : ℕ) (a h c w r y : ℝ) :
    glycoTruncControl N a h c w r y =
      c + liftedFeedbackFin N
        (carlemanPiSol (glycoF a h c) (glycoG a h) (glycoQ w) r) (glycoG a h) r (y - 1) :=
  (rfl)

/-- Every finite Carleman truncation `u_N(y) = c + v_N(y - 1)` is a polynomial in `y - 1`. -/
theorem glycoTruncControl_eq_polynomial (N : ℕ) (a h c w r : ℝ) :
    let P : Polynomial ℝ :=
      Polynomial.C c + Polynomial.C (-r⁻¹) * ∑ i ∈ Finset.range N,
        Polynomial.C (liftedControlVec
          (carlemanPiSol (glycoF a h c) (glycoG a h) (glycoQ w) r) (glycoG a h) i) *
          Polynomial.X ^ (i + 1)
    ∀ y : ℝ, glycoTruncControl N a h c w r y = P.eval (y - 1) := by
  intro P y
  rw [glycoTruncControl_apply, liftedFeedbackFin_eq_sum]
  dsimp only [P]
  rw [← Polynomial.coe_evalRingHom, map_add, map_mul, map_sum]
  simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]

/-- **Finite-time failure of every Carleman truncation `u_N` near `y = 0`**: for every `N : ℕ`,
`u_N` drops below `c / γ(y)` near `0` and drives any trajectory in `(0, δ)` to `≤ 0` within
`2 y(0) / c`. -/
theorem glyco_carleman_truncation_failure (N : ℕ) {a : ℝ} (ha : 0 < a) (h : ℝ)
    {c : ℝ} (hc : 0 < c) (w r : ℝ) :
    ∃ δ ∈ Ioo (0 : ℝ) 1,
      (∀ y ∈ Ioo 0 δ,
        glycoTruncControl N a h c w r y * glycoGamma a h y - c < -c / 2 ∧
          glycoTruncControl N a h c w r y < c / glycoGamma a h y) ∧
      ∀ {y : ℝ → ℝ}, ContinuousOn y (Ici 0) → y 0 ∈ Ioo 0 δ →
        (∀ t ≥ 0, y t ∈ Ioo 0 δ → HasDerivWithinAt y
          (glycoTruncControl N a h c w r (y t) * glycoGamma a h (y t) - c) (Ici t) t) →
        (∃ t ∈ Ioc 0 (2 * y 0 / c), y t ≤ 0) ∧ ¬ (∀ t ≥ 0, 0 < y t) := by
  have hP := glycoTruncControl_eq_polynomial N a h c w r
  dsimp only at hP
  obtain ⟨δ, hδ, hviol, hdrop⟩ := glyco_polynomial_feedback_failure ha h hc
    (Polynomial.C c + Polynomial.C (-r⁻¹) * ∑ i ∈ Finset.range N,
      Polynomial.C (liftedControlVec
        (carlemanPiSol (glycoF a h c) (glycoG a h) (glycoQ w) r) (glycoG a h) i) *
        Polynomial.X ^ (i + 1))
  refine ⟨δ, hδ, fun y hy ↦ ?_, fun {y} hy_c hy0 hy_ode ↦ ?_⟩
  · simpa only [← hP y] using hviol y hy
  · exact hdrop hy_c hy0 fun t ht hyt ↦ by simpa only [hP (y t)] using hy_ode t ht hyt

/-- **Failure of every Carleman truncation `u_N` below `y_u`**: under `0 < a < h`, we may choose
`δ ≤ y_u` in `glyco_carleman_truncation_failure`. -/
theorem glyco_carleman_truncation_failure_below_equilibrium (N : ℕ) {a h c : ℝ}
    (ha : 0 < a) (hah : a < h) (hc : 0 < c) (w r : ℝ) :
    ∃ y_u ∈ Ioo (0 : ℝ) 1, glycoGamma a h y_u = 1 ∧ ∃ δ ∈ Ioo (0 : ℝ) 1, δ ≤ y_u ∧
      (∀ y ∈ Ioo 0 δ,
        glycoTruncControl N a h c w r y * glycoGamma a h y - c < -c / 2 ∧
          glycoTruncControl N a h c w r y < c / glycoGamma a h y) ∧
      ∀ {y : ℝ → ℝ}, ContinuousOn y (Ici 0) → y 0 ∈ Ioo 0 δ →
        (∀ t ≥ 0, y t ∈ Ioo 0 δ → HasDerivWithinAt y
          (glycoTruncControl N a h c w r (y t) * glycoGamma a h (y t) - c) (Ici t) t) →
        (∃ t ∈ Ioc 0 (2 * y 0 / c), y t ≤ 0) ∧ ¬ (∀ t ≥ 0, 0 < y t) := by
  obtain ⟨y_u, ⟨hy_u, hgam⟩, _⟩ := glyco_unstable_equilibrium_exists_unique ha hah
  obtain ⟨δ₀, hδ₀, hviol, _⟩ := glyco_carleman_truncation_failure N ha h hc w r
  let δ : ℝ := min δ₀ y_u
  have hviol' : ∀ y ∈ Ioo 0 δ, glycoTruncControl N a h c w r y * glycoGamma a h y - c < -c / 2 ∧
      glycoTruncControl N a h c w r y < c / glycoGamma a h y :=
    fun y hy ↦ hviol y ⟨hy.1, hy.2.trans_le (min_le_left δ₀ y_u)⟩
  refine ⟨y_u, hy_u, hgam, δ, ⟨lt_min hδ₀.1 hy_u.1, (min_le_left _ _).trans_lt hδ₀.2⟩,
    min_le_right _ _, hviol', fun hy_c hy0 hy_ode ↦ ?_⟩
  have hdrop := glyco_bounded_feedback_trajectory_drop hc (fun y hy ↦ (hviol' y hy).1)
    hy_c hy0 hy_ode
  exact ⟨hdrop.2.1, hdrop.2.2⟩

/-- At `N = 1`, `glycoTruncControl 1` reduces to the LQR affine feedback
`c - r⁻¹ π₂ (y - 1)`. -/
theorem glyco_lqr_truncation_eq (a h c w r y : ℝ) :
    glycoTruncControl 1 a h c w r y =
      c - r⁻¹ * carlemanPiSol (glycoF a h c) (glycoG a h) (glycoQ w) r 0 * (y - 1) := by
  rw [glycoTruncControl_apply, liftedFeedbackFin_eq_sum, Finset.sum_range_one, pow_one,
    liftedControlVec_def, matrixTransform_carlemanPi_eq_sum_range, Finset.sum_range_one,
    Nat.sub_zero, carlemanG_def, taylorCoeff_glycoG_zero]
  ring

/-- **Finite-time failure of the `N = 1` Carleman (LQR) truncation near `y = 0`**:
specializes `glyco_carleman_truncation_failure` to `N = 1`. -/
theorem glyco_lqr_truncation_failure {a : ℝ} (ha : 0 < a) (h : ℝ)
    {c : ℝ} (hc : 0 < c) (w r : ℝ) :
    ∃ δ ∈ Ioo (0 : ℝ) 1,
      (∀ y ∈ Ioo 0 δ,
        glycoTruncControl 1 a h c w r y * glycoGamma a h y - c < -c / 2 ∧
          glycoTruncControl 1 a h c w r y < c / glycoGamma a h y) ∧
      ∀ {y : ℝ → ℝ}, ContinuousOn y (Ici 0) → y 0 ∈ Ioo 0 δ →
        (∀ t ≥ 0, y t ∈ Ioo 0 δ → HasDerivWithinAt y
          (glycoTruncControl 1 a h c w r (y t) * glycoGamma a h (y t) - c) (Ici t) t) →
        (∃ t ∈ Ioc 0 (2 * y 0 / c), y t ≤ 0) ∧ ¬ (∀ t ≥ 0, 0 < y t) :=
  glyco_carleman_truncation_failure 1 ha h hc w r

end LowATPBlowupAndFailure

end Papers.arxiv_2610_04873
